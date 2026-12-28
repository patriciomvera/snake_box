import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x420102040410003fc0f003ac0e803740da03640d8035c0d403480d103400cf03380cd032c0c5030c0a702980a5028409e026809502500930248091024008d02280890220087021807101bc064015c0540124046011004100f003b00c002f00b802b0094024006c01a00640180058014 else 0x96025208e0221087421c0864218085c211083820c082c208081c204080c20108001f807dc1f507d01ed07b01eb07a81e707941e407801a60694198065c18e063418c062c1860614182059015f057815c053414c0514144050814104fc13d04f013b04d813304b812c049c10d0428109) else (if page < 3 then 0xc103030c083010c002fe0bf42fc0be82f90bdc2f60bcc2f20bc02ed0b9c2e50b802d80b5c2cd0b302cb0b282c90b202c70b182c50b102b50ac82af0ab82ac0a982a50a8c2a20a8429f0a7829d0a5c2960a542940a4c28809c026f09b826a09a42680990263098825f097825d096c259 else 0x10bc42c10ac420107041b103440c102c40a10244080ff03fa0fe43f80fdc3f60fd43f40fc83f00f803d70f403ce0f203c70ee43b70ed83b40ecc3b00eb03aa0e7839d0e683990e543940e283890e203870e183750dc036d0db036b0d4434f0d3834d0ccc3320ca03270c943240c18305)) else (if page < 6 then (if page < 5 then 0x142c50a1424507141850513f04f613b44ec13ac4ea13a44e8139c4e4138c4e2137c4d7132c4c213044be12f44bc12ec4ba12e44b812d44b412cc4b212bc4ae12b04a812984a1126c494124c48e122c489122048311f447c11ec47a11e447811d8474116c44f1130448110843810d4433 else 0x17c85ed17ac5dd17645d8175c5d117345c817085c016ec5b316c85b116b45aa169c5a2168059e163c585160c582160458015f857815d456a159c565158055d153854d1530546150053f14f853d14f053b14e853914e0537148c522148451f147851c14645181458513144050f143450c) else (if page < 7 then 0x1b7c6d11b306bc1aec6ba1ae46b81adc6b21ac46b01a9c6a41a8c69e1a686991a606951a486891a0c67c19d067319b06681994661197c65d196c65a1964658195c653194864c192864818fc63618c062e18a8629189c625188061f186c60d180460017fc5fe17f45fc17e85f917e05f3 else 0x1f347ca1f147c41f0c7be1ef47bb1ee47b61ed07b31ea07931e487911e3078b1e1c77d1dcc7701dbc76e1da47681d987611d7c7561d547441d0c73c1ce07341cb07261c947231c8871a1c647171c587141c4c7121c4470c1c287091c207071c0c6ef1bb46ec1ba46e81b9c6e61b906e3))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x24108f923c48ef23b88ec23ac8e423888da235c8ce232c8bc22ec8b622b48ac22ac8a82264898225c891223088b22288832208881215c856211483420ac82620908202028807201880220047fd1ff07fb1fe87f91fe07f71fd87f11fa87e61f907e01f707da1f647d71f587d31f447d0 else 0x2838a0d2830a0a2824a0628009f427b49ec27ac9e327889e0277c9dd276c9d8275c9d527509d0273c9b926d89b526c09a0267499c266c99a265c9962654992262898825ec97325c897025bc96d25ac964256c9582558950253c94e253493e24f493824bc92e24b092a24689192458911) else (if page < 11 then 0x2a0ca8029fca7e29f4a7c29e4a7729d8a7429cca7229c4a7029bca6e29b4a6c29aca6929a0a672998a64298ca622984a60297ca5e2970a5b2968a592960a512940a4f2930a4b2928a462914a432908a4028fca3d28e8a3928dca3628d4a3428c8a3128c0a2f28b8a29289ca152840a0f else 0x3d44f023be4ef83bd0ef33b9ceda3734dcc372cdc836ecdb636c4dab3684d6e3594d64358cd60357cd523534d473508d38344ccff33d8cf533d0cf133c0ce43378cd932acca32cacb222c84b202c74b1c2c38b092c0cafd2bc4acc2b0cabb2a3ca8e2a34a8c2a2ca8a2a1ca862a14a84)) else (if page < 14 then (if page < 13 then 0x462d17e45d516c457914f44cd126446911444290fe43c90e743890cd43110c142e50b142ad0a742950a141e507841dd058415d056413d04e413504a4125048411503e4088fff3fd8ff53fd0ff13f64fd03f3cfcb3f28fbe3eb4fa33e88f9f3e78f903de4f703dbcf6e3dacf6a3d6cf56 else 0x4fe93f94fdd3f04fbd3ee4fa93e94f9d3e64f953e44f813db4d713564d2133b4cc132c4c8931f4c593084bed2ef4b9d2d74b2d2c44ae52b14a8d2974a1d2764999258494d246490923948852124845208480520047f91f647c11ee47851df474d1d1471d1c546e51b746a91a74681199) else (if page < 15 then 0x52554945249491524148f523948d523148b52294895221486521547551d147351ad46a51a5468518545e517545b516145751594545149451513d44c512d449511d4455111443510544050f943250bd42e50ad426508941f507941d5071419505140e503540c500d4004ffd3fd4ff13fb else (if page < 16 then 0x55f157b55e957955cd56a55a55635589561558155f557555955615575559552554554d551d543550554054f953b54d953154bd521547d5185459513544550153e94f953d94f553d14f353c94f053b14d953594d553194c352fd4b552854a0527d49e527549c526d49a5265498525d496 else 0x5a596955a4d6865a096815a0167e59f167759d967159bd66c59a1665597165b595164c5929645590963f58e963158c162b58a1627587161a585961557f15f657d15f357c95eb57a15e4577d5dd575d5c956e55b756cd5b256bd5a1568159e5671598565d596565558f56395875605580))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x5ead7a05e757975e5978d5e097805dfd77c5de57735dc176b5d957645d717595d617575d597535d117415d0173f5ce17325cc57305cbd72d5ca97265c8d7225c717185c5d7105c357065c0d6fd5be56f75bbd6ee5bad6e25b856d95b396cd5b196c25af56ba5acd6ae5aad6aa5a71699 else 0x642990564058ff63f58f663c18ee63a98e9637d8d763598d563498d163018b362bd89b6265895621d87d61dd87261b986a61a5868617d85c6161856614984d612983e60f183a60e181d606d81a603580b601980360057fc5fcd7f15fa57e85f817d95f617d15f417bc5ed57b45eb97ac) else (if page < 20 then 0x68ada2a68a5a276899a256885a18684da0d68019ff67f99fd67e19f767c99e867919e367559d4673d9c566fd9b966e19b266b99ac66a59a3668599d667199b6645990663998c6629987661997865c997165bd96c65ad96a65a595e65719596555950652d94664b5915644d912644190f else 0x6d41b476cfdb3c6cd9b346cc9b316cbdb2c6c95b1a6c5db116c35b0b6c19b036c01aff6bd1aef6b95ae46b85adf6b65ad76b51ac56b09abc6ac5aac6aa9aa96a8da9c6a6da8469fda7d69eda7969d1a7369b1a666989a5a6965a58695da526945a4b68f9a3d68eda3668d1a3368bda2e)) else (if page < 23 then (if page < 22 then 0x7019c057009c016ff9bfc6fa9be96fa1be76f99be56f8dbda6f65bd66f51bd26f3dbc96f21bc66f15bc46f05bc06ef1bbb6ee5ba86e91ba26e79b9c6e65b976e59b936e45b8f6e19b856e11b816de9b796dddb766dc5b6e6db5b6c6d9db656d91b636d89b606d7db5c6d69b596d5db52 else 0x74d9d287459d15744dd0e7435d0c7429d087419d037401cff73f9cfb73e5cf373c9cef73b1cdf7375cd8732dcc8731dcc47301cbd72e9cb972e1ca8728dca27281c9d7269c93722dc887205c8071f9c7c71e9c7871cdc667191c62717dc49710dc3670a5c287095c1c7045c107035c0c) else (if page < 24 then 0x7881e1c786de1a7865e17784de127845e10783de0e7831e0677f9dfd77eddfa77e1df777d5df477cddf27799ddc776ddd97755dd47749dd17741dcd770ddc27701dbd76eddba76cddb27699da4767dd9d7671d9b7651d837601d7d75edd7775d5d607571d557531d4a7525d487519d3e else 0x7e31f867dfdf797de1f777dd9f737dc9f567d45f487d1df447cf9f3d7cb1f217c7df1d7c59f0f7c39f0c7c21f077c15f047c01efc7bedef87bddef67bd5ef47bc1edb7b59ec57ab9ead7ab1e867931e487911e4078f1e3b78e9e3878dde3478c1e2c78ade2a78a5e287899e257891e21))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x80ea03580b202b80a6023807601c806e01a8062017805a0158052013804a011804200e803200a801e00680120038001fff7fedffa7fe5ff87fd1ff27fc5fee7fb5fe87f89fde7f75fd87f59fd57f51fd17f3dfcd7f31fcb7f29fc87f1dfbc7eedfba7ed5fb07eb5fa87e99fa47e5df96 else 0x87061a2868218d85fa17d85de17585d217085be16985a2162854a151853e14d85321478516142850213b84ca13184c212f84220e083720d983420ce83220c382f20b782d60b282ba0a1827e0988256092824608f8236088820e07e81ee07781da07481ce06f81b2062817e047810e03b) else (if page < 28 then 0x8b7e2d88b522d38b462d08b3e2ab8aa62a089fa27c897a25c894e252894624e893624c892e24a891223f88fa23d88f223a88e223788da23588be22d88a6224888a219884e210883620687fa1fb87e21f787d61f487ce1f187c21ef87ba1eb87aa1e087761db87621d6874e1d287461c6 else 0x907e41d9072418904e410902a408900e4018fe23f78fda3f28fbe3e98f8a3e18f7e3db8f2e3c38eba3a98e9a3a38e8239a8dea36e8daa3678d8235f8d663588d5a3428d063408cfa3398ce23328cb232b8c8231a8c663188c563148c2e3088c1e3058bf62f68bd62ee8baa2e98b9e2e4)) else (if page < 31 then (if page < 30 then 0x969e5a4967a59d96725969656594963e58e961a584960e582960658095f657c95e657695c256e9566556954a5519542546951253494ca530947651c946a511943e4fa93864de93764d293464d0932e4c992fa4b692b64ac92a64a5926a497925a493920e46c919a463912a43890de420 else 0x9d5e7529d2e7429cea7359c9a71f9c7671b9c4670f9c327099c227059c0a7009bde6f59bd26f39b7a6d89b466ce9b2e6ca9b1a6c59af66b39ac26ac9aae6a89a9e69699ea66b999e65d98f25e897965e4978a5e0977e5de97765dc976e5da975e5d5974a5d197125b696d65b496b25ab) else (if page < 32 then 0xa2c68b0a2be8aea2b68aca2a68a7a29a8a3a282898a25a891a23688ba22a888a21e882a20687aa1e2877a1ce872a1c686ea1a6868a17e85aa166858a152853a13a849a122846a116844a10e83da0e6838a0de836a0d6832a0be82ea0b682ca0ae829a09e825a00a7839e067689d66758 else (if page < 33 then 0xa62a988a61e983a60a97da5f297aa5de972a5c296ea5aa966a596963a58a961a58295ea576955a54a94ea52e949a50e942a496922a47e8ffa3f28fba3e68f7a3ca8f1a3c28efa3b68eca3ae8eaa3a68e6a3868dfa37a8dda3668d8a35e8d6a3568d4a2ee8b9a2e28b7a2da8b4a2ce8b2 else 0xa9caa67a806a00a7ea9f7a7da9f5a7ce9f2a7c69efa7ba9eda7b29eaa7929dfa7769dca76a9d9a7629d7a75a9d4a74a9d1a7429cca7229c7a71a9c5a7129c2a7069bea6f69bca6e29b7a6da9b5a6ca9b0a6be9ada6a69a7a68e99aa652993a646990a63698c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2170 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 58, refAt (2112+i.val)<10867 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2170) : refAt i<10867 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5813, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2170) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5813, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129409179516871141 252981680669137726 99158023857441914 302805959809502846) (.w4 72693461885198658 134619503147420790 125191525753753074 294361590205194714)) (.seq (.w4 107882558572896739 102395737644801190 61715224972955210 67487635171641662) (.w4 169526673512662366 71850587426982558 113513990712267458 125332740022146066))) (.seq (.seq (.w4 125615404812274414 113652756741821942 237638313663994738 99433069448858370) (.w4 47501520322368602 111823182357273030 125191525946695994 80897854640298158)) (.seq (.w4 182044918332063989 161778634168535714 125047725950701462 133912139017425862) (.w4 197812546462094214 168964354934382198 95634188077566730 235807120101409454)))) (.seq (.seq (.seq (.w4 99155154894523118 113648852814862946 236094917279548746 125616577359714910) (.w4 99575602091461346 8940947362744166 247064662982591270 180780767731975590)) (.seq (.w4 111823019091102086 222304176777797946 29387933734867998 99431772140148085) (.w4 100419528909458590 161501862240261630 98026686593306994 85785016143777258))) (.seq (.seq (.w4 299281681555326278 181206300442567130 29347238926814694 150066242421984754) (.w4 141655685883822458 294355495670584442 237779961722473027 14991834758453870)) (.seq (.w4 61714941369851514 67626860722718070 180222095594031222 96337729288341350) (.seq (.w4 34838410499002986 111536149658141358 237075118886428962 191755740565143970) (.w4 134482347501227498 132508277452901870 85783332516859566 299285826198766918)))))) (.seq (.seq (.seq (.seq (.w4 254665380771335198 304917082262540750 294359240912606238 235245647410792807) (.w4 84655650180895562 38917297885612010 44546874727532070 93241526113864802)) (.seq (.w4 192740727167453990 113652774078452330 99575103979326018 247631727613380454) (.w4 113512324173726158 232147936673469458 251572304270008634 128849227302768366))) (.seq (.seq (.w4 253681816032970406 29906731340333474 191755736270046466 111820828850719470) (.w4 125191525946434018 113790311753652398 294361444231217986 109986499719368443)) (.seq (.w4 72453605122443278 42858810821776837 125327710505992334 58196674920156654) (.w4 58239118829487486 139122844964553717 94929645710548258 274655588796142158)))) (.seq (.seq (.seq (.w4 98027884754832046 16255375329921806 71685187502946 94366322091170670) (.w4 36243938496549410 128849227311160302 13583665194272334 191755740565144574)) (.seq (.w4 143766469067344622 138700263139509702 85785016143777258 55102555771440290) (.w4 76217821860011078 65095982715832606 29345658302171186 65381696651070134))) (.seq (.seq (.w4 305192656066250054 222298683399414234 277648863351344890 42862989876070505) (.w4 32018094301449098 165160409813027938 95773611176431218 73818352448773842)) (.seq (.w4 247629644648744478 57639541296661706 254666806669674158 132930661827150854) (.seq (.w4 81840307672911438 61997807969967146 192460102450219870 125330850235747486) (.w4 47501520270855322 304916901873916358 125191525869494754 125471304154418338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164877138436661422 247064662983639222 181208821588364394 132368592314764774) (.w4 125609103963786942 50457295267726747 63831630097224250 125329956820944254)) (.seq (.w4 64248314854051406 47219254928016718 61999757972015378 163330079351704238) (.w4 102390356142788270 232147936642011126 134899826792530754 247064662970403598))) (.seq (.seq (.w4 181208821588364394 299280302861651430 109954121210601646 168533831903545206) (.w4 168674968660680874 262408450972126710 96197030405675262 152071080357069258)) (.seq (.w4 247629644520950498 71685166792822 94366481010596718 251569366512374306) (.w4 13585099792649966 9782168121705470 98451725025214474 96479600718584902)))) (.seq (.seq (.seq (.w4 52006889351743202 134901115384698206 85785016143777258 299281681555326278) (.w4 181206300442567130 125609103963786726 294502177376374254 75929840195769363)) (.seq (.w4 129837516559684186 157845539401172758 72551684979102294 9922300117584778) (.w4 73819731241011874 134898774655568734 56789077691401894 81699570175641378))) (.seq (.seq (.w4 160378139960477974 54115447686628162 232147936642008546 128708365269274370) (.w4 305192655976074986 125191525869487974 294502177591599418 239609669280244027)) (.seq (.w4 125191525946433850 211382352976046 238910216576243534 199643323538674718) (.seq (.w4 125611199828787270 1762107106304475 21326258530618070 8936849927634946) (.w4 41734199560179194 210338775813914830 98871068515047094 59604089454266146)))))) (.seq (.seq (.seq (.seq (.w4 274228449951287338 22449048908925726 294355371252061214 162485310936749751) (.w4 300970436810703058 62419771318408306 80719192407609158 132654387923061698)) (.seq (.w4 205834669350393254 98027493924732998 64249680855764454 99151014437259810) (.w4 78465245267696690 100143091753223510 83811714832073606 95497646660059774))) (.seq (.seq (.w4 7535422600880302 208925594104569290 272397410867544814 97746006153167498) (.w4 22449048908925690 52848564614042654 300828247579627382 99715622439690594)) (.seq (.w4 90569188825172798 88320056119202930 101544002735645046 102248871299326314) (.w4 125193256724795970 47783162660325154 277330971122926922 129550320512207030)))) (.seq (.seq (.seq (.w4 76354182805655266 98032029427107134 95492943579646750 222297888778556998) (.w4 204606111189764878 227083818155972533 94511573570490058 304486477580796470)) (.seq (.w4 170793173546634098 125189240843339154 47078130908466918 47641098021569994) (.w4 46514708509821698 181200201382824254 25656690717690014 95493368838029714))) (.seq (.seq (.w4 19352012488871935 102917637529341414 144048167355094322 212298124034802) (.w4 9359320001085462 125192401842667774 300726358034549402 33570604910841837)) (.seq (.w4 193168449797688838 22449048908925690 14150247715673118 294498724270773766) (.seq (.w4 256356296699191655 52147351992212978 136313549721898778 47641098027082102) (.w4 47078130893916494 300729811292325614 61188876518362053 0))))))))
def a0 : List (Nat × Nat) := [(1287,630848),(2166,37782510878110473341083665),(2138,2535573579305214821601467055734813),(1453,180359078147199786267461948341115866115551986574409757),(1695,159215372728782809024360454311058647470888075379738380586881105949),(1023,435582699172876425764100278106981509840908),(779,9150485879446626050073),(1097,2555893127110045111990352779395101),(2137,430841218893391316595591471111),(2136,5874010466656263287772324640352987143462048668321888781976943274026911834387779919883),(434,614078712418068822672045187102)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 26533412734043849 209910189376208902 94509937437383214 301393765993619918) (.w4 125617393366927086 31738839862152678 125473593365564058 170225031062162178)) (.seq (.w4 46516757209221850 130538133026182174 169941953899597542 47782999452223646) (.w4 238664578880177482 205835506767828917 94509288810939306 304494285596328794))) (.seq (.seq (.w4 170793173546634090 238623643570603410 253543350696610558 125192238699320038) (.w4 98872198125783770 77196103692125502 274228449951287690 31739359585701502)) (.seq (.w4 83811714881488170 204606106789413502 101969268971605973 7391529289062106) (.w4 88320597399633986 235808124961234922 164454875531514150 125617513684080134)))) (.seq (.seq (.seq (.w4 134197303399615202 47783162649710326 46514708509820234 181200201393703246) (.w4 222297888778556998 205872748584962830 206533073934680793 9077591621436270)) (.seq (.w4 97746010447741194 209914676686197790 199643323601065778 101123151732867142) (.w4 96618323779851994 125188987453773494 31739329683984102 181200201393702186))) (.seq (.seq (.w4 14431026954346670 235805668306259678 295202849864619422 181487801063377638) (.w4 76482882379210 125617513603859110 222298691937308134 47220444682717914)) (.seq (.w4 46516796026062138 100280990244473614 208406019059685154 98871906196327225) (.seq (.w4 77621918708900018 272122292625803114 134196178192108322 274228432770894586) (.w4 181200935837436674 294355014625725198 213429571567392439 186550515225398170)))))) (.seq (.seq (.seq (.seq (.w4 104785337272699342 47078130932976354 47641098034677750 294354997461589618) (.w4 203155777897797411 125330553777756082 100140252826242542 111118498481213963)) (.seq (.w4 54398291808854190 209912659143889098 42437040824590410 127162679579443898) (.w4 201750168138877686 40885183304893178 207940959783425362 774071308058998))) (.seq (.seq (.w4 4582285575782406 2181557775040650 28928844784271790 85922425043487458) (.w4 274228449951287842 83251754175890310 194010714476190254 126878666242594990)) (.seq (.w4 138104818632166146 213429408449889386 38493019496847286 71174078923706) (.w4 125186694077940898 98871068541259242 181200935773735710 74381422770558607)))) (.seq (.seq (.seq (.w4 21890878320779438 182469251587085342 98029817628265262 47641098016460262) (.w4 201785399923121778 69737935952742821 113084317864102986 30191169833733110)) (.seq (.w4 103800243668590666 4857210727366678 135886183369343094 54402330176586158) (.w4 105487942343395330 201750589123529562 125189829339586918 57774927347780314))) (.seq (.seq (.w4 170646865407444302 47219757484543714 277330971163952442 47922581589397222) (.w4 181200935837441650 200627532463540542 99578557004582382 39761451278377134)) (.seq (.w4 98168253019260090 21888882240848610 101546648396563082 26389303456498594) (.seq (.w4 70375261803586 195700496322595630 98029817729193330 222298691937308134) (.w4 85922425051744986 99157929334474062 181200935773735710 294358699708188990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 106336335862732391 353172219203302 40184407696409786 22308062301069678) (.w4 104078583224145662 301397150436232994 194010710343878382 125189867994292582)) (.seq (.w4 31738839850878754 99153389696521910 100137705978140846 156153773143952122) (.w4 47078130941366006 47782999452226270 99011363786523978 99577929919306790))) (.seq (.seq (.w4 192994019638709886 25973116830024178 125186693844636950 100140252826242538) (.w4 256217032201902503 204711840146327278 633965106239910 29766895880306698)) (.seq (.w4 227085789482521854 14426432361402458 26389208958305482 195695479925178374) (.w4 156155980893722038 125189829338269854 47221539899379178 47781968641852730)))) (.seq (.seq (.seq (.w4 31740287461688650 83811714957509930 99153389696521910 201791356946290862) (.w4 207946607651130425 103090212421705914 236511812615733366 106330370155420294)) (.seq (.w4 98027493992369246 134198725034053094 274228449951286890 39055900884375319) (.w4 105201274693815194 4858572322315174 290841843110051958 74382457910270530))) (.seq (.seq (.w4 105485820668479734 125188987453770638 47221539899379442 47641098034677050) (.w4 39098820483548458 138134628691808525 30898181583475838 774071397188746)) (.seq (.w4 4292641575469062 238909104177750090 98026738082054966 31739286595636710) (.seq (.w4 125615404743591210 236518224827684179 173180599815308910 39060513552143426) (.w4 203160485177661206 125471291359170070 47782565751232686 130538111498257738)))))) (.seq (.seq (.seq (.seq (.w4 47078130887495398 200029502304231026 33568989930521226 102248858339316802) (.w4 207947965019001410 66781967781403182 125614331020905146 222298691937176290)) (.seq (.w4 47641098016460518 46514708508909170 204564497070232606 25796302924619954) (.w4 43000497492527802 41174943172595206 98871068699335050 181200935773735710))) (.seq (.seq (.w4 43136970294758178 135464099686548587 200061288350681246 271561984105188122) (.w4 4159046650500534 23859554794151442 201750249974994906 97748969680211442)) (.seq (.w4 47078130908466918 274228449951287610 46514708509821698 294355014625727518) (.seq (.w4 492720972011111 152630431064067542 59745130796913694 97187935183767574) (.w4 76355295143990302 294356277369834210 30191066733773535 1337145918160990))))) (.seq (.seq (.seq (.w4 26811318313353238 204846732187473070 47078130985142958 28923007747950986) (.w4 101123718861226046 108684567532473830 97602051718058330 125194124291150754)) (.seq (.w4 266386410875323690 184578386528895325 206538777623465814 11892457364587370) (.w4 492600537318606 26811314043158534 1340272710058738 47783162699779562))) (.seq (.seq (.w4 101121304963253578 235811191530130918 32967798797438450 158230472558450458) (.w4 269867430376572866 228349476207664130 102810502897147554 108720498074780506)) (.seq (.w4 98871068631439038 48345386740681098 129551883994465626 47219757484543714) (.seq (.w4 46514708507854138 101120768076616734 104360079748303878 274228449951287286) (.w4 1302993493757414 43282689828916946 180460682 0))))))))
def a1 : List (Nat × Nat) := [(1462,479150806854071815607965848965822753914909),(1453,328071251983050493484579660603997318004765),(1491,675162590002157600977539335804925459775528),(1296,16308070308269390028957),(1443,2535573579305214884661758249000992),(2133,66465619043006751001305023585188036636),(1433,328071251983050493484579660603998324654110),(282,234979686614362335895053276962108654826149442591268875),(183,89727920248292137258284105240345518126),(1892,209817902002222171313066670964407146432517080181138531565558824977),(1478,41208664317375189094196828164824956960),(272,104913019240484333769787337537044968062766126037097833805063110684),(1376,10702139782329740065670892285986931819262684365216606471517960567086678727853555107271237105693253772923402566209619624312864)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70375212127617 15418883225092850 21885952932776930 109006753231473670) (.w4 125471295655321798 91270449576351918 130538111526570754 98025097350023290)) (.seq (.w4 83251754175892254 300407254855387470 52146471589055382 125194364680209742) (.w4 38395132997998182 66502897822403581 154741046787506906 181200935835205726))) (.seq (.seq (.w4 125189081828098870 68758690996527278 108158505771665342 19358785816693462) (.w4 139825991161545338 135886178968733986 15415949797166050 30191509249788602)) (.seq (.w4 72133247793302378 292948387047081482 33005954150370082 33569939021304042) (.w4 194991796562625262 195560712221825582 101120768034805106 201750421617451354)))) (.seq (.seq (.seq (.w4 125610748908345014 222298691937308134 47359614475111130 83107675208222498) (.w4 99151014437258858 76354182805655266 98032029427107134 181200935773735710)) (.seq (.w4 210866186011353262 46514205932198422 201787903720227466 200624397248568909) (.w4 222298691937179238 182469358807782430 206676250897615954 28930859126161838))) (.seq (.seq (.w4 206713715835604454 80715219544248749 164454875531512154 125188987372508914) (.w4 71708767656544986 181200935837436674 137714628231332931 149116907484285934)) (.seq (.w4 215400239957869294 272403608594874370 106474032463421802 125186693844637286) (.seq (.w4 100138818423164398 94792228221027206 493914003185838 22451510082344154) (.w4 104779938589115402 31743087641562194 189192677123622186 91271132459239490)))))) (.seq (.seq (.seq (.seq (.w4 104078351359447075 201613622608860418 145314705883857714 222298683309099470) (.w4 94086028305042138 31739359585700386 43669079077094698 127162439084867598)) (.seq (.w4 28786968943198846 206678273827212214 31740399082474982 38360150533145898) (.w4 187785302119877378 200483526427477210 201607562462563870 125189382572802866))) (.seq (.seq (.w4 181200935773739182 219762165838811951 98733122755692598 234963807429397350) (.w4 58899104907466338 182332968963476446 206675915831317294 134196178208624102)) (.seq (.w4 91271132436957946 31739359613881954 38360150533145898 206717168994552578) (.seq (.w4 112804483722972073 206682049142262738 134197015555940714 38389175807182282) (.w4 41314740170596549 23858060237537902 46514708669993102 181206072525128906))))) (.seq (.seq (.seq (.w4 295198138302112107 181200935837436666 124904961162254067 271413592890215890) (.w4 294921349209194502 268322328891037114 182328622378325566 106471017629944914)) (.seq (.w4 37507857276673430 23859554794143862 38354025994459098 222298691937308134) (.w4 99151293657714406 294357986708882310 104362416141403203 127157654487372634))) (.seq (.seq (.w4 200483878802096142 28789863751164102 204563109804182466 71708767738596838) (.w4 134055483507279182 47219757487951486 100137714664932666 204602653510271878)) (.seq (.w4 106189611110176305 191059977436859094 278595053120587570 94509649466688918) (.seq (.w4 97746006127481890 47078130941367326 85921759267850018 274228449951287338) (.w4 62138176031624830 294355426926725438 96477096773718043 44825526940573870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181204174186545902 59750817566264014 106613249585383446 289567852688512702) (.w4 213715968698286302 47782999490760178 47219757521896778 97323029158233402)) (.seq (.w4 294353730521727598 138142054669915691 26535289385455138 20900416848200554) (.w4 70388071727586 199637443680339150 31739320955375078 181200184215536938))) (.seq (.seq (.w4 199674217176433826 106190581901758805 199639105813022514 100844898115978902) (.w4 134759128071607378 47782196266993478 130538111664194890 47078130887495398)) (.seq (.w4 84375068560399986 97321994057352934 204562607326956186 100135691648697642) (.w4 305019415397075706 181202499270807306 88878260118422846 83248799239439694)))) (.seq (.seq (.seq (.w4 144295919500068698 77618260538230146 96476993568311942 43883894980545294) (.w4 97321246841442685 46514407903921374 98871141468410910 204564514215233854)) (.seq (.w4 164422664530108018 227084586858648658 43845820234403982 125188987357171738) (.w4 47782376695992038 31739359748752714 62138176110527786 294358699691804990))) (.seq (.seq (.w4 170224687356743707 136308404310313262 66221414363105074 134196178118183230) (.w4 65514737539943162 274228449951287610 181200935837436674 204563835631110838)) (.seq (.w4 80717417546621102 59604089449810002 157593798397957675 80717629061140909) (.seq (.w4 43314536946141266 222298683264537885 190247429675091242 43278794247833761) (.w4 181202499203568722 294354842810519270 125189245139880099 88316017752772326)))))) (.seq (.seq (.seq (.seq (.w4 181202499184693678 96479643647019358 145455592888438246 2190615956622170) (.w4 28503398014851630 37647280282737802 196118899203965994 140109901331628666)) (.seq (.w4 493618479957210 200483565200018974 36386793457651222 145031152155566314) (.w4 125188987453773042 134199979164503530 47641098010692346 31739359585705586))) (.seq (.seq (.w4 84375068637857066 241826616678225590 82689242356714266 135886179188016946) (.w4 83248245302823654 47078130908465882 47641098027075398 62138176031623966)) (.seq (.w4 99157865004469026 294357986708882310 71685344103963 21885940262969534) (.seq (.w4 100280990266884754 177681957464212423 31739320955248838 38816666902005034) (.w4 98732212254216529 101831872991267754 157556801753386066 98872180937525986))))) (.seq (.seq (.seq (.w4 31738689550354422 84375068637857066 50738890388217398 296429519459917998) (.w4 46516757142773958 145453376679941150 33997112230874194 96478123235544602)) (.seq (.w4 65517396197316278 99157929334474062 44830960094257326 238909104189800566) (.w4 145070696009502194 103656044262790705 131668151690928590 172056344988683186))) (.seq (.seq (.w4 77625123683246426 22874267916633962 125194850068532186 90143952702477342) (.w4 81981040857909394 48064246762505566 129411146506110290 76354182805655266)) (.seq (.w4 99574764499961150 275256325853088062 103800252073186929 269724369450762858) (.seq (.w4 156151462513543854 66782307178844894 109001882798459738 181206300274920414) (.w4 47078130941890278 47641098029696458 83811714881097342 5919))))))))
def a2 : List (Nat × Nat) := [(1433,37783101264009319080648736),(1032,50059274766642406702468633159306762369049113395326),(1468,7707630123940456257289764802625568),(1300,129968934506509951850373279),(2057,1427413763794859155939796939532000979306291211),(311,7849889275651926069974655971860625),(1418,6110751309634232914200991242851013466303758366),(1119,140244250521373594038632592),(307,50059274766640745066027186839404011377676562464894),(1351,4612194983465907232827),(552,6110751314287200325442771793944313502035329101),(272,6110747228904853841215998185926157729452892190),(241,38388006936217795667910688),(1453,581894385467158153891118579742),(1030,430835173784547284897000325137),(1955,35352914526025278971552663157633076283298654978078),(1479,2372493184641816593641694333115118777550204012942336458782)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 208265281592170269 230319968701188945 100702957943588462 31180133471685270) (.w4 137711643093569014 31315072591397854 132932525786994026 125330553848928490)) (.seq (.w4 134055475041734126 47078130887495294 33712957186711154 277326246877528070) (.w4 73121965512171694 224268239507622610 125189318225109010 83249263258570222))) (.seq (.seq (.w4 212478643339922 134201658472210446 209492769282302126 134196186861342746) (.w4 275218512904522498 289748834177324726 149959004604140385 192741049012388726)) (.seq (.w4 137720478049701366 125186951552238758 6549823000481262 212478505976590) (.w4 125792593542979598 280988509489531745 256779342198671386 133633296779911466)))) (.seq (.seq (.seq (.w4 195560682431650350 125330553870814710 181200222986636782 288722963834803974) (.w4 294356552404765442 214695702155660791 300412400316388598 52150023453347302)) (.seq (.w4 94787405022169858 47641098029699806 134197178854478166 181202499184562918) (.w4 47219985088317290 294495735112074554 269446767370281134 106047924563150498))) (.seq (.seq (.w4 170225829818340986 66782307057340758 275218512904527914 134761674961653222) (.w4 85922987627318010 99154768238544206 134197178853822046 274228432770893946)) (.seq (.w4 83811714979269346 26924444804391090 15129423903522834 208261828255226502) (.seq (.w4 297452746832419125 102113841843871290 109846286136842014 92118379137400898) (.w4 235813485120395470 62422644778404302 106752780369332470 100284314715098134)))))) (.seq (.seq (.seq (.seq (.w4 222298691937177074 98872198126179358 91270024366458870 48345829112874318) (.w4 47922581589394778 134056406973223666 47219757487951486 83812213096252730)) (.seq (.w4 259593751737639086 186591708236155998 134196311387343685 236515887389057198) (.w4 108268853247544818 294356552247876818 19915276124593723 106330563580332914))) (.seq (.seq (.w4 156153438182776018 6405593754440414 214842315062187806 275219981935517242) (.w4 134761674961653222 52144676146187002 274228449951287690 204566034834067070)) (.seq (.w4 275256325853088062 108863563262922777 145002621903506918 240177356573835914) (.seq (.w4 90145344262970486 48345829112874318 47922581589394778 134056406973223666) (.w4 47219757487951486 46094068000818490 99574837726745630 287459714315559086))))) (.seq (.seq (.seq (.w4 270432777124121562 83817573217666334 91271012293742054 48345829112874318) (.w4 47922581589394778 134056407139160818 47219757487951486 204564931024586042)) (.seq (.w4 101830189315956367 181203336652197914 208084437592088071 28922032775566510) (.w4 108723023418957734 72975186135288634 83393715925878814 181206300274924662))) (.seq (.seq (.w4 81981040857909762 48064246762505566 129411146506110290 76354182805655266) (.w4 294355448383735102 191473376562421255 97467146842342146 216809315640611130)) (.seq (.w4 125189434112803250 181200214280703470 133073644543123630 199918394747985362) (.seq (.w4 105063878707446666 22872824829122770 775126830519326 210899968901322050) (.w4 72975186007359922 221317540992321566 125468169068677442 90144094479649498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48345829112874318 47922581589394778 134056406973223666 47219757487951486) (.w4 133111462627444026 211602114513149429 30191328780296190 285067100555646746)) (.seq (.w4 72975185980623870 80714481003856690 108581517240376454 270431144867728322) (.w4 181202499319303654 57774433418414842 48345829112874318 47922581589394778))) (.seq (.seq (.w4 129416583868125938 76354182805655266 98032029427107134 270471251427268278) (.w4 125189103569406809 22874266871763998 288304057586521118 125190056980712474)) (.seq (.w4 296607474910204958 125189438407907346 195528355136869406 200347011141402838) (.w4 105061507887601498 8944963130302702 269301190410437678 22878614596952078)))) (.seq (.seq (.seq (.w4 125471295653744114 56790593934661806 277326246653003086 76354182805655266) (.w4 98032029427107134 195561935481444022 33706901387417402 104356854057993098)) (.seq (.w4 296613068085068594 108863679307254798 125616461333864426 99152577929612774) (.w4 275218401338793674 112668281598942727 145282731185999590 125189253728373198))) (.seq (.seq (.w4 100279555873245914 37934986450798938 26810493679633362 19495532208685806) (.w4 230460435376966690 83393715925879506 287039800747564242 211599279772999682)) (.seq (.w4 222298683482512954 90145378674871002 48345829112874318 47922581589394778) (.seq (.w4 129416583868125938 76354182805655266 98032029427107134 270471251427268278) (.w4 112663801922395269 270430148377642270 90147891178577550 48345829112874318)))))) (.seq (.seq (.seq (.seq (.w4 47922581589394778 130538111526441714 47078130887495398 294358699721432690) (.w4 290135917948870287 270471251232624358 255232630021492809 88878260118422846)) (.seq (.w4 83248799239439694 199888855193028442 125189214999740486 70915426587678) (.w4 148977694522409466 173881826391818714 158683749415454370 274653716198916638))) (.seq (.seq (.w4 264941253234986058 50743846775752498 222298683330202458 85922236008042230) (.w4 48345167687910734 84375068561442138 66219528837072614 134201658470504298)) (.seq (.w4 294357986756594426 202454086561276082 73115352402693018 256079696316533458) (.seq (.w4 288870543383530266 23160127960057086 99577534787555742 96482332260765166) (.w4 204570192194770794 170648188337851998 98025097350023290 81981049448106166))))) (.seq (.seq (.seq (.w4 65516051800851806 275215978896622926 98876454438379210 158725685585578714) (.w4 113083544947332657 158825230073793462 64812497514728150 278596079717913310)) (.seq (.w4 77624586812461738 97326409353988742 98872198169561818 85922197337605446) (.w4 83248120668823242 125470509733971802 270430028281875202 134056407071399566))) (.seq (.seq (.w4 47219757521899134 78464141327795514 48345829113136470 47782376687863130) (.w4 294497015012328778 50742157900751022 294356552245906522 60589256275566319)) (.seq (.w4 205689782800025270 39902052301865818 184302413499531718 35255971358901330) (.seq (.w4 147703996279882190 110135350516058798 64817698754469502 259593542166453514) (.w4 181204359006854894 147820278 0 0))))))))
def a3 : List (Nat × Nat) := [(1325,628939434051715789480662728762),(1479,539804424352874715067290435600),(1522,572010484157767697),(1934,539804425459679359489863532590),(1821,41874738779992239906643139336224596000),(945,5152326310999092366455340888490000),(1503,594277112951725140683170316346),(2042,6110751314287200325442771793732625074672320542),(2048,11843386218203356725296),(1955,581894386795382273993362112542),(1921,380174762796702078166347572736355189505926349682442270),(1498,4315539964676037761204896677140617576502911104),(1979,71451116537418386049087071759762931742),(1127,91394624633033832621026764208665989687753234771122985654726672176448053937220531779088514111424353369208693173841927481581633566)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 53975448921641373 277326246664799958 99573669318036150 275220411320174910) (.w4 130538111526442678 47078130887496434 48064246808907494 48204065159316818)) (.seq (.w4 47641098010692098 294361444230831730 156719278815351199 220327602526690570) (.w4 66225241198631562 134761674987211070 85922987628497658 60308515623077198))) (.seq (.seq (.w4 48064246762505566 134056407039804754 47219757487951486 204564931024586042) (.w4 275214054785485494 77760719227166894 158719762781900262 15692825073095853)) (.seq (.w4 100841663943082802 97746006222113746 156749394995254302 31879925201180209) (.w4 104082534595496662 66081836448156630 97326443711892102 65518830690831846)))) (.seq (.seq (.seq (.w4 96484011592975914 135463992275700062 72974619025153242 83394802398730386) (.w4 90143823772715190 170645675702159642 134197178853822046 98025097350023290)) (.seq (.w4 204570338384875934 98876454357763406 66082342266183854 212025224636860210) (.w4 136306488853601490 158689448855410834 181202499228863266 83108237861391098))) (.seq (.seq (.w4 81981040857908778 48064246762505566 129416583934707026 76354182805655266) (.w4 98032029427107134 62138176031626934 259915939796164238 31877704861811625)) (.seq (.w4 98873615456734694 18513092676916998 232291959834217170 274653991069615490) (.seq (.w4 191052074629139526 66084516447586102 50744508195348494 112663617266582322) (.w4 222298691937308134 56789537329452062 60307467651188550 277326246653527390)))))) (.seq (.seq (.seq (.seq (.w4 76354182805655266 98032029427107134 62138176031626934 294501125292498574) (.w4 5845125362458798 30751186433283198 132645102285033806 194991856818914366)) (.seq (.w4 288306429504725130 28781295446331522 125189829255433050 181206300275183082) (.w4 73116330508782330 156010493139293230 288864577557043758 188802448211124270))) (.seq (.seq (.w4 222298691937177074 78184483069168130 181200222870899450 288722963845284622) (.w4 36522243789102794 294355482950434818 32164779259306162 210620499772904886)) (.seq (.w4 98873615547040562 99158371671933886 50736978213576394 125192182983625682) (.w4 84375068561444582 235805732792473291 31883846705021454 125189829248617546)))) (.seq (.seq (.seq (.w4 105026466577191966 97746006170206826 235776167399461918 31883425777259958) (.w4 289887059023171058 21605147990887321 294357986782153426 58483437141074098)) (.seq (.w4 148971209195195234 289852050845013566 33706901365130034 269309449632677890) (.w4 75086385681735694 64956181384994430 50319259228374834 232289769489762950))) (.seq (.seq (.w4 125471295653743310 64250776034151130 47641098019997510 48204065139131902) (.w4 130538111664196354 47078130887495398 96481791093841522 270435482741180766)) (.seq (.w4 111224890364206298 66079195082333790 188949077402034350 259595904448796474) (.seq (.w4 71393287020126 66078228706171250 28787243981145494 259878861288707254) (.w4 181206300275052006 47782376663747322 277326246864029002 84375068659617510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294360709931140838 112803641924165263 100417630356049026 125192238878891662) (.w4 47641098033632286 78462620829419802 129413328235201878 76354182805655266)) (.seq (.w4 98032029427107134 72833721662415022 101968912465200802 195977405747893950) (.w4 252280673196119986 294781637997828342 100700741747544890 125330553980523074))) (.seq (.seq (.w4 85921681941663214 47641098034677354 48345975160244110 47219757521896794) (.w4 98027756146197818 97323033451105890 294818836825178734 134196371526323041)) (.seq (.w4 228355742710667611 134195233181077846 48063288983883510 47641097998239058) (.w4 294747739115691634 71174086395082 182469252492893758 290136454815482758)))) (.seq (.seq (.seq (.w4 98874869587315490 47641098033629174 78462620829419802 99154768238806358) (.w4 164454793843117662 83248782267058990 76354178478309690 98032029427107134)) (.seq (.w4 134193536713297534 294357986856075570 70159860747903163 232436120403512146) (.w4 192881709207848190 132789877041987590 125189116394807310 68052105507048938))) (.seq (.seq (.w4 99152552062161650 183000768907255498 224414921085749082 54401900694539078) (.w4 100700741833655770 83817427321950786 47501919651039550 47641098010690882)) (.seq (.w4 134053928729773950 47219757487951486 95774852525917498 11048238590787902) (.seq (.w4 270471251339712182 100565991545572181 157558725775788846 98872180937525986) (.w4 274228449951287470 10766759398279938 270432613835669818 170503920473643783)))))) (.seq (.seq (.seq (.seq (.w4 26391622868999542 72831811296100854 272402144016007170 103377807719079934) (.w4 21890484186713002 125471295653744114 56791671893727406 181200214283060842)) (.seq (.w4 109817378041700530 155166454676396730 28782330613014530 106752599797072306) (.w4 181202499228863618 227785388040064742 288301540750762158 104498051134587434))) (.seq (.seq (.w4 72975185981279150 221317540992321566 125186694036392258 47783128391944922) (.w4 48204065159316810 170645667111962806 130538111526439682 47078130887495398)) (.seq (.w4 108550740646496994 125189051938440258 38389175845457638 134197015668001813) (.seq (.w4 104076908227891615 221311931871726486 227784795429472578 98871906033670918) (.w4 47782140432419330 129416583934707018 76354182805655266 98032029427107134))))) (.seq (.seq (.seq (.w4 11048238590790306 100283713401591478 182469251610026158 125188987489946414) (.w4 104078067866043459 181202499228863394 158719273124040422 110130419701849461)) (.seq (.w4 15277188202825750 110974655776228146 158689070866832738 98871068540996382) (.w4 57774472033797462 130538111526440546 98025097350023290 270427421040249506))) (.seq (.seq (.w4 11188959101387842 47782565751232182 294356552401880394 221311931771818111) (.w4 90146456784668994 294360825683313998 264659219922453979 287461162679737210)) (.seq (.w4 100282411893458394 47922581608402406 47641098016458318 129412074318402290) (.seq (.w4 76354182805655266 98032029427107134 11329696388024994 294360709843588790) (.w4 302379095890893131 294917629522674890 41311188033929218 49126966))))))))
def a4 : List (Nat × Nat) := [(1113,3925399436649989104246463328246394278866321437),(1440,345766765688385512506899274280706498846752),(259,2832466896350027166701547488850406471366934560),(1324,5753918965527009138908709458232127002150961168),(2059,479164762814994619147425081737920265846813),(2052,582602628451440031477293564600211112157212),(1453,71032029475956059827077150),(1622,66466288362518532833825888720226844696),(1921,72846451533817046943506462),(1729,581894385688577629570789236766),(272,73445019363457803222012009578399760400),(1618,77077691902468249054978078),(374,7877869493945230905050519995062400225216530840898103792959462052226962599170642788411)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 288731175802439129 106471116238947714 125189051790857502 110515722544157726) (.w4 84374020558624054 182891718441115106 17665529121283478 26530165463646542)) (.seq (.w4 49609971087774010 112669170804655506 125611663757740978 181206300275052006) (.w4 99158023828473670 294502177432602190 95069361107666395 171349534995581642))) (.seq (.seq (.w4 274652144180730242 160794562670824106 104359422506239830 211658170899862) (.w4 102536071413826962 212024232498629518 65517413467622886 47641098003482154)) (.seq (.w4 48345167700887038 277330971165001050 129550320512207030 76354182805655266) (.w4 98032029427107134 11048238590790306 227791877851518646 229798117262953166)))) (.seq (.seq (.seq (.w4 52713201199422817 48063306164280070 134197178853819730 274228432770893946) (.w4 11329696466799330 270432613835669818 173149724542966090 164454828286871050)) (.seq (.w4 47078130932976354 66084944921075314 32164565798816662 104083294804058346) (.w4 125189193593064374 65520084847103466 277326246653003086 54401990905758018))) (.seq (.seq (.w4 181199857717418758 130538111596432034 274228432770893946 198272919769647842) (.w4 187820416691930313 296464629507883922 155172132646095962 49618041434606686)) (.seq (.w4 243407146300021626 10766763855911242 129414363366883646 130537046378876514) (.seq (.w4 181203345337420514 56789039032504038 47219757407339854 204606106876052794) (.w4 41587929996661677 132932525848069126 216249724525025030 31880870192549362)))))) (.seq (.seq (.seq (.seq (.w4 216283865020694834 781252412380977 125609091161987750 21744270545587690) (.w4 216246265948115998 270467677883141606 152630392552496593 223142373815683798)) (.seq (.w4 221874877500033722 91839292368818714 21749351714065182 134620937498853682) (.w4 78463935128342262 76355295125243222 98027755934647614 48204065159322750))) (.seq (.seq (.w4 80434513406266094 85922798868831306 252843266618492238 22874498888212654) (.w4 158967286011333306 137711643184530166 191761757841592554 181203341042456326)) (.seq (.w4 83959083800006374 17951529982992558 26394384362704590 216111241894499874) (.w4 22872790560604502 159529029264152822 100700741723167966 95772202285994562)))) (.seq (.seq (.seq (.w4 31736971692150686 222298683321945586 57775756309369886 80434513375070958) (.w4 85922798868831306 252843266618492238 140711287097858378 177546025963817969)) (.seq (.w4 103659978690200118 27093733967073090 260014530565834834 54541972329398294) (.w4 106750267543723594 125190288806972338 134197303451782634 47500519428917062))) (.seq (.seq (.w4 48345829307516226 130823271556253018 85922798868826894 252843266618492238) (.w4 140711287097858378 100700857646915145 227787917997973346 91271012293742054)) (.seq (.w4 78462620829419802 76355295125243222 98027755934647614 300548898792213230) (.seq (.w4 47641098029697362 227825052245630578 240035004282247725 125611324457287750) (.w4 181200180036963814 179369952563075023 235812037804622090 181206300275316734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 43417791276352394 235806462945329906 108019323218625038 97603563612867386) (.w4 253402733377033202 31877704832849870 125188987453770394 134197303451781850)) (.seq (.w4 48345829153509110 47922581589394778 99575769600297710 300552682496002850) (.w4 235672640239765842 47641098008070862 214457735374642802 4159733808300437))) (.seq (.seq (.w4 238909104188099654 108868270625985510 125611655163481050 14253964758289894) (.w4 13299819594579970 145037272677419934 104360028129658802 295342505006271278)) (.seq (.w4 98170941641530402 166847241001961314 46796634375393818 80440646709873446) (.w4 125189829243767122 90146473848149022 47641098034678154 78462620829419802)))) (.seq (.seq (.seq (.w4 76355295125243222 134201563934426430 252838890239757026 227827792292026038) (.w4 272828776068618437 125188987426636426 254808227121927198 148659065106926286)) (.seq (.w4 41313833823568694 109010339548168850 134198725033790178 29906731312155342) (.w4 254808227113669962 241863895827912655 227080644021916418 66221839528166318))) (.seq (.seq (.w4 43559066697668558 29765993819865558 215405054740726610 181203340955419246) (.w4 47641098029697786 254808227232423538 294500145880831670 55810442515947694)) (.seq (.w4 138136750624146998 79308622059340714 50738473870887526 33567911833178534) (.seq (.w4 54535778986558306 282109178223593714 102108305632592530 125188987352190098) (.w4 134620937473297898 79449183454301926 47500519428917642 48345829307516226)))))) (.seq (.seq (.seq (.seq (.w4 99579489041974618 88882675391601754 270435452662908238 294358699867441902) (.w4 36241219698852311 41315062368894978 102246753825653394 125186500561144662)) (.seq (.w4 254808227121927198 268281343121888950 23159926296215554 181203336736345010) (.w4 13308352577243898 41314740246351550 216246370033140370 169379987538515922))) (.seq (.seq (.w4 136166494336648582 299144732104527654 16538693083799902 222298683321949274) (.w4 64249680773714974 80011175617956050 274228449951287774 254808227117210642)) (.seq (.w4 294359408390379190 75460561895895 102246492075007506 97746006056440750) (.seq (.w4 254808227121927198 92538009379119282 73118809798935090 100700621621108242) (.w4 22878167931226970 181203336722188982 97327749327687398 49794869522535046))))) (.seq (.seq (.seq (.w4 224547266200013841 205127120686877666 109004369539434338 125188987616168762) (.w4 166847262540108830 214598468340222734 67767173027535873 173888509367617070)) (.seq (.w4 177543628335849646 148976315916419510 263110433159971370 113084236267456542) (.w4 125189258014952374 65515033974084638 52989723865974378 76355295124718918))) (.seq (.seq (.w4 98027755934647614 160514075561106506 252839749122197338 47782999580805702) (.w4 81987418918159690 294360825683838302 72977831680578487 237919934611655378)) (.seq (.w4 47782338117963238 130960225342129482 177366476189671598 21609095046431262) (.seq (.w4 163893196888801854 281127172522184902 89300820521716506 73121154879528446) (.w4 163928484307863766 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1453,8670902035639167459358),(1536,41874880667722946973363220560029900829),(1259,38689205301384734864285713),(1921,41874880682581249870017284874013466653),(1274,16118715063850114004647245363420594205),(1618,631422265453749318202142711838),(117,5111763969786159543062696114479134),(1185,2832513178905522537004602592686142150945275933),(353,23204159864966783779787644955581588230833340538912),(1524,23204159864966783779861923171696514973330013904928),(395,807863777838340902651109227415256294290079141777817078830353399586165493615460380),(1261,16070937647398515069676821249306033328410203129490349964378140),(478,239475541020539565521052652935572848122408097619902492),(1164,7977364109064794727926297947766835990050519368841215216171327506375378543573698857269292415554337541827228557015476187477437008111621666184787731784432494362882934746212712476)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 29906731333653041 71393287017802 27097384631213906 8092936025997922) (.w4 92541094084673674 84095500664507110 166845810916001626 97748969680342502)) (.seq (.w4 47782999458124830 47219757521896778 256637801585640762 274228467131681050) (.w4 252838890239757038 227786663683102390 294361444129639198 21041579523347079))) (.seq (.seq (.w4 38914424641884522 57494204107655822 299986855077155290 101964905190722234) (.w4 26391103100748390 77221447666494 282110724280360042 100559394349449874)) (.seq (.w4 11052911600405294 166847215180906802 98873615431044582 47782140460730882) (.w4 47219757521896778 98027756146197818 130960225324042990 227786595063503890)))) (.seq (.seq (.seq (.w4 294502177323027230 34274936564781703 9359045123834694 125327706198573310) (.w4 23159582665118591 175573235899239322 255970402366328294 104216112288436145)) (.seq (.w4 228347281578721834 105485932338547610 255934045309436218 89018688399149718) (.w4 92537782754937318 237362903191326494 257769882050567818 16541746653759338))) (.seq (.seq (.w4 134198725008231910 85922661198530338 252843266618492238 97326216169982702) (.w4 16580822390082318 289429863902024681 96618306606138166 163051855745453202)) (.seq (.w4 46092946933620362 99578724431366950 134198725008231910 274228449951287690) (.seq (.w4 252838890239757038 104328615995840182 125189069039279694 41589234568238110) (.w4 31736971668685834 272825576250084374 244994312741520182 102108155398523705)))))) (.seq (.seq (.seq (.seq (.w4 42826857413024562 21890484121437342 125189202183259014 207383618135495710) (.w4 31736971692151018 130257404310033438 100277816312533254 106722012095908078)) (.seq (.w4 100283270945116806 157561148075216358 244956590019250350 42826857421409006) (.w4 166845553049797638 195138057404613230 283237649697964854 283274909664611814))) (.seq (.seq (.w4 28781926799443137 166847412833813654 244962242133688942 98449968524627430) (.w4 199640106662009651 125195008977865622 77197263458208474 76355295124981070)) (.seq (.w4 98027755934647614 109009424727054583 98873615547043302 213149960653804247) (.w4 124766508676877942 73117662836231638 207801360472672470 106896309404500414)))) (.seq (.seq (.seq (.w4 90149145309023366 47219757521897618 4855540078282042 125327616185270294) (.w4 244959008203150038 47641098022490494 98454198990736098 2929285932454942)) (.seq (.w4 96619251487935469 132227408103807070 276487375194492586 89299703833627514) (.w4 50738293424201922 23159556828367786 27098827876663378 203013850579402910))) (.seq (.seq (.w4 125609091226997678 97748969680342502 61574139445580830 47078130887496434) (.w4 48204065159322750 157563334244503174 98027755982882990 244956654443370834)) (.seq (.w4 47786620268910922 177303034135119178 101124564871616041 125195008974723090) (.seq (.w4 90145378674871002 170645658521766034 164453191853738106 230141148682980066) (.w4 33008204620436506 125186968722415662 98868964071639770 71444664746850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 289889571431847902 99862248125701633 224549387914644250 289851930391021598) (.w4 492600569042406 207382541012370262 194576138213852090 27092136254833298)) (.seq (.w4 28787011859710218 244956654516767566 97746014742842854 170647075900429342) (.w4 98447309815089274 204569655355055178 47782763363111294 134196212616725834))) (.seq (.seq (.w4 257029314847378146 43141849124245182 36384529871471810 102106016337302814) (.w4 222298691937308134 177294929401418782 295062576097725241 100703082704603994)) (.seq (.w4 11188959042407246 125330553981962914 98873615431047342 170645658521766402) (.w4 134194631857342586 48345829307517666 254808227252340058 227789867873537670)))) (.seq (.seq (.seq (.w4 132792750381898547 774341997173294 216246589006091914 125330553870812042) (.w4 254808227121927198 235777077870401206 22732053065700918 110415803178227462)) (.seq (.w4 282390738920478698 112661890754872706 125189829249534890 57776834389940398) (.w4 252843266618492238 80438950197791470 100282059860941898 41589234827632814))) (.seq (.seq (.w4 31736971668685834 66361008193508382 110556540586626898 106750916243955546) (.w4 775570187157662 28786771529897574 100277915228381378 134198725033922022)) (.seq (.w4 274228449951286890 204569715454450706 216287318382287178 282116582547722233) (.seq (.w4 21891252908267270 125189434118439814 271597155541519066 226236992275942385) (.w4 58055878294572102 201749206090716246 23157748817923094 9359869831873938)))))) (.seq (.seq (.seq (.seq (.w4 5559154511776914 271553862284154506 222298687642212354 47078130941367326) (.w4 47641098003482058 274228441361090018 227789867875371758 216287318382283398)) (.seq (.w4 12037369590782381 223139985736794586 108582341770021562 183171505568946778) (.w4 50180849571136898 106471348159974266 181202499228995046 47782140433600230))) (.seq (.seq (.w4 98453589268694346 294360233008368262 74421285198255 5563019923100962) (.w4 125330553783391518 190383515900513774 141375593794044413 21603769266279970)) (.seq (.w4 96616983889382030 108863820993203250 183171505568946778 103654691571697026) (.seq (.w4 231307871154670514 97748969680210158 47782140433600230 98453589268694346) (.w4 94793650002402378 11048221490092850 231346229576931330 71474738431169))))) (.seq (.seq (.seq (.w4 23152577670095038 112663801874285166 107562941012708838 288582879418712506) (.w4 187540745662696498 23152830981015054 105345173352416658 141376616095616146)) (.seq (.w4 95772189401094574 181202499228866562 52144684736384742 47641098003482190) (.w4 204569715454451314 244956491355065038 19354558430027950 107461505551762786))) (.seq (.seq (.w4 777004694831874 97746010520228842 60307450470794966 22870505475081566) (.w4 231342776371055630 19354774319074169 231305921326285326 158822953609137194)) (.seq (.w4 57778268959738894 97323969756464886 105061507966507826 216252164058975718) (.seq (.w4 76355295316086406 254808214155887934 47641098033632950 294502177432608370) (.w4 109564205769071023 293653543428233774 286332522509309554 64195450))))))))
def a6 : List (Nat × Nat) := [(1247,25922542306422698228812426333537910796),(1618,72845418205378003589357598),(117,5111662448729964284903712149315612),(1818,6110751314287200298206579809429050648377417856),(1185,41873278325168447003515654006030712849),(2012,628949711138946855765979963469),(1205,628946082885631366549702295569),(2059,53174880352675109611783850438422691869),(1259,41874880682581249870089346316342091792),(1740,512550702685531438886148333598),(39,940910596906454225513324585019),(1352,5111679769009148800468174072553531),(1536,623984346802874594036571136030),(1643,347122411563229148606845639542925754105886),(489,29804662264925350256132741555147966298004300487249445490018357758644539512656246108389173895750721540)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58479860302158837 84518082430961454 96477564824526046 50173887429024174) (.w4 125189829249534890 91270260674468014 130958880825345494 253400302585715018)) (.seq (.w4 78462620829419802 134619520087688534 252838890203848906 47078130887496434) (.w4 47783128314482406 98452833354450250 231346229598690378 235809714252486277))) (.seq (.seq (.w4 181203349545490266 125332928871465226 15272991893522343 235668109117162122) (.w4 62704080949283554 97328341985854798 104183020899475634 102532498007594078)) (.seq (.w4 58479469630524334 260015089023652042 50175008456771666 774883031321486) (.w4 229479533568923274 91270260622429670 244957595041204642 81987320130505506)))) (.seq (.seq (.seq (.w4 48064246762505566 295341727575377234 170651920661420034 134194631857342586) (.w4 90148604263860962 294360825683313998 70916498561455 16683497690697422)) (.seq (.w4 235811745784726030 15272244628360090 104360041071575690 102535195487312426) (.w4 10766755111963534 125617221561420450 181202499319303654 47782290758371842))) (.seq (.seq (.w4 47219757521896778 98027756146197818 130960225324042990 227786595063503890) (.w4 294502177509022514 235814752219732399 70641648211802 23154523290272650)) (.seq (.w4 125611457604952302 98449968524627430 94793650002402378 210374419699276594) (.seq (.w4 27092252393670565 125327611890302998 104638900360742823 257487234378564962) (.w4 172479330430290834 134198725008231910 81981023677515478 66084619571496286)))))) (.seq (.seq (.seq (.seq (.w4 20055144948146350 195563740393312274 99861496590042114 63264350816242302) (.w4 262126546535780770 492600569042406 207382541012370262 66082811345437626)) (.seq (.w4 68610232291628442 125188987453770678 181202499319303662 94084971710189286) (.w4 130823864214422862 94793650047356554 2047752561302322 203013850600112218))) (.seq (.seq (.w4 210334278850249522 294358699867441902 270152524872130738 221451951971179050) (.w4 64253082326990938 47641098008070658 47078130887496434 98448864674258546)) (.seq (.w4 204569655355055178 216246206955326158 296607462024126638 104462498567228370) (.w4 48485935261752802 181203336781826962 70162466713084082 21610057180187230)))) (.seq (.seq (.seq (.w4 252277529337858770 11752119320644510 72385380941974 80573743439481750) (.w4 281266999383365478 222298687642602422 57775610247580378 67485504758941006)) (.seq (.w4 47078130887496434 81987418931138278 98454241893221726 204569655355186250) (.w4 11050815776557774 181205935096135770 125192947524769794 270151279544082606))) (.seq (.seq (.w4 210335099287701534 56795052143348510 170645658521766402 274228432770893946) (.w4 130823271555862246 244997765969157138 237357087768515561 101830833653220150)) (.seq (.w4 106468255777360602 256920251670006698 48064246953086598 47641098033628498) (.seq (.w4 170645675702159642 254806642258937978 261000307220218502 134764513887847742) (.w4 98871077204855590 46798648747428998 134200146779505974 179414096373812710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 276339538049441473 57776834346552302 47219306435773774 48204065139131706) (.w4 50174359899407842 228775382463453187 222298683347632550 235918197567455878)) (.seq (.w4 108585953943296002 62700511839849958 252843266618492238 94794474520644334) (.w4 84517475839090862 110414033763633234 105064501539965994 295345460019532986))) (.seq (.seq (.w4 112523060136451106 46796634463997062 244956662985327902 134620937498859850) (.w4 91271012217065206 48345829112874318 47922581589394778 47078130887496434)) (.seq (.w4 254808214237027954 294358699865607814 146441516445636939 79447998020520402) (.w4 244991237483857514 125189094965054469 272822852187034654 125189962522495794)))) (.seq (.seq (.seq (.w4 98448890444057306 179410643061377690 127438901662130553 278594288601992006) (.w4 64250758802114898 100280990233593670 88456897220157614 137580096913478062)) (.seq (.w4 100277915194034870 134198725008231910 95492827695745774 179409054004742906) (.w4 22448357590766629 272822737383394138 294357986675592678 36240777446596987))) (.seq (.seq (.w4 235813966059078430 28930678706738770 301533391052672026 125188987453774426) (.w4 274228449951288810 301574236186417770 2465326349095805 135462931598740178)) (.seq (.w4 158967423601151758 64250758802114394 252837610182215890 181199845034625774) (.seq (.w4 47782819143293546 98870999960323402 204569715483020002 280282093759340718) (.w4 179379131067993042 98872180911967718 252843266618492238 227789867875371758)))))) (.seq (.seq (.seq (.seq (.w4 95497646660059442 101831898720277483 98027627247372850 301574236266237414) (.w4 137576377605360593 253407049841052002 134619228078672110 47783162708430566)) (.seq (.w4 48204065159316810 98447335585679542 180503200265642158 102248897012368038) (.w4 222298683484739782 205872744105841694 189368486097780873 94652242402804534))) (.seq (.seq (.w4 92537494980333906 96620381123972582 101831898720274803 129834290909874546) (.w4 72277223842189730 125188987557842542 47641098021572326 252838894419249902)) (.seq (.w4 179376884697340522 254812174240645426 294361444369634998 2465816050043251) (.seq (.w4 89019182337296590 263112872807435078 84095500593076386 134197015611508570) (.w4 47782999448160034 81987419075315018 98454241893221726 10773369454271562))))) (.seq (.seq (.seq (.w4 294355371252061214 106476463471495655 10771891874236902 181202499228863130) (.w4 47641098041757414 227789867875376754 100565274203165675 99717379118271314)) (.seq (.w4 74384644092399818 125188987489946454 91270024349290214 48345975141762382) (.w4 80434534810322266 107983435400284626 293229874946317910 285912822629077430))) (.seq (.seq (.w4 108863679333863874 125188557919297098 91270024349291550 48345975141762382) (.w4 100277133556647258 98449839589230830 272822933749599974 159988869774904142)) (.seq (.w4 274093446253712121 100987581321382518 192744708414177702 14707911526649946) (.seq (.w4 191755740565143638 214835778153158406 272824639941313190 125471295653743330) (.w4 57776834389940398 61574139405993294 48345167687386430 273122650))))))))
def a7 : List (Nat × Nat) := [(489,2596428233036064196605009620877341),(1862,239473805030106450201321812864815141163204060677144604),(22,5132043903509990942187367776370716),(1536,289609705505591921739250651703756206034550486557327400),(1618,7637573596595813310494),(1740,50059274728525796576331968185620069264466079121438),(923,33234472853655835756915874527623725088),(2142,35352914542353016541882357073626134626760567242784),(1619,35352914542356174127691863169329405151639924637726),(1274,4198815356399873614920317883629597),(604,2372493933935504201303616499578085649392280918908071051294),(1136,39880896786314866244888402934117277728),(2083,1304291921214506838356679118903951845788014562747291445350492037971998)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107004625282211981 47078130873736878 273278489085281970 102817073936929069) (.w4 47218915718143666 89196203712775482 84831151095877985 71375942389589)) (.seq (.w4 161358509221944874 235808382689805934 93663682664013914 125613106919184946) (.w4 64249680817490650 62700314226395762 130823864214422862 108861415859493906))) (.seq (.seq (.w4 28927749348065418 125330828748327738 89201366406597358 97604748874291301) (.w4 102810502772888314 107038056200081710 96618315266462982 203013850579405286)) (.seq (.w4 105908286466496198 85084760376544058 125612174810485186 57778268856978918) (.w4 256642525969057102 274228467131681050 98451347055778122 294356552337005642)))) (.seq (.seq (.seq (.w4 83952181960411507 47783162676316626 48204065163773258 176414812360640754) (.w4 99853701124653398 163052839284968246 85923107995323098 61574139405993294)) (.seq (.w4 130960225130579262 293265561858804558 265360901685973177 293229505545312454) (.w4 11751964710080410 214842366601789474 235524897846004570 100558621363735362))) (.seq (.seq (.w4 101826671739079482 95772202285994562 125188987453770098 134198725008231918) (.w4 47641098003483386 81987419075315378 98454241893221726 294500145978612810)) (.seq (.w4 141233403612209326 68470886362058958 103098596417405786 276621197790217838) (.seq (.w4 92115931073940566 160516081343989550 181206300220006126 57775361108414194) (.w4 52989741026837838 76355295124718918 98032029427107134 229480190794075782)))))) (.seq (.seq (.seq (.seq (.w4 254807677332822354 100279658862417590 227787445366361830 157563427598344366) (.w4 125188987397016530 98872180989692634 274228449951287470 85081285837134922)) (.seq (.w4 125194600955938607 276658813154560730 47789514891533621 294360233188853066) (.w4 33570106513858879 95217520134390626 299420756933151446 143626006571059406))) (.seq (.seq (.w4 134619232371541518 88877487054458598 98447318405285346 98169296627899466) (.w4 31741154915847950 65520252312297198 163047238653382118 204569655355049818)) (.seq (.w4 181202499204352394 274228449951287922 72135746400395438 66219077871797982) (.w4 227789867763043814 3274237453869230 915393093636406 107455956526107322)))) (.seq (.seq (.seq (.w4 28926040004303954 61859041789416054 110974617082071282 64677317721263058) (.w4 134198725124230630 47782140440546042 130823271719961930 227789867873537674)) (.seq (.w4 294502177386861546 80573760567936815 95772202428861254 125188987416020782) (.w4 47782140505691166 204569715618153802 15415476296980810 57918267590249446))) (.seq (.seq (.w4 97602167634857018 94514116380008246 89299957236702518 73114789603773534) (.w4 50744907610261718 227932954474258254 11196956193396362 100143289539167030)) (.seq (.w4 125189829317429618 181202499319303658 90144549638441722 170645658521765482) (.seq (.w4 274228432770893946 254808227088240358 227789867873537670 83959082799964334) (.w4 106476575140645235 134197015611509106 274228449951287690 175541789359938634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 255368857741888150 181203336728480858 169380571648035026 129129637102815458) (.w4 67907996500401243 127444923365918718 113226477064094334 47785907274059238)) (.seq (.w4 76355295143986506 52574190041369314 294501563171145022 269585941640093870) (.w4 250166827840111014 127438820095629062 23861560818466818 125187780498497482))) (.seq (.seq (.w4 130818499924662446 255372633037409930 134200146678450814 85929408670402770) (.w4 80010776263728146 98876454357763406 204569715483020002 70443958766248110)) (.seq (.w4 130817258681734298 254809683226332810 274228449951287506 213398880981033138) (.w4 38493019751912902 196681325023920382 51020477269085206 125471295653741450)))) (.seq (.seq (.seq (.w4 130960225178424350 79450772593249034 94513016821581438 169381662699097894) (.w4 254809163391895778 62700589244024194 85929408670402338 252843266618492238)) (.seq (.w4 51061506916292278 42855877337486669 71474734105802 31737031821172926) (.w4 51020554410068886 125330553889950490 170646629308632558 98447309815089274))) (.seq (.seq (.w4 98026677928530638 94506737644408406 64248576904337970 85929408670666526) (.w4 204569715574905874 134201563934950734 124209789792002222 79311903415671514)) (.seq (.w4 175570018959557562 105905645056890842 255371430452988814 99856132104852174) (.seq (.w4 93667999140220702 98032055215268190 181202499228995046 79449183422058214) (.w4 47782819043936650 129134361730155850 179376884845710062 294355474300213578)))))) (.seq (.seq (.seq (.seq (.w4 14854404458454107 147287663665547962 3026304849478622 207382541012369422) (.w4 23861560543871930 112804410559104546 227932155708771410 222298691937308134)) (.seq (.w4 64249680773714974 274228449951287030 204569715454450706 294357930919270730) (.w4 109572821360745563 71990380206819982 93523503482865242 74099973491593634))) (.seq (.seq (.w4 80574099881529826 66079500028942470 97746006227092886 64249680774239262) (.w4 57775610216515150 79025553602447906 47359614432381358 47078130887496434)) (.seq (.w4 81987418931138278 129135014354683230 252838894419254346 294357931043133110) (.seq (.w4 185565553453932722 300267586833158862 66782307178977842 64250758802115298) (.w4 80011175617955274 252843266618492238 185606545929997910 96623095565978665))))) (.seq (.seq (.seq (.w4 49617783906965498 105063689762177702 110974947790621830 10766755186936786) (.w4 3032811937008290 98872180989693414 47641098002564898 130823271556259442)) (.seq (.w4 94793650002402322 109247569025504234 97467743947264974 108306626345894566) (.w4 134198725033790558 299181699007583926 4996187315050093 133353320883225534))) (.seq (.seq (.w4 40041033184646558 125335694857803298 229478004740787694 180502628860008786) (.w4 97604349438662654 184021681385966666 103795682472170234 125189447142016114)) (.seq (.w4 134198725124230634 98589614976337354 191584415667258914 194717696080154150) (.seq (.w4 241576807270645770 71393287017802 125332241698199514 180534017686182062) (.w4 40080529598121073 266211511217359869 247958230 0))))))))
def a8 : List (Nat × Nat) := [(1941,7849859553603974176580001329430568),(602,1247918824308831417892238188693),(2031,958242668320201811040212009119),(2127,23203947982023777857531898804415596830273320468618),(1274,512550702685531447133827866654),(604,18300318671531375452305),(21,623984346802874602284250669086),(2125,23204104066817409555327029279184998439162837467166),(1282,8317521830438016455435780940470228026321691171737814433475150167192327085320382431261),(284,337581378148821916071793998011883151663129),(1891,67142340520709910112590895279531962012016574305377127159055340580131816094815128429764624)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 242984907930017165 102810519953151086 180499155369133170 57774330424004070) (.w4 76355295124981070 98027755934647614 77619617580125782 180539996386167538)) (.seq (.w4 241858660200027461 29770013909259678 33572219785648850 105483475719356418) (.w4 222298687642214210 47641098033632286 47078130887496434 42189118095428322))) (.seq (.seq (.w4 207384061518880917 40039817793045434 105908213447333850 98587897103715294) (.w4 72275776489196210 99433919872179362 300547730473294386 275080034772518762)) (.seq (.w4 222298687642209778 85922197418480670 274228449951287030 252838890239757038) (.w4 100140197112780470 299181699069706326 57351748477455225 100136992940431570)))) (.seq (.seq (.seq (.w4 231901169364175826 194717696159585529 498910047440558 98164400462562234) (.w4 112808074113390554 158826217806043582 257903653136959982 80573743515502114)) (.seq (.w4 106471296623640666 222298687642214710 47782140464665630 47219757521896778) (.w4 98027756146197818 130960225324042990 179376880503954450 294361444117056286))) (.seq (.seq (.w4 96335178011812151 196826224432972198 55240192335612818 102534228943898630) (.w4 241725808250522550 3173369061121878 299140454234521914 64252193321324006)) (.seq (.w4 85922987620369866 170645658521765482 274228432770893946 254808227088240358) (.seq (.w4 204569655355182726 294493286892378442 147848117303877806 3034985143535446) (.w4 134197015611511786 47782337993049406 254809163555210570 204569655355182726)))))) (.seq (.seq (.seq (.seq (.w4 66890966624573770 68752348358185190 55810851852065370 146441550722696814) (.w4 236232029712617530 134617093455810594 57775163545685734 47782423906944670)) (.seq (.w4 47219306436822346 47359614432380218 48204065159322750 100283176483888754) (.w4 294360233015838958 100846736299296627 169631068185365990 67070056946933326))) (.seq (.seq (.w4 181202499233323578 254808227089026790 179372967810373302 160937490630346611) (.w4 80578643892177362 164454854056282926 67064335936979250 222298687642208994)) (.seq (.w4 98872180989692634 274228449951286890 227789867875371758 111360585453865742) (.w4 106330271509714786 181202499319303654 98870471516688766 159214196162105062)))) (.seq (.seq (.seq (.w4 80434053792074194 22312197390043938 96617593748267190 57217573737799298) (.w4 74100488938260078 280280393881555426 57774927381072114 98447318405285346)) (.seq (.w4 254808261484021470 97750554450920782 294502177341510686 100844837924675359) (.w4 159425919911923174 161076978329657117 31745351121176818 67066324623761266))) (.seq (.seq (.w4 98872180989692634 274228449951286890 227789867875371758 67102071536028430) (.w4 125189094721392237 270576386722731038 47783128339778362 47219757521896778)) (.seq (.w4 280739109317707066 210619778322866313 11196956380567126 237923967617015594) (.seq (.w4 279302094865370726 222298683351697414 47783128315270174 47219757521896778) (.w4 98027756146197818 252838890239757038 179370807441823414 146410739921782642))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137579907999010426 50736206198148190 125189240834427122 90147891153017006) (.w4 170646023603292306 157557054924327034 47641098022488846 96478539837278970)) (.seq (.w4 61862675412457315 67069979709736966 170645658521766402 274228432770893946) (.w4 130823271555862246 227789867873537674 67105580771775466 187533414297701409))) (.seq (.seq (.w4 58058403789741698 104780574107309142 210754855068044382 108299956204935702) (.w4 125330553852857434 134620937473300654 47782140433600230 47359614432380234)) (.seq (.w4 294353335308716782 34132906304112143 70388098997386 127443299741271102) (.w4 125189253723398378 134198725034053098 204569715454446330 173852256531448626)))) (.seq (.seq (.seq (.w4 187536081316158838 58059804017893058 270571276762547586 125330553950110130) (.w4 134620937473300654 47782140433600230 47359614432380234 50175373560187630)) (.seq (.w4 104327254491203106 294639534746704006 108863773971121294 27098239572579414) (.w4 98029615800713238 134198725033922022 47782110375774970 47078130887492938))) (.seq (.seq (.w4 67063077527948014 204569715574903786 257028112256540274 105764224877399754) (.w4 180357116503196714 256214270590783014 104078506093512066 125330553853250498)) (.seq (.w4 56789537328926190 130818499800270158 67063077527952402 204569715574903786) (.seq (.w4 11048221490093682 54861419179349714 210759978930867345 181206300275052006) (.w4 28783855149715174 256215546320294999 108863773792215274 10768091013387350)))))) (.seq (.seq (.seq (.seq (.w4 125188987387582162 64249680773714974 98454241892697422 204569655355055178) (.w4 67066887163943242 270571017943359662 106330477706019250 98449968524627430)) (.seq (.w4 179376880503954506 5952432807282546 30194275244249346 102530449298235546) (.w4 222298683347635118 1625441324307486 28784641226113046 181199982513389615))) (.seq (.seq (.w4 102809957262990859 274798920349457930 184017167324220066 125188265867678442) (.w4 57774927380680434 47500519419479374 100137615716975938 235920190537664518)) (.seq (.w4 62700511762777522 294360825683313998 107032339764905399 27095267319290642) (.seq (.w4 203015113295994378 98451402991668710 42195049380384390 10775010137541557) (.w4 277047078120260782 294077959140742254 222298687642207634 52989427575231518))))) (.seq (.seq (.seq (.w4 227786629276828998 257903494130109198 98589666713737454 96343334262607466) (.w4 170646955818291618 134194631857342586 47641098071514186 204569655355186802)) (.seq (.w4 98025325130745862 105876049763049646 54542049799511562 47641098033630694) (.w4 47078130887496434 98448864674258546 204569655355055178 42821046372735306))) (.seq (.seq (.w4 95772545966216618 74950647598879150 97745245905690458 98447636280710174) (.w4 111253953159039218 32976375697837542 151505214068949706 37507857210085782)) (.seq (.w4 41026096694625210 282393170037383350 31745351006621222 134198725033790554) (.seq (.w4 28783855149714170 109845762229177895 9360015956705518 278733647262711854) (.w4 146158783089153674 136165265977181822 145453880139909178 135497970))))))))
def a9 : List (Nat × Nat) := [(1274,62567003042943735092060190),(1678,33234229425126510679738618363836104734),(971,745941322544824255152170382381348359102592),(1132,628933992077773618874967236638),(923,4056942487018534638295394839797818),(476,62567224448917411973406750),(1922,38689795628727438995218461),(365,8449550133749412405386),(387,62568331253561834546503710),(905,410085304656028688877931785757811515840942390058106910),(1033,1908627462236103775486812678662795391418325443071296438124837438915762680805594810152833113643956629575186663526729311395785801781256330128483266159207291944972)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134759969885196325 57775163523794270 52990325171620386 76355295124718918) (.w4 98449968399713598 50316596375388978 97744185130027618 169380606012625950)) (.seq (.w4 98869539460548834 169421734652087010 296463847819647029 169380825065262046) (.w4 255089581805340670 61859368364085258 134198725033791014 47782376663747322))) (.seq (.seq (.w4 48345829307516234 254808227252340058 227789867873537670 67063077562684394) (.w4 103058916289093806 151224215900193906 253400426981432542 47783162708430578)) (.seq (.w4 48204065159316810 98447335585679542 181199844852173598 134197015619242226) (.w4 15559754023083231 40043205464396830 181199844852174310 172474468538555475)))) (.seq (.seq (.seq (.w4 110130050378171038 103097995062090990 134760253327482246 170646616312318714) (.w4 98025097350023290 10772613350228738 37936104048104478 125332868741661662)) (.seq (.w4 79063104581993266 69881426471488545 110134942302669514 79025884510094690) (.w4 260015909427416038 775119225684738 10772553409036302 221454949887839182))) (.seq (.seq (.w4 50315668692863774 179370807292134926 181202499228995046 47782140440547046) (.w4 47078130873730378 256636272497068214 274228467131681050 130823271556255318)) (.seq (.w4 227789867873537674 634140277186734 238902455570727658 97463689347664954) (.seq (.w4 186693743739210758 264805317624664266 83954887598610594 101545493123763286) (.w4 97746006139538382 90146473848149022 47641098034678154 78462620829419802)))))) (.seq (.seq (.seq (.seq (.w4 76355295125243222 98027755934647614 185251417669701254 106751839757601234) (.w4 134196633373576330 185317541682809378 90148015683345765 185325070760346958)) (.seq (.w4 185284290257687737 46092955556315458 227789098932438326 254812938815082118) (.w4 81985116853966518 76355295125505374 134201563934426430 104327907326233314))) (.seq (.seq (.w4 28930764416421686 125186981776263994 235805895907150554 31740136891949082) (.w4 142749950211457646 301818370849177974 211610906329838 245241045863038978)) (.seq (.w4 125193819195382090 97748969680473578 235813386330115814 244394726724013554) (.seq (.w4 254808248593358874 204567469116293410 152352721887142066 215258935479829434) (.w4 97743171396633370 31736537721274658 32343425337459310 190774954723311725))))) (.seq (.seq (.seq (.w4 28928831681135330 78531333391086 32306737736652778 125189829179933294) (.w4 23010890822258154 105313400457335838 102112325904963566 98871068540997106)) (.seq (.w4 227748620014649998 5846410615655094 125615404810571494 130542844687486650) (.w4 23010890968533762 101091653680043038 21752564298488442 23014399836490394))) (.seq (.seq (.w4 208503006947152926 125330566859391350 13762619278557474 13724991329733525) (.w4 98871068541001566 181199827911907886 16402743370681842 227509135912796166)) (.seq (.w4 31877704885665858 125330553870813850 132650612566720802 290133550277697714) (.seq (.w4 102218854896438186 270429315391363218 97746006306259826 47641098033629946) (.w4 78462620829419802 76355295125243222 98032029427107134 83390795328458334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133918289412430154 289152628160270038 181200218494144126 204569664060459778) (.w4 221281086567026406 202738916927146014 99578393930308886 129415072024958950)) (.seq (.w4 125193772166089474 170645658521766402 274228432770893946 23010890822520550) (.w4 227827792368047798 21887795464969749 23010890847817970 262271831312143390))) (.seq (.seq (.w4 105348583701024426 10207288396155694 262271831355659294 215406888732790442) (.w4 294498724163423730 9499954571679723 125193192116912190 238485203809929886)) (.seq (.w4 149536932532948466 7674803979618942 15414038736604230 215402164144243510) (.w4 181199827759209750 9782168121708166 96478496790347786 177231678640955570)))) (.seq (.seq (.seq (.w4 96625440722721030 47641098009516006 47078130873730410 261146872967011954) (.w4 26388405893139170 207382540992845794 23018063326675898 125332263341326626)) (.seq (.w4 270961419894459118 295346215785923382 96620943738737058 222298683510037034) (.w4 47641098008070658 47078130887496434 130823958749978226 134196186834734730))) (.seq (.seq (.w4 98453357085131502 204562641561131338 294361444314715166 91833266327691599) (.w4 104221085932920550 47782999490759594 47219306436822346 261142402070807866)) (.seq (.w4 215118056382466786 98453357085131006 299988525603297610 28929823830903482) (.seq (.w4 67383602511020322 94508601563087065 112804384959307494 67351901234995014) (.w4 28929823906529718 47783128430218726 170646083724445002 274228432770893946)))))) (.seq (.seq (.seq (.seq (.w4 98031630073142986 29906731311763174 191755736270045462 245235075637909254) (.w4 181205759001952910 215264939935731178 102219756988735822 125189069216227142)) (.seq (.w4 70641674950830 23010890822916922 225400241512485918 70495646195526) (.w4 98453842644766342 47641098033633610 47078130887496434 10206459475467890))) (.seq (.seq (.w4 227824339236094606 108861433186948425 244394696660418950 289154019792984622) (.w4 125615984516991746 222298691937308134 204562641561128678 294500145876374558)) (.seq (.w4 85082784688412647 222298683328498582 47782999499150366 225432514963506506) (.seq (.w4 152914229683884273 215124129387453018 235664926406804206 98454336580819770) (.w4 134196186792005206 274228449951287030 204562641642258722 215302155947807774))))) (.seq (.seq (.seq (.w4 125334895995852105 43812707183957022 267475034838731070 235813120073597810) (.w4 99152135437099034 134197015637200510 204562641561132658 96482499760428062)) (.seq (.w4 143877061404465126 112667843429335042 267479372897651438 97746006236662454) (.w4 47641098029698790 204562641561132658 294500145876374558 208507281430845415))) (.seq (.seq (.w4 15277566144092218 125330553870817870 23010890938256878 109817974794818590) (.w4 110552271435797258 212585872553611502 56793106559081498 47641098001385286)) (.seq (.w4 125189210764156530 110522388333399782 97182519371567914 72836913875323954) (.seq (.w4 256642839579265746 84521136270155006 247349457988552534 214135303421101442) (.w4 28788248986851298 215296164456765462 0 0))))))))
def a10 : List (Nat × Nat) := [(1453,932320995678199838),(229,21270183511086999033968973730912919563),(41,2810190656633565800436199845396215531282325535),(2007,495228609300404531056112558109),(97,28912940213564684286954251186784690187),(220,21269919817479230338526711463469621259),(1921,46408052099177387258629939015085990934566996082716),(54,5865485294169038147383473587269751686259941382),(2001,5664733686728343330059682105218048253717897232),(1618,62567224448917411973406779),(1601,38053350268981459886103880087758282780),(1757,38689795628720290961678367),(1529,1624440463879043897530828319973086418633581282108522045808719083864095)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134196178118186981 274228467131681050 204562641642258722 215302155947807774) (.w4 13725218952121369 235813120073600734 129416944823113286 254812947287575298)) (.seq (.w4 222298691937177074 81981040857909762 48064246762505566 47219757521896786) (.w4 98027756146197818 181205759013880098 49612196023140743 70641674950918))) (.seq (.seq (.w4 277331190344391210 98024079519058670 47641098008071910 23013549325491826) (.w4 235709091715946166 235813119978970629 130537046523322418 125189829387689942)) (.seq (.w4 81982028739840762 48064246762505566 47219757521896786 10206459475461434) (.w4 96481078228484750 47782338010750106 215265180617606474 186380444312738122)))) (.seq (.seq (.seq (.w4 98452128952812794 66084112989752918 134196186811009718 47782337993049406) (.w4 23010890986620234 227786517732333238 152461077531531238 73120656546011034)) (.seq (.w4 109004369685448066 134197303399615202 55523690135621366 47219757407339854) (.w4 48204065159316794 274228458541484214 148973841068302510 151788574584802002))) (.seq (.seq (.w4 62138146041827726 181203336868207642 47783128284204774 81987320148854090) (.w4 48064246762505566 134619520298452306 69034500940865710 52433130548168778)) (.seq (.w4 51161206124256954 156010505904653746 98590572798219566 224553416604322350) (.seq (.w4 97461370022462394 262127564355862530 277331190190906170 84518262799010542) (.w4 66084112818707490 215123785973695894 216947716847377270 23017530951146026)))))) (.seq (.seq (.seq (.seq (.w4 134760253353036494 91270617071945506 53974430998922574 52989135437105434) (.w4 48064246761719110 47219757521896786 98027756146197818 181205759001954974)) (.seq (.w4 101227044017873070 169945016262267030 208508269182652758 132649169460858634) (.w4 72273842866494 208224221658155346 102251907968207686 228494543057393230))) (.seq (.seq (.w4 125471295653744114 134760240442579118 83107447570236734 274228449951287690) (.w4 52573043424166178 254808248593356470 173288713979764910 2187252998931290)) (.seq (.w4 107038056143197886 109001655153917954 217377320912754714 31737186462009662) (.w4 101123199086826742 125189829323726394 85924332099276270 10211836693906766)))) (.seq (.seq (.seq (.w4 204563543726429214 186169495883418370 235813983240524609 15414811571981330) (.w4 270996208031699146 31737186462011162 108583437165332942 233838663608109882)) (.seq (.w4 186128306932089506 125189829387684610 98872181027966442 47641098034678074) (.w4 181199827731684978 186166755505937310 235528746102360893 277185595107384942))) (.seq (.seq (.w4 163047461984476846 102108168185512358 125615439157073674 47782999465201126) (.w4 47219306436822346 222303463585416506 52573043404377710 48345829326789758)) (.seq (.w4 130960225342129498 4155851249097982 493425184015086 33572219785642834) (.seq (.w4 204562250937991170 186128332796269598 94223865640755374 15417955742059134) (.w4 28928831931484858 70495594679098 64250483924605754 274228449951287030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 98451403065458978 134196186764877054 94223865640755374 15417955742059134) (.w4 238487248445311674 159948879311995702 98027494071147774 62700511839849958)) (.seq (.w4 10211836693906766 159992322980779702 147425729679395737 230883030147732190) (.w4 125192578027031466 71174282218202 10207301384738842 109817008674509854))) (.seq (.seq (.w4 107596350548807774 215686658491485106 85922197418479078 8945199298708814) (.w4 130541478784996294 71393287018278 125327044986214426 200625123095943726)) (.seq (.w4 228491141545528066 52573043462444062 178147463378966198 83253614107367245) (.w4 125189382573591410 85923253980435486 248761879456187726 294355027623609814)))) (.seq (.seq (.seq (.w4 22307482486478835 107456227068415018 256214798799144726 97746006065747954) (.w4 47641098009513702 248759040447946354 294353971061654998 83254042504437938)) (.seq (.w4 58906110169386074 125188566595870046 55522672235319014 95639492125590862) (.w4 26391171776060318 125615439136751618 254810752628228386 178076180880497690))) (.seq (.seq (.w4 112803637468011634 173602632037764190 139545306455671206 200627420935953186) (.w4 125193772051925762 47782338074185198 52573043510805834 222301835885611654)) (.seq (.w4 71393287018278 10207301384738842 294356281732306614 216531821108633778) (.seq (.w4 236937091618112126 85079266139803122 225392060612676738 207520375294723458) (.w4 191755740565144338 208506847550184702 217087577966843654 98027494110599758)))))) (.seq (.seq (.seq (.seq (.w4 134199979164372454 47782290784585506 181199827898008906 159954398299757470) (.w4 228916982005342382 104357524211964014 147430338141424638 83251157290653374)) (.seq (.w4 130537046390277870 47078130908465882 47641098029696802 108303027069329010) (.w4 108581341002796054 52573043380389622 294357338242094774 85084412484292671))) (.seq (.seq (.w4 146304395419126510 222298683289046030 47782999499150366 52573043510805834) (.w4 53658082066110134 70862805067958186 272685349846059882 129552176131936026)) (.seq (.w4 83251157412809166 134055268951066350 77617693586299522 85078373914969962) (.w4 109004498399857666 23996465488402934 98028541928213206 98872180989693414)))) (.seq (.seq (.seq (.w4 55523475401148194 47641098034678154 47078130887493118 274228458541484214) (.w4 204563543726426782 136313454219862190 184157977846028818 98025681499133654)) (.seq (.w4 47078130985143002 73537873904863010 84380493057164622 73298030206715622) (.w4 159244685061852981 28921629039859246 105062800734749574 73257249375587150))) (.seq (.seq (.w4 98872180911967718 10211836693906766 204563543726429214 100280341762083586) (.w4 235805728472860707 15410770131094162 270996195147187862 212584858998608698)) (.seq (.w4 125330553870814022 47220444648773806 47782196266992954 10206386591434058) (.seq (.w4 301355967022175262 83107486399794978 59576340966738270 59641331167593350) (.w4 181909575324992441 31737186462014230 95353086576888566 227250606))))))))
def a11 : List (Nat × Nat) := [(97,5131989434149332296611549047005243),(373,7637573613639585865787),(1322,539804425459706388787967565901),(1532,2843664912635107428200037669573026133169512488),(1537,21270183461567281325793042477604921373),(1136,76169964371470363816370253),(520,42374254114758699801082216234753990733),(2141,165632246212178505511690415),(423,188588702590092672115356469282067490487441276535259167),(1733,4572607002190339405794983484389594409837268295772832419288770203309049085692796300457126370992132)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 88317895972166421 100277696039159870 97746010447744498 47782565674553062) (.w4 10206386591434058 204563543726429214 62138176034118682 167873622308887626)) (.seq (.w4 135464438959900973 63549253313564438 210897147160105702 47222957204638434) (.w4 83107486240933178 99157929334474062 237924500160842078 105029958385606830))) (.seq (.seq (.w4 150944394487470146 248756528007548390 99154441967175126 85469508970552394) (.w4 60730071059597926 264940304216169486 83251419184434966 87190986592683866)) (.seq (.w4 294354353201810102 238486306647941298 72132109667863686 188804462580663966) (.w4 254812947402525442 222298691937177074 65515261574056666 47641098029697650)))) (.seq (.seq (.seq (.w4 48204065139132834 170645667111962806 274228432770893946 181199827733909222) (.w4 96481791051504542 190739604189942210 98165366865075758 158966388363561890)) (.seq (.w4 64250483924602910 274228449951287690 159951099764874142 4155851249097982) (.w4 245235075637903822 181199827798919918 294361444335818422 125190168556110287))) (.seq (.seq (.w4 136765749729364698 72839404815453041 149393812506088750 92119852384980058) (.w4 151649542128208614 84517034379776422 65516318134963686 170645658521766282)) (.seq (.w4 274228432770893946 130961114193927070 26392374409239806 98453357085131706) (.seq (.w4 204567469104370338 191059521012474030 66219554663630646 111397164507141394) (.w4 98453842678841806 222298683321946786 64250775990375454 47782999420634950)))))) (.seq (.seq (.seq (.seq (.w4 48204065139131722 204563543726431858 49935607067118262 28929823906534013) (.w4 301394191163264810 125188231478053326 65516318168910554 10211836693906766)) (.seq (.w4 23998720373365662 253121902767965578 159955931632700162 72132568129052846) (.w4 73257262260621078 97746006273498162 94085010332650234 86766115461990794))) (.seq (.seq (.w4 78462620829419186 76355295125243222 134201563934426430 159949759917787874) (.w4 181205759038915242 15414024606425262 101545458912661870 158967891598973458)) (.seq (.w4 125188575147263834 47782999435184890 248753822308566346 23435770519946710) (.w4 261144652547032458 294356552237779570 84095547880411503 112804474966181722)))) (.seq (.seq (.seq (.w4 94090980423568478 98025183227740826 65517396249480678 274228449951287690) (.w4 96481791051504542 53657691349258690 85361549531219650 31738672376125426)) (.seq (.w4 100280702692035666 53975448986783206 52573043299255614 48064246954134150) (.w4 275782833051600210 52991772692515486 274652144179676486 48204065139135798))) (.seq (.seq (.w4 96477444556132086 47641098010691414 50321428203904626 294502177456588170) (.w4 271277571378814623 75092158188686470 64815443896639134 130537046332606182)) (.seq (.w4 134196178118188106 47782681607604986 10206386591434058 204563543726429214) (.seq (.w4 49893456155970230 112774329881006530 98452128986894126 159949678338575958) (.w4 181206300274920162 47641098041757414 248761879455663422 102215483412645334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 281836022500499018 222298683403995886 181199827898011366 159954398299757470) (.w4 186548273309324459 129415398635017462 253122727408241410 125471291359173706)) (.seq (.w4 47641098033633454 78462620829419802 76355295125243222 134201563934426430) (.w4 248759040447941346 159951211575576022 221844100844161718 146971894578874930))) (.seq (.seq (.w4 221876037031495686 125188575294986858 47782999458121506 47219757521896778) (.w4 81988050439046458 130823864214947166 294356552237784318 66221499118231730)) (.seq (.w4 130958120657816670 98453842678845062 125188987510134818 64250758854285486) (.w4 248761879456187726 294357338316015062 24004608825398443 129416974791547230)))) (.seq (.seq (.seq (.w4 254812947407771518 181202499319303654 47641098033629946 78462620829419802) (.w4 76355295125243222 134201563934426430 52573043344476898 186130209673516726)) (.seq (.w4 48492497074757806 207520375088810990 208503501679428370 103372709739828554) (.w4 223568984270241794 236932285377874478 110974823233296514 125189829413249226))) (.seq (.seq (.w4 85922987774512618 60307892852819278 76355295125505374 10211836693382462) (.w4 204563543726429214 98451553347767070 98031582949871238 222965246323003110)) (.seq (.w4 26388732209857142 113090558385264546 23717090938788666 109009579469904462) (.seq (.w4 125189829207723142 47641098009512666 159955746880036466 134196186834736298) (.w4 181207438416355146 294499978474882518 147848117287755950 130964833648187074)))))) (.seq (.seq (.seq (.seq (.w4 259594238147104390 52573043404379306 47221522711120610 47641098009511226) (.w4 52609619387424370 222298683244746609 211215619129676830 99158758224235609)) (.seq (.w4 151652613237051106 28927998556833626 113226747598276946 85924332008835810) (.w4 47219757407339854 100422440931886394 52566871430333750 290099777047565342))) (.seq (.seq (.w4 13728362771718102 90145378622708810 81981040857909474 48064246762505566) (.w4 47219757521896786 46938944066618682 73118655014307102 52568516484864238)) (.seq (.w4 97606989768794286 253400409806672882 105453046875229938 238800153844064094) (.seq (.w4 179654790730419113 97746006048971394 47641098034677858 78462620829419802) (.w4 95639492125853014 181200922902992566 134200047835219974 294357084771388198))))) (.seq (.seq (.seq (.w4 238480376445960583 256924537867539638 125189829387689942 47782819069496058) (.w4 48204065159316810 170645667111962806 274228432770893946 46092959998479074)) (.seq (.w4 63967419861763370 52568516484864238 215506722080886998 23019175820991098) (.w4 125610096073971874 47782999458123238 47219757521896778 46942195192759610))) (.seq (.seq (.w4 224548614801658910 13726532990864166 134195637093997694 274228467131681050) (.w4 66223887301451950 80017725602073734 151651496382759302 47784472664541922)) (.seq (.w4 46939017081062730 294357986714518814 215117253106897111 253117075125902138) (.seq (.w4 63970013956606890 224554395965130782 151653038321372294 100417630356047146) (.w4 78467392502564310 190548250 0 0))))))))
def a12 : List (Nat × Nat) := [(1072,2832537684886782617522441444286708438971449421),(965,1000559456960027602617127601710506232666138249809995090005155156308447699814842480),(1576,149916210611234822384582831),(1500,360330304541679633),(1453,3408683184731478322642740130263890661871170694414034600001)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48344794065344181 47641110879208782 181203336722194034 294356569451335410) (.w4 262264638208906935 21893903058540174 113791243813588454 351979196321266)) (.seq (.w4 256319756095652826 200622893915898174 181206300275183078 191755057758635479) (.w4 20900416993038306 13301000507293698 21893902920254470 125471295653741446))) (.seq (.seq (.w4 125611680961860638 108860788904336503 151685357961939798 52574675364289653) (.w4 125611680979424286 200624212564936151 98026686641673710 294358699837165038)) (.seq (.w4 197531187571760247 138104861514730990 269022799396274726 20764631641951778) (.w4 20900416971018210 216665365561934306 36240309165819082 125327525991089310)))) (.seq (.seq (.seq (.w4 97324025587239642 33707562641195910 14850886750504318 125474254970618286) (.w4 190488196944826030 125614451198067310 294356552263078942 53133630104903858)) (.seq (.w4 56373028508993002 216668286058565954 77055731284904058 47219078811813594) (.w4 260442416874325318 50596782848810102 14848266824520258 125188987537787578))) (.seq (.seq (.w4 134197303490055662 100279495667027702 211546544868110 113791789126063398) (.w4 204563449094409714 19352329379356846 16964801094686062 98310931714736130)) (.seq (.w4 33003733574290978 11193722140168426 125193819269169974 163328872541916654) (.seq (.w4 97324029917990574 26532841402336134 190488196962780006 113790887331299950) (.w4 100278499191492082 108692349864056502 159531412787372186 252132659993709086)))))) (.seq (.seq (.seq (.seq (.w4 11192961984170754 54256765018901506 256360466853724806 190488196937483734) (.w4 134619232396842326 100279495727058678 151645311648467726 134197028595633314)) (.seq (.w4 181204144128070686 125614451198070502 57353449366390231 252097841767581338) (.w4 59463038458864054 54959533318670402 181202499393626522 98872198125784818))) (.seq (.seq (.w4 15135337112245942 64107654844713798 200905790670570814 181203345337420514) (.w4 113790294582038258 256397506904526322 222298692007436645 774977648763239)) (.seq (.w4 179229339692895318 23295415357215158 83952972136914038 54258122259368774) (.seq (.w4 11193499818596022 56652557911001926 47219186217191198 99157255219119430) (.w4 181203336722194790 113790371891449586 99574833292580534 50602734699126958))))) (.seq (.seq (.seq (.w4 95496104696679430 204566034692377314 47506595854655662 300828058599623426) (.w4 111254528660801602 125190464904956950 134197303451781850 204565411897609974)) (.seq (.w4 52568490683469298 111254528817795139 95496104641367002 125188987385745474) (.w4 294358699755115550 36240571382924759 113791789374836950 22450701504450034))) (.seq (.seq (.w4 302234480163100682 125611680961334758 181200935773733154 181200240198195211) (.w4 47220453386523855 231725157420308086 95496104692222982 125188987380111370)) (.seq (.w4 113790316056877230 181199827759601334 234120133104476334 125190464947424086) (.seq (.w4 113790294582039582 101792764067911350 22876716153897390 181206300275183078) (.w4 15696453159325358 194432153824330046 190494055266976154 125190623762645614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 216704582985649642 88317663822022957 252139987246582106 47501086388067054) (.w4 74381663170004634 302665187902556406 134197303451781850 294358699722215158)) (.seq (.w4 110973053841084875 134197015611509714 249283203890088602 98028679403341214) (.w4 294355371155459558 108299041562336227 251146389651000258 160232544686637874))) (.seq (.seq (.w4 181203336722187562 204565411928674022 148659202545880562 28781157833185342) (.w4 112663475528598838 143342736261976838 163329950656433638 100279293901999266)) (.seq (.w4 641498556567531 199074244696022302 82128027571525118 302664453487003838) (.seq (.w4 134760240476917222 61997807944274466 21890544350594906 204565411974284586) (.w4 278071075658862066 97603735421389769 47500897510164274 33008741465005054))))) (.seq (.seq (.seq (.w4 125186878518267842 98872198126177770 96479600692367906 61997855190226582) (.w4 30611213348178274 21890492677686206 46517573350263970 242531678509536286)) (.seq (.w4 64818063796668926 190070996762953222 96478428302083454 61997855190226582) (.w4 192181414835063138 113791789148996206 294356281680533174 289005538555764447))) (.seq (.seq (.w4 113791789126065886 240001087916545718 242531674109182570 64818063796668926) (.w4 96478428112946694 294353966654883554 109852702902754031 107595804927791886)) (.seq (.w4 95351097929046310 252131216951148982 292530538395801146 289005134793476866) (.seq (.w4 105343519940873178 102105930427995414 125330553815506654 132789932819813406) (.w4 204568147816680610 143343711109058278 96622085294497966 181200398883688578)))))) (.seq (.seq (.seq (.seq (.w4 190104995844787362 164454218376745389 252554881077812290 190069085609855746) (.w4 134618390583249634 100278477793201894 278029878349334882 181200935764563286)) (.seq (.w4 125330566829247650 289005538555761947 113791789126063386 107564427019622070) (.w4 65936456232146046 106749533319790614 270994258101996466 15692571568707158))) (.seq (.seq (.w4 112663475470926642 125330554012767514 132227854788139182 203439872781913790) (.w4 98027756081319914 97469740040036526 96620510132770134 11191875397944838)) (.seq (.w4 160232544861756334 132227854736100838 134199403639016610 204566313806400226) (.seq (.w4 294357986708889310 97608395470442955 65373652175619226 37085777905131606) (.w4 500275655803902 201891773306964738 28927702286276214 134760253443476970))))) (.seq (.seq (.seq (.w4 113790316084005498 134199403611885042 31742546416831202 181199827731678506) (.w4 202354307081247646 284080069873967541 101549006372407106 134197015581890166)) (.seq (.w4 84515806050850486 249319665929265326 202313526187333214 203439859940268958) (.w4 98027756081319914 212131470491721438 76774840453236038 66225490423514946))) (.seq (.seq (.w4 111255250218846902 105313001025244902 134197015611513774 202313576769233070) (.w4 11195538968745558 278031798161312858 125188987470288534 204565411930510366)) (.seq (.w4 177684404560563698 125186337497356602 190488196962780038 278067622431752814) (.seq (.w4 213574174465000373 44402679763771794 22871102630724498 278029994275184930) (.w4 31739320955244610 212478505976678 4163 0))))))))
def a13 : List (Nat × Nat) := [(1453,113808715292749),(1077,5111662448729521472973949700104199),(1443,23097892319891837057617978493143212064),(422,740491653307014432556344071467605892907038),(1821,296760620914144151357721647693274722721824),(2137,430841218967178292890429677575),(1133,25613113083829001497797455342667428010050397328115727061082144),(1538,4056912771017425650457955508264991),(1331,296760620914144151357721647691074961145887),(1082,36225661774773573082367471648550371359),(1381,50183225114404992295821199339216560135),(448,4868318109301233396305326940569630),(1784,4422077848227980008064415770591248),(1349,24181357456609906912272391),(1723,631411988440751128560608067723),(1608,5111707024546160259562761972457500),(1018,77078319141344287386247245),(1040,3181650831223397978556665305660541035846484727108693614599)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113786927339083045 146478070819524082 173886997497580617 295902018886371138) (.w4 105485773377313790 141939179587963870 125186337529598598 132227854744882930)) (.seq (.w4 18088592101016454 21890492677686206 181200935861161122 61997855254710966) (.w4 143345600865044822 141977924427519670 56651591606803477 49470882910766878))) (.seq (.seq (.w4 10769443757431930 23156541933292194 66221319898860378 134619228076575502) (.w4 190488196956094930 46517573265719918 146439248656667678 294358699755114474)) (.seq (.w4 15695671430586546 11193722146460602 192178008980914998 190488196962782698) (.w4 141974471192150638 23157877438743753 141936864510410910 113790354703192130)))) (.seq (.seq (.seq (.w4 46518114442614454 36248554525791262 181200184261287958 146476374454635682) (.w4 65373128307182661 72833099799530546 99158590949886674 105345268037780998)) (.seq (.w4 205133129250965338 62002287514419858 11194426472470166 151648099267838774) (.w4 125188987473169238 134620937473300654 113789276675313382 294356831436347062))) (.seq (.seq (.w4 111395266306150467 125188987436338102 249289921218940646 302237061319034270) (.w4 98029809148958666 294358699755113958 213576773158871439 70697330083018)) (.seq (.w4 251152604416903982 125195219428510554 98872180937788906 204565411929329342) (.seq (.w4 46518208948407794 74107505974154270 303509422997348762 98031269273077254) (.w4 204564956663975398 303544561103209770 66226220374892221 105069187320056150)))))) (.seq (.seq (.seq (.seq (.w4 97469973064917386 270010744958026946 197111496151338514 125186878518269534) (.w4 134622191629569514 163328735104012022 146441731174894754 96481078081291142)) (.seq (.w4 61997855190226582 303544561124974990 98876956942213329 10767837462858914) (.w4 206224258266759806 65374378059566886 252137126750257970 10775070163147718))) (.seq (.seq (.w4 251147725223824174 303505412402121562 125188987618268822 134760240476916442) (.w4 113790316055563002 146441731174897334 294357986708882310 226940082682896783)) (.seq (.w4 222298683372542302 125614451198070502 111363188205749546 201472640313662382) (.seq (.w4 134197015611507510 46517573350263970 100668638139716638 250026021658893230) (.w4 203442187757882202 125188987618267370 181206300275183082 125614451198070502))))) (.seq (.seq (.seq (.w4 302277923675639786 299000116357568801 111256439889008586 143345601084853078) (.w4 134198725033790178 143380149710818466 21885785432065217 146478070805759274)) (.seq (.w4 105344958617033129 198791820602967778 151645526329070870 125188987473169238) (.w4 132227854744359966 29906731312158190 191755736270046422 132789645065128686))) (.seq (.seq (.w4 294356290343996578 96617830003937495 197108919302949502 113791243671765310) (.w4 204564278025850354 46517835244051710 100669698996638750 42861203166929114)) (.seq (.w4 164454841124331446 132226690774538810 493030291607222 29765989565137746) (.seq (.w4 113790311753651530 197526170890341874 46517706355312362 134196199617664030) (.w4 236272041634109110 23716433681255449 47223537000712918 95497839832013126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95631434955429898 129972971070757434 222298687642208994 125614451198070502) (.w4 46518367862196974 302624752086225950 96623078461998622 11194645611088510)) (.seq (.w4 113791243813585718 204564278025850354 294356552237784318 59464335725339035) (.w4 55104256552536802 95492587295382075 294354348953245334 236235508603983883))) (.seq (.seq (.w4 55100988193049390 302660987471988978 76635619098168806 353173197233866) (.w4 143344136398111566 125611680961859050 203441569231343830 129972962520534758)) (.seq (.w4 302067072057677494 96623078461998630 28927569143859838 98449706468839970) (.w4 151649018370263170 61997855190226582 302656280283778670 283064289904235550)))) (.seq (.seq (.seq (.w4 80438082463140350 102247475438098962 250026163259509582 129977279153249182) (.w4 181206300274920162 204564278025849594 151648739087687370 216527839665037486)) (.seq (.w4 238906123519986710 102108443000373566 492720936914542 98454336516195154) (.w4 125330553845125098 113790311761908766 102777926486398646 25834028842943950))) (.seq (.seq (.w4 184581487422671890 33008625500097226 104363743277551082 11195564575888662) (.w4 108122364745815070 179232457754477078 108724457902770514 25826761528380430)) (.seq (.w4 12882902682241270 30892963179594490 774071218668494 138415467978096766) (.seq (.w4 91129480219396794 47500343403153842 258472092037355814 125328277471699394) (.w4 132227854744882670 245379867667795638 49476122818186994 28927350012577822)))))) (.seq (.seq (.seq (.seq (.w4 204565411815954746 134197015688973810 258430157085675498 245522658119191190) (.w4 30895110874538006 227223859714000926 125186878518269206 134197303451782634)) (.seq (.w4 204565411929198326 30936046123683314 127863918745551429 34416223808984574) (.w4 125471295556617030 97323806561996478 193625129395487370 97746843804828385))) (.seq (.seq (.w4 21752139071163130 132791350054945074 193584417497222306 158120009212272083) (.w4 130536698597285526 294355512889380594 101401813733380495 91133775201897270)) (.seq (.w4 158126262645361030 98026123888757074 134197303451782630 113790303199104758) (.seq (.w4 294361444192030194 204844820998166207 268598924697735494 164457662870782954) (.w4 10773034431482702 132932087638854370 143344965338729634 134197015548988218))))) (.seq (.seq (.seq (.w4 11619774399157951 66506114904425062 198093518955550918 11752385618969558) (.w4 14566332192456714 96620604525707674 130819491953051398 295907482060917426)) (.seq (.w4 50596783056821370 113790371883322082 181202602212789746 100699904344262014) (.w4 134194138008721086 63305668586180586 200202103078722737 100838722060884802))) (.seq (.seq (.w4 100699182667335430 30894964649301694 134620937498988006 113790311762431718) (.w4 294356831436347062 199214393753633647 181203336723243102 153304561712828134)) (.seq (.w4 64813536901927294 65374914908325530 80719201131496774 134618390545369170) (.seq (.w4 125611680930270966 98029869104566250 181199857897899746 294356277393558414) (.w4 104642868913018559 63302516074942890 0 0))))))))
def a14 : List (Nat × Nat) := [(2012,5152271843751692640887897030115356),(2014,42014858267611320094924829),(1040,114857250585411705014689851),(1538,579418507823836877134201307275),(1018,1135020915215310925),(1375,18963878950456781037597),(1908,42014895034982732478668829),(1123,42540468506035838781471090576901898379),(219,65894094904749312285712443),(1455,347124239921134485813244453331355155267601),(449,61674608261139968574159216985074877360513140736782479193908944848615735132027464288829468)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85781455569099517 256495522123024194 83530265643523070 291118700944100098) (.w4 23159556920251810 125192247315203358 134760253443476970 203438983751207674)) (.seq (.w4 30893770718383846 11189513116915990 125614451198071838 38076269323067566) (.w4 126033433780879490 194292863830921054 83530948628382142 252983312693271934))) (.seq (.seq (.w4 54258787926084062 47500360550125126 295902525697231350 296183485440138250) (.w4 125471291320901918 132227854711459574 245378866940546750 134199403612671730)) (.seq (.w4 225954980357540578 181199857734325526 204563449122458786 294356831510136862) (.w4 239051507110224050 54254780749387934 98026686727132702 132225887649336806)))) (.seq (.seq (.seq (.w4 97323806646537378 143343363294167358 83532330568360110 147008069839690774) (.w4 64108664070279602 295902010273105414 77904129245912074 125192247263037470)) (.seq (.w4 143344187884637938 134199403611884238 189926183338576610 113791789116097334) (.w4 294502177424610998 83530501940876991 73122154431488174 191053431943269290))) (.seq (.seq (.w4 49051148724668210 75367542842657406 47500360464926530 252556371363299446) (.w4 198791704538192894 245524586653616898 204846333000614542 125186878518269206)) (.seq (.w4 134620937473297898 132368592195620598 125611680961859246 203438983708348394) (.seq (.w4 30893770718383846 153304561863825078 47501253887201662 83389640034162574) (.w4 74945291802052742 153307207563675894 64813536901927294 65374914908325530)))))) (.seq (.seq (.seq (.seq (.w4 80721846831351110 181202499190982738 143344149229932274 98027756080270006) (.w4 78083104779732706 267757463241826129 10769435164741094 181200222822531690)) (.seq (.w4 209208378002350258 192886463969166130 10768799513773342 125471295653743406) (.w4 132788700130907166 125614451198070466 98028679337544374 295869777697773246))) (.seq (.seq (.w4 95492617135137218 203440413994979322 30893770718383846 143948249330292406) (.w4 100700582826680537 245522288846113538 95631434991731342 203437931541499898)) (.seq (.w4 125330553845121902 204565411930510366 30936046123683314 109004489991851021) (.seq (.w4 127582431042409286 195274311096145406 774492152595410 4292641571274758) (.w4 201188476591472758 132226695094799074 28925610577301174 181203349621774614))))) (.seq (.seq (.seq (.w4 211045147458437243 104785599182343094 125188987340786582 125611680961336350) (.w4 224687402320035963 138837607438549110 125186126985497538 125611681048625974)) (.seq (.w4 179091843739128862 159528977547724082 272538857092351746 283240635672234526) (.w4 15130729639386230 108305191998920650 50596783005835714 134760253353036514))) (.seq (.seq (.w4 125611680961597102 95495915629904694 204562882073790494 256397502468919014) (.w4 214274267260324829 106330404473346846 4295407598247030 204566034692377314)) (.seq (.w4 4336660719800298 284122787603095433 239467862344797318 34275430491952058) (.seq (.w4 774350418674642 138837658968588290 134197019931776598 225954379031318206) (.w4 181203349706312866 242288254731913910 291400175920809818 283236456658312698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125188377661868962 113789276674791598 30896253235173046 4295437763674430) (.w4 262971245312450734 106330348768139542 113791789222272506 30896253211446770)) (.seq (.w4 134199437885773462 295873626137627362 249319705519792578 62003103604213790) (.w4 125188987340789398 30896253308702438 266072048243941550 108300682235151678))) (.seq (.seq (.w4 134200266901752846 226912136584433126 105454490027492638 98026866930162994) (.w4 270049038799146470 185712219152779037 249324494461144158 226947439913797662)) (.seq (.w4 203583848817432214 11188761552427518 181203336722187062 204565411928674022) (.w4 294353399773990386 71567759515615355 50597397230717174 129415839890769434)))) (.seq (.seq (.seq (.w4 245378866938322830 294354662486249190 96619169885495183 125335690735982810) (.w4 113790311724815390 203620944476442098 187676530971448269 203577758570974018)) (.seq (.w4 89301048158396570 303080369726097990 47782333728623094 284227185546691902) (.w4 83527701492335342 133068701863974874 31877369895521114 164459419563526958))) (.seq (.seq (.w4 98872198169561818 245378866933730466 204563839938793202 143342074729793542) (.w4 4296588762745658 90996034484019374 83536373110873210 228490419848942798)) (.seq (.w4 101123946284391326 98873615547042530 4295592281052854 143344952292085478) (.seq (.w4 284228026175299758 136449377075432118 65936962906818202 270711584749984766) (.w4 101824451327107282 102246113898075342 78040614546770734 181202499265436642)))))) (.seq (.seq (.seq (.seq (.w4 143344149229932274 125186938641386310 204566000405514934 78083104680513254) (.w4 47225572976167725 297592539659967426 101825593852108686 133073503687875486)) (.seq (.w4 4295592271742982 125471291333477230 132930653171685550 100138556413643938) (.w4 273348330851340266 21606157507822950 175007683355019154 48908113359471950))) (.seq (.seq (.w4 47500862994060650 163611515760216754 50597358559238570 125189227952147426) (.w4 132931542229913070 134764608580816470 98031630073269894 94369822458842854)) (.seq (.w4 191755736270045410 125611680961859050 7995835478903534 222583392369052557) (.seq (.w4 76635382972352226 294356552237784318 50602198942651243 174869561341575394) (.w4 7995835513245158 104360174135746301 200168887060729574 231164234715431566))))) (.seq (.seq (.seq (.w4 163613538646038710 94505466185325506 138840480771932606 11194696969165446) (.w4 181206300274918198 76635936956813858 130819608115748226 4578063714163966)) (.seq (.w4 98451725025345550 113790311753646958 4618135784724150 46795466298298197) (.w4 268457774823834182 31877369697738142 127581529197316910 173607876032007734))) (.seq (.seq (.w4 22872962362972150 125470441116598650 143345188578597038 33848012368708370) (.w4 30469861677662218 164453299211403266 14711102920919778 101125389478727350)) (.seq (.w4 493738886894622 30894883202204498 204565411929198058 125186135603482098) (.seq (.w4 40040818526821831 207242782774987334 96623078398429822 142081832565804590) (.w4 4039 0 0 0))))))))
def a15 : List (Nat × Nat) := [(2071,347130055861644850586960122343791499804811),(1902,21103766303144790089749756340716257287),(2018,596757829139713514034483814446),(1890,42041257444551330210735286944094601244),(1612,4685909887871713796103),(1663,347130055638496247126700144820557548970014),(2019,76473450479734596396744891),(1331,626470505702746973929901351087),(219,981898527884714061),(1242,4442360263575173024328107356831772),(1162,344406301565089253555564806499564370903068),(32,932324294213083153),(1905,62568331280566388538171422),(1009,217903272646414594539512395523250658193848162319031584397059264796235809844508384358530650630183832892174048218960035589198992400951409689578902950688964612)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 23862376622002117 102246758110266654 88180594460265262 293511130841942022) (.w4 101125389478731206 94370015919672806 143344187882933934 197533034289892950)) (.seq (.w4 29625247768707074 493738729603490 125329737888629586 50598960428027582) (.w4 4576959969429022 294358699658907366 96477569310032687 46938053939667118))) (.seq (.seq (.w4 102211506251170098 29628348957007626 125611680926076390 129164774229480002) (.w4 98026733756686553 268219451482246630 74100471693772441 95494326576160998)) (.seq (.w4 55099600774700486 125191014608472306 204564956707752666 130683221262667754) (.w4 134196186620304638 279404118774579330 188097102832928774 282955329624803718)))) (.seq (.seq (.seq (.w4 101826521398315570 134759231202204498 130680786182803434 37931744799690374) (.w4 125332585301213198 10207301270048446 204566958226606938 222300392656407278)) (.seq (.w4 294356552150748646 100699341762764651 85537304057548262 101549689447975757) (.w4 203437931430352098 10211098010394474 30894883027882562 125188987470285598))) (.seq (.seq (.w4 113790354755360942 143385299303077558 259175912468976573 66782306977259950) (.w4 46796634470026370 125194197382269734 50035069895772890 97326216066172282)) (.seq (.w4 181200179839961754 259212256671631606 268882109224782865 83956588492817762) (.seq (.w4 98872180883130526 185990815371731118 181202499203567946 186028758235678494) (.w4 96623726958674649 181202499228995046 99435894209093810 96339339855465174)))))) (.seq (.seq (.seq (.seq (.w4 254524690440197286 48907864273783262 35819140381869390 252139038201676370) (.w4 199074493778427906 126034288639280042 30611432493354506 212379697349362)) (.seq (.w4 46519553318788534 100277923858287638 134618390583381478 113789276675313382) (.w4 143342637322538482 31879955338434230 294357986685813042 46092947028483271))) (.seq (.seq (.w4 218041860781706726 109002222215169042 125190301846932502 125611680926075642) (.w4 268568968448377138 259171342637663530 134198725033793590 218112297091143350)) (.seq (.w4 85784170179922861 14849254668438418 138985964273993342 303366972674743522) (.w4 14426402219952466 22869848398043554 46514407946262786 125471291340295062)))) (.seq (.seq (.seq (.w4 134197303451781850 125611680961990390 143342637322537606 294354920149554870) (.w4 62843422627895715 56366985484636662 49194656393659966 47781994405496394)) (.seq (.w4 256501779890636094 295768754815835134 80719995519698438 134760240476916450) (.w4 49330016617695994 294359112137510890 213570339053672867 43137395524703374))) (.seq (.seq (.w4 32159450275972350 214844883452755970 21890492698789014 105345194850452358) (.w4 181203345337552358 113790316055563002 250830744888610290 125189434118833042)) (.seq (.w4 141094862053641710 26529469813399955 225250356657196014 125186694105863462) (.seq (.w4 270677943382250526 28786621050852786 108863773796142050 130957188758704286) (.w4 134060126413328002 226241257102318262 75366653809722742 52989423210923738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 300405618489886030 260442416874331146 58055869931921526 98030706664735982) (.w4 97746014742842854 134760240476918814 113790316055563002 49330016617696754)) (.seq (.w4 294359112137510890 20766989461657655 85780016715603418 252132526840283138) (.w4 99149966459473986 97324085754271374 83954286300431090 215821391610448850))) (.seq (.seq (.w4 132226699480206114 190488196944828674 46517573350263970 125191525761876590) (.w4 83254630702747366 47500343365671934 52004084888836766 105764740131786806)) (.seq (.w4 100278022602162598 134760253443476974 49330016617696942 46519553139868058) (.w4 106470278677463662 204565411904952578 125190091312139762 51545624001581034)))) (.seq (.seq (.seq (.w4 99433958490579362 32165854319936454 77617242471080226 106468350216832874) (.w4 21890492887269382 106752617098052906 222298691937179702 134760240476918814)) (.seq (.w4 94790531771600578 204566313794602382 293652159459467438 16999581605890930) (.w4 109708031260560237 181202499228861154 103518248904331415 149393275557317678))) (.seq (.seq (.w4 170371115668151066 39196625513677282 211305973220334 125188987357697318) (.w4 113790354711972570 100279834994349750 294355392674070834 9078244464297087)) (.seq (.w4 244109180112538674 274790145848320282 293657447472103990 111256147893490410) (.seq (.w4 134619228076573822 132368592199814886 204565411929329342 31879955381292530) (.w4 40506195367100722 40463456022105225 177827067384892998 52989423226653062)))))) (.seq (.seq (.seq (.seq (.w4 252139038010705214 300827955557369470 66782306977258142 134620937498856206) (.w4 125611680963694310 143342637322537606 294354920152307382 174167085187105919)) (.seq (.w4 145637099274050026 96623095444865753 135463266448773162 274798061587210394) (.w4 64108479349721978 52004119076211122 47218885533828462 252555168811255110))) (.seq (.seq (.w4 54966766236408954 110974535430637634 134759128071610726 49330016617695994) (.w4 134619503091716074 10768881116318434 26529216474055806 204565411982934022)) (.seq (.w4 294357986686471666 154887131434353779 36381106995793806 35396627262407474) (.seq (.w4 211915862377406 97746006057096486 125614451198070466 189187591882342706) (.w4 140142414272465358 25684795673740021 176277056477798694 139964031380948918))))) (.seq (.seq (.seq (.w4 145594956950735858 49189940698746634 47218885544315210 86346724984822794) (.w4 274798061564660874 87330392603298690 52004119076210986 57351976105477486)) (.seq (.w4 54966766236403290 15278274619181122 40043253662024498 98872198091836902) (.w4 125611680961466914 204566313794602382 98027768900688702 40467557682579702))) (.seq (.seq (.w4 112626398322432054 40463249864066346 218076833626656230 22306898524144767) (.w4 244118135098900666 170370935445064622 52989423234782142 46515189548385598)) (.seq (.w4 287599980233825402 51583315384796698 239755492155400534 99573811045665106) (.seq (.w4 134620937498856162 94790531771600614 204566313794602382 40464491159296054) (.w4 63123968724934830 42546112589139430 33426482799772774 201641647366279990))))))))
def a16 : List (Nat × Nat) := [(1986,77078356138428972211101835),(210,34155733477829875459145757),(1905,344404639441746167932427703172029237919760),(1018,113809117945933),(1321,735051788099452022967216713382921608208444),(32,3836163768811216293547081785693957557009629216),(1002,9372081006510370201677),(2148,42208100627662868908835401758310522887),(1549,623987673894736382021578743838),(120,46528010385285997538909666151053393927),(1061,435602639783598190713560412051013007540256),(995,46773739431744408501003668240621367079168728588416),(287,347129889363302310949106524100418368421917),(596,347129889829824976488150915594328933261342),(1910,4868318109300569191902240728924188),(1432,7938275895679917112093167279345854950265185518244551379053504116138428326833182744639)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 297027403360704097 154881612409804366 247774187490186246 125188987366343690) (.w4 98874869587316202 113790316055562874 181199982288244210 226379644348244146)) (.seq (.w4 143342658875756006 46943512815310518 40464590100569018 143344024740893726) (.w4 244075225150462006 140107466284010010 181484029941582818 26529757645177570))) (.seq (.seq (.w4 190488196946657974 95772545968835270 57353711272271490 91130390825210602) (.w4 287598507054925414 108301695663277594 100277923654601750 181202499228863202)) (.seq (.w4 113789276674789106 49330016617696754 294359112137510890 5001572132036786) (.w4 171916152849760806 47500394869494614 222298683334402030 125611680961990374)))) (.seq (.seq (.seq (.w4 10772660640089486 143343500626564126 174066071673176250 283515672479472581) (.w4 190488197093464026 132930610222006910 174060922172279970 19354778573016113)) (.seq (.w4 181203336722186778 150522095171641518 244109966064550518 174164598357429122) (.w4 26389771616191806 303781870806703226 23861560601812974 77622035660475482))) (.seq (.seq (.w4 98871068540995434 204566313794602382 181199844947464106 25654719327707314) (.w4 36381648053933082 97746006062989746 22447957987363578 43143673580196894)) (.seq (.w4 112807653448417282 33707708680442906 190488196956095334 132791350150234750) (.seq (.w4 176734934366490306 112663815011243877 125330553915904926 204565411974289582) (.w4 174061184106171890 108021268832783209 254244310949106518 71708462690011862)))))) (.seq (.seq (.seq (.seq (.w4 98165276566427862 48907864209163598 218813731902818 99157194884449606) (.w4 283517347744388390 109008256495714942 31877369839553558 222298687642208922)) (.seq (.w4 98872198126179358 125611680961990334 143342637322537606 294356552277890742) (.w4 36240763480809650 293656446798599646 228349497716317118 174164216004937078))) (.seq (.seq (.w4 52003942953324690 2603838981997934 71818534525962 104785616615973306) (.w4 66782307148565398 181202499228863202 94367503282278130 49330016617696962)) (.seq (.w4 31740399006846954 249742498018694494 113792914424795986 294356285975500470) (.w4 249319644268437682 211546740296710 268879849857553726 249747316737769546)))) (.seq (.seq (.seq (.w4 125188987374474066 132788700163806238 94790531771600578 218078981075043726) (.w4 256460124306612398 77619750850988570 181062028192057194 30611432394916910)) (.seq (.w4 22453442631107314 98871068513337650 94790531771600578 204566313794602382) (.w4 106750804502845494 181203336755872894 249319635838148782 50036272478227170))) (.seq (.seq (.w4 2647811021279210 214843410278843593 46513819520409466 40465285733878722) (.w4 134198725033793590 204565411929329342 253406335916019186 76493215146510870)) (.seq (.w4 86344577505232190 177402883382249550 215826936328553170 125467911119766618) (.seq (.w4 98872198126180526 132789864098107058 100279293817458370 181200944438905638) (.w4 100140965983227366 215860218107596778 34557098570095917 268746431160582150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 113790311753646730 143344024667362998 294498724174168370 48486188818012151) (.w4 108159897329146574 154178431990172642 126734729049739658 21181402416485510)) (.seq (.w4 34692858179289106 125470462497985778 132788700130908334 49332323032829634) (.w4 46936615968639694 125189309486142494 156676630882230450 181200948639105670))) (.seq (.seq (.w4 33707562641195826 91693108868973191 288163145154628626 47219186153491458) (.w4 99157255219119430 33006821526536770 33707708680441838 134615607352558438)) (.seq (.w4 125611680930270966 100276124055307662 10768520252687154 304351405001868598) (.w4 143345227234481846 181203336722192438 70018723733471419 174588172267620378)))) (.seq (.seq (.seq (.w4 125193364004215054 95490654372954930 294357986675590026 19641673666824843) (.w4 125194824221264898 19672159417731802 138134225087960201 13019156255937662)) (.seq (.w4 26957527590043666 107031334506398458 134197024226872806 204565411928936994) (.w4 21744914894491122 10768520252687154 19677051385480502 68047174829542025))) (.seq (.seq (.w4 47500343329883750 198091040899406970 211383269000150 46938054760005818) (.w4 125195283959843854 113790298904137462 143342637322538482 134619503091717814)) (.seq (.w4 10773073004268258 6588460673466986 304633193491536905 46094969914853702) (.seq (.w4 98031862129691430 134760240476917222 97324347710183094 294357986685813042) (.w4 209208378003267762 192888899141305138 6552494550097954 125471295653740850)))))) (.seq (.seq (.seq (.seq (.w4 98872180989692634 113790316055562874 143344024667362998 26395624540575798) (.w4 187537275328200706 174734046526245954 57633730438302386 260295425845954018)) (.seq (.w4 58055869700709578 105068435717693726 134618390673690086 50036010474606270) (.w4 100140965983225210 80715941150002918 259352989759636106 251569701456384081))) (.seq (.seq (.w4 134197024385997946 125611680961990390 294358699763631482 234405654040912050) (.w4 102530440735295326 95772198071239202 72977045628586906 96342754412005406)) (.seq (.w4 34691801630572942 15278772961878018 125188987578286898 132508380533295834) (.seq (.w4 49330016646401186 6550948450865130 259352989759636106 47219186360059485) (.w4 298294878293656902 105063969124714526 125189060394943794 50035194450220062))))) (.seq (.seq (.seq (.w4 100140965983225210 80715941150002918 206113368528494766 53413173348604602) (.w4 243830999432627690 57495251922913978 56654456350252738 52989423236225318)) (.seq (.w4 54255751588283710 258888841342944882 46803128452582414 222298683514095862) (.w4 50036289710263002 245382053815977338 100137714534911718 294502177313724470))) (.seq (.seq (.w4 228355252935886131 52005119895474974 47500343310615442 105490442195116322) (.w4 77619274140557778 134620937498855274 132368592233238246 49330016646401186)) (.seq (.w4 294355427055570922 45253890743246739 218924780261673658 295908396934694206) (.seq (.w4 58055869686424002 105066421587871774 125330553845124230 132226965768179182) (.w4 125611680961990334 203916686 0 0))))))))
def a17 : List (Nat × Nat) := [(1760,23021327066603810848352493966742155766701846921232),(1774,623987673894511202040210210844),(1734,10953125168204892684781602875056153),(1286,33618552271921238550038359122422776676487350575133),(18,539804425939384762555787624476),(1549,76170370348478562258493470),(1533,42374274327833687725228285816998322205),(161,157164525950953950082949149),(46,4422077853366467954597616767189021),(1849,5172640912485149328339649358995533),(332,5172554253356635732026788044824606),(2020,23204159864964125323833210301556004773927867105308),(1555,7013026995393783420752621100057935896301864573964933311316156445314375708)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204566313794607181 218961330601656970 304072373850145165 354075006927262) (.w4 198096774478236598 98024538974527450 132226965768179174 50036010474606262)) (.seq (.w4 22872897917489130 218883360944493598 6545721327296402 292391298857015350) (.w4 46094746619414130 181203336673042322 143342637322538726 46795414797227702))) (.seq (.seq (.w4 297735436246425774 108016406740665274 66365166965030914 226236391052217018) (.w4 47220740963244982 256495028187767130 258473320208467558 58055869700710850)) (.seq (.w4 104357554378704926 46796595811655714 125330553845121210 134197303451781850) (.w4 125611680961859318 143342637322537606 294502177510725302 352288263012539)))) (.seq (.seq (.seq (.w4 198095958434450098 15273193882060830 98032948605425682 204565411928936110) (.w4 218075794209312242 181199716191112130 216850268224163558 95775114537012069)) (.seq (.w4 174164216105603362 47500394869492102 66782306976865466 250864768482479058) (.w4 268598477926239118 106897417685768154 125186195706681362 134198725124230638))) (.seq (.seq (.w4 125611680930270966 143342637322537606 6588460707813046 99151748913634313) (.w4 125189382753951998 113790371891449586 111083680248696306 91691257596805674)) (.seq (.w4 288303719228049434 83389532664172942 97746006127479554 298478011478643742) (.seq (.w4 110127675464420209 200911562889429722 134196178118446566 143344965338729634) (.w4 15270895851080482 30301401495704606 25687591677526570 34129779401491370)))))) (.seq (.seq (.seq (.seq (.w4 38211385582747662 72975722987983878 97746010447743698 113790311729008358) (.w4 28782248857245366 250908740458316210 225675360829381881 110135878679593442)) (.seq (.w4 639222136636054 125187140536434690 163328872576388590 304348651932683954) (.w4 143345227234481846 181199982288243426 130820999661133823 297174862647599102))) (.seq (.seq (.w4 79871262750089174 47500343325951590 298441538730269706 95491358669217290) (.w4 132929575091637742 134622896004336802 216806566842139958 143345227234484682)) (.seq (.w4 204568594382392034 180361221393847326 258466147832105686 104781291370120710) (.w4 47782136152531198 256501779890636094 125330554031774718 132789932819811822)))) (.seq (.seq (.seq (.w4 49330016646401186 28782248815430434 100144011033510322 6547284786745062) (.w4 79874054602561590 104752984534491314 288204174771030046 200902766809650181)) (.seq (.w4 57353466500812962 297170404315961642 47218885538285558 252139038201677126) (.w4 298436767051096290 125192612303407326 134620937589296622 125611680961859318))) (.seq (.seq (.w4 100275660215092622 134196251206558154 80715941219602410 252524856226554034) (.w4 297175910480284086 216809405916841990 134760240476917222 6550948393850550)) (.seq (.w4 301220027197492002 66359205425776546 106189662727636922 129272045489686502) (.seq (.w4 136870186007072354 34129234151279574 356329899627898 187253416542666770) (.w4 54115447692658462 47781521941005362 252558926898464062 260294957758094458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46936830701543650 62278544144793674 216809345757809618 125471291333485002) (.w4 134760240476918814 49332323032828666 218075794266329066 216850272676675770)) (.seq (.w4 177827260622769237 47500343306029446 214843470647197698 111403018591732390) (.w4 125188970224224282 134760240476918814 66786181005510030 294355006091757726))) (.seq (.seq (.w4 111113168541098211 125189395454689762 90988741609097978 62285012342742138) (.w4 174170010070879318 47500394869492102 77619274166901946 134760240442836842)) (.seq (.w4 49330016646401186 294361444304752618 151786848006611171 83389648588184718) (.w4 134197303404595334 88075466329754398 103372361672360673 174164465278192682)))) (.seq (.seq (.seq (.w4 181202499228862230 230005556714741934 223145882883658878 249883544643111610) (.w4 47218885544314230 52005188688223242 26389208958305646 72277477036197190)) (.seq (.w4 110972237765215978 125188987612630150 134760240476917226 50035069887777954) (.w4 10772660727645562 303048313171022878 284221907035556378 46094927008040966))) (.seq (.seq (.w4 125188987498990374 95493403188597790 194577709260316846 46938969788059110) (.w4 174558920245318686 58481732940399222 146861319401047926 205409342836117026)) (.seq (.w4 29490407251444682 38210230236151826 136028286530946094 71710236643105774) (.seq (.w4 47218885544314230 47506730133030502 72270377723038150 270577070678935274) (.w4 174164074238116274 125188987366474034 134197303451782638 125611680961990390)))))) (.seq (.seq (.seq (.seq (.w4 204566313794602382 294359073298389046 52004075141308594 296189940630357318) (.w4 266494639798028446 46098083704013866 125191311182471026 134760240520304814)) (.seq (.w4 143342637322537606 216806300730463926 66787863675248814 32167472411680942) (.w4 19360499410338042 108016699035156622 107038228050807658 36105103807552274))) (.seq (.seq (.w4 259734348353831954 104360981551186226 147005394208627694 47218885544314230) (.w4 47506730133030342 54966766050417834 289433716567246854 125188987498990618)) (.seq (.w4 97748969680473578 134760240476918814 132789859767880442 50036010474606274) (.seq (.w4 218078981075043706 294361444316151994 234682538767717207 106469947975081870) (.w4 2606557679919526 174165886786145246 98030315697412114 134198725008231910))))) (.seq (.seq (.seq (.w4 49330016617695994 218116905693286378 189262512142879249 294357991051298569) (.w4 189225554024702130 64108165858658858 290983233336576118 80715236867774766)) (.seq (.w4 97745245905689230 49330016621499422 66082493575531190 65344301656641514) (.w4 99155219400559102 126740935299893974 211370388292338 267618147525001430))) (.seq (.seq (.w4 10767081680997522 181203341042451338 113789139236359922 96479922780048882) (.w4 134197501042034402 294361444192553742 255793307970470795 214132052263666)) (.seq (.w4 21890492699058258 292805317431462838 181203336723630238 125614451198070518) (.seq (.w4 143343148466899590 218075708387692458 31921208682942182 267651339102522501) (.w4 185464652942873765 99158582302280849 21752108858021014 8271))))))))
def a18 : List (Nat × Nat) := [(2047,9334953325131188355100),(789,345768094916485291639700814151535154167815),(625,5132031527436431785868801931837579),(1845,5132046387553381270156112469041292),(1549,8043712756924252004382),(1344,5709684989226612390605486805278948767441600638),(1288,73780835261366307368679153543167574156),(1611,5172638436605070748574652641845325),(226,5111763973113251337296686711529502),(1901,2832521344518605004582108490246472174516912135),(1317,2810220604971443571324208497344730779796217916),(2067,2119556333578590376701401140055112329314708901503518030394744893759671418920792800168554604347399)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125188910037409869 113789139202937886 96477053741895154 143343148567561954) (.w4 294356552277887694 47781878516719695 295768007484182282 134760240476915314)) (.seq (.w4 218074754884240782 185388229557948394 105061203101813506 31885921011436466) (.w4 134198725033793838 66082493575529850 294355426998556726 212729710988788619))) (.seq (.seq (.w4 304486997089913138 50036272433137982 204563831347414394 143343500643075926) (.w4 97603425010294958 47501825106057430 77619252651039846 134760253405203214)) (.seq (.w4 61997807867202182 84517236243109558 149223750227140786 185421656029462606) (.w4 36386458365396186 106468788438761630 125611680961858170 204563831303506566)))) (.seq (.seq (.seq (.w4 97324347824998230 106750052828251014 181203336755872650 255761019594809522) (.w4 291120719583054498 77623551778035870 16396727172270862 46514407946256390)) (.seq (.w4 125188965891640282 113790371891450910 96478441045038774 294356831522457430) (.w4 76779439236948146 49331069019167022 143343148466902710 303789171344384174))) (.seq (.seq (.w4 98873615431044582 96481791048485510 77620820210681686 167240592573009898) (.w4 218784407982513166 87333038463323222 52004497033333150 47500343370647166)) (.seq (.w4 252139038231698534 134758513853014458 50036010474605306 98027769004230010) (.seq (.w4 66082493575531190 134200116618006506 283519068967641262 84379264755764130) (.w4 134197015612557446 66079195173422458 185393598267068394 259452955052278398)))))) (.seq (.seq (.seq (.seq (.w4 58061135569295866 134760240520302054 66082493575529850 294353429838764086) (.w4 93804325746284847 204141167865696014 223704228519283150 84518103996500030)) (.seq (.w4 181202499228863266 50035069862874854 204563831347414394 171814271967364950) (.w4 193867331262421517 283518696329256058 16396727154707422 10767103083872262))) (.seq (.seq (.w4 31737723113245338 31883962551700430 134198725008231910 113790316055563002) (.w4 49330016617696754 143347787003270838 90003617771528366 83389639933106062)) (.seq (.w4 294354473605073030 293657786833869103 110694855792595042 22732972163141918) (.w4 268040106451600178 125186324477320630 132791350240677358 66079195071188674)))) (.seq (.seq (.seq (.w4 147528286117232838 104219239108255950 33429815699512750 192881709217813302) (.w4 6969724849423646 30751525638050950 33848519160694018 633320845279834)) (.seq (.w4 34411370346512394 197534361395725282 99152105393034750 181203345337552358) (.w4 132788700130905830 50036010474606274 66078142805771642 218073711227897458))) (.seq (.seq (.w4 294355427055570922 144331058532425906 99574141763651926 96478441053556454) (.w4 294354473442021706 60589226111832071 255795811980743786 134760240477966110)) (.seq (.w4 61997807866545550 223248997632378710 51727703550267146 64815444061521594) (.seq (.w4 144333417638468874 65374519776576886 47218885533042350 252139038201677126) (.w4 94789578308390642 61997807866545550 136207691849074518 46091856028180689))))))) (.seq (.seq (.seq (.seq (.seq (.w4 304629693109308498 99152105540092866 98025432524721950 98872180989693414) (.w4 218074754884240762 58098381272453098 65373257115700169 47218876894878462)) (.seq (.w4 275500108150934414 296043984852027422 50035202986281282 66078142805771642) (.w4 204571227290405218 134196186725026590 232824025923390950 60590725042997922))) (.seq (.seq (.w4 233416365245925026 64108479364404534 47219014389663554 296049001428223302) (.w4 125611680963694322 96477053700213382 218075317395982050 204571227290404150)) (.seq (.w4 98024633583078174 181203336755873394 248586624619323566 125195030454803174) (.w4 96481791048486630 31881415739770710 288556071312098930 95773984732289542)))) (.seq (.seq (.seq (.w4 137714860119231434 30052116219108782 208643710917608702 28780818516344850) (.w4 288724024689492882 198094043117853042 96477053741894370 23154334271604566)) (.seq (.w4 125471295716791326 132930378224570046 291159662076169378 93385038037322225) (.w4 129408122846120726 28787376964830226 155729280244849686 64108664121919966))) (.seq (.seq (.w4 47500343325952622 99157255219125258 97745155654230098 125611680961990390) (.w4 134622895933293966 66082493575531234 31880097115215926 181208550943820766)) (.seq (.w4 125190091197451002 156573304703525038 274653905164371638 129269537194843150) (.seq (.w4 194571559839012150 135745441660342874 169098040125754086 144333456212168714) (.w4 86626589197403934 47218885540644674 252139038201677126 242288668000977202)))))) (.seq (.seq (.seq (.seq (.w4 291118739578093642 58063248509835914 61996880137358110 125471291445283510) (.w4 98872198169561818 94790531771600578 204566313794602382 98027768900688702)) (.seq (.w4 223392234791837870 99434198935609498 217237614082985090 108863662188338242) (.w4 75367706058361310 47500343325954114 98727543537206474 95357343033531402))) (.seq (.seq (.w4 99157229439221762 245524586661353018 97320675600048150 97748969680342502) (.w4 132367720354352882 125611680961859246 95637366205908346 294357986868658466)) (.seq (.w4 104364456250874695 125188987541725542 50036010474606310 218080329751793642) (.seq (.w4 249316977253785774 234684471489661594 97745177179788222 125611680930270950) (.w4 143342637322537606 218073049680778934 298825582929974302 31737723144575074))))) (.seq (.seq (.seq (.w4 43140749717474386 208502591411912886 125330553775921178 132789864098107110) (.w4 143342658867760290 248759040447944374 52010329569171510 99157255024478598)) (.seq (.w4 234649288091176694 108300811011950750 125188987480512954 98872180946307802) (.w4 143342637322537606 181199827731682998 56648795623725982 174447142859769150))) (.seq (.seq (.w4 294502177401019206 66787448076013859 245664877422643898 204565411930508774) (.w4 218073049725210098 246474024695567390 243273568442975238 125611681045220838)) (.seq (.w4 246541201099915554 43142678285061045 208503694952570806 300829836764452890) (.seq (.w4 125188987549581986 132508380615347690 50036010474606270 141094861856116714) (.w4 204569436419464094 202608358 0 0))))))))
def a19 : List (Nat × Nat) := [(588,631422266487127334779783749709),(1611,77078355985275247725256843),(1025,90398456841030756556262282040255299724),(967,5132029051556353215101655063863435),(1549,981898524730433566),(1239,539804425459625306400408313914),(1745,77078319141344289399513165),(1751,628949709662932584450268553247),(1545,5111707024545680783805341074055199)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 217553955751925813 250027615096081301 108863752321701214 98031157734479910) (.w4 222298691937308134 125611680963171358 218078981075043726 73120007040770222)) (.seq (.w4 234260754696872110 47218267062081802 215059870452374 292530538397113466) (.w4 289011925102299906 125330553775264994 132789855510007538 143342637392923810))) (.seq (.seq (.w4 218073049680778934 208546756523398174 109564729558237921 26392872627673298) (.w4 298859335789778122 96616738918957058 72271382716422170 99150284477499114)) (.seq (.w4 248758834381130834 98026721087133478 132226965652180454 49330016646401186) (.w4 218073049782226922 294500691342201886 95357535188656302 105485773513230366)))) (.seq (.seq (.seq (.w4 243270489115138882 222298687642206862 132789932819418866 143342637392923810) (.w4 218073049680778934 294358820118008862 63403696705280771 62278544140737546)) (.seq (.w4 111397164539513602 125192969000657254 134760240476919982 143342637392923810) (.w4 245662815704127158 218080162289227558 220014852898758834 109009304599731618))) (.seq (.seq (.w4 208510013081065822 181206300274924358 125614451198070502 232431313395882038) (.w4 191059028252755990 18089236228017074 214016113050950 292528979137600510)) (.seq (.w4 289011925153417986 125330553775264994 132367720354352882 125611680961859246) (.seq (.w4 10206386381981070 61997807989364790 143348628816860854 77623885857530030) (.w4 256501659631291474 125188910232308482 113789276674788058 49330016617696754)))))) (.seq (.seq (.seq (.seq (.w4 181199827731682998 143348628816857782 292567037045840798 298895061546372177) (.w4 109287218833725265 103093188882666810 64815444031249138 85781455675786890)) (.seq (.w4 47500343379035970 255798079758605210 46522860336777522 263397801084132282) (.w4 134622191629306210 113790303172497126 10204973338398194 61997807989364790))) (.seq (.seq (.w4 143348628816860854 112773951924019374 234682757644491534 220046089086895422) (.w4 98871068540996250 50035069887777954 181199827731678586 141093706729195350)) (.seq (.w4 204569977585343390 141133499575504614 201332585649212341 125188987429132946) (.seq (.w4 10206360683220130 141098452529124382 218080776467454878 143342658979563350) (.w4 239368266369406646 191058749067823189 65374863514601266 252139038010705214))))) (.seq (.seq (.seq (.w4 298858425275325074 263397732323889066 134197303374056162 50035069862874870) (.w4 218073049680774522 204563831347418142 294356831548147542 223284159400287551)) (.seq (.w4 47782106066786570 129552807342310718 251292895288302602 23019399290096386) (.w4 134197303374056938 132788700130905846 50035069887777954 10206386526553466))) (.seq (.seq (.w4 245659302580131894 289048599879159786 98032948778705197 66082493564391142) (.w4 263393265459731270 294359112216157086 112804092867813499 47500343415872014)) (.seq (.w4 220046089082838138 134618390583249562 113789276675313382 49330016617696754) (.seq (.w4 62000393400421022 143348628816860854 218081558153600318 203831995948015738) (.w4 258748241093526854 248762438025945390 61996880352976918 134197015723318086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49330016617697014 218116905693286378 112663393895128321 138983773913156282) (.w4 125189318070567290 132508380533298206 37929202069341582 43562721587298318)) (.seq (.w4 125332585301082122 197528898270990014 139019697061038830 138980161745524917) (.w4 125190464904955422 76635936879609230 197529160249318654 191755736270046422))) (.seq (.seq (.w4 132789645134727918 294356290343996578 85641538432175983 219095453750859858) (.w4 110973191105878197 202840683136355282 28786346182770994 54678715672331575)) (.seq (.w4 180358276261415942 181203336722187574 134201658513360270 29906731343222254) (.w4 125333388523935050 125614451198070462 97467948823453870 31737723144570050)))) (.seq (.seq (.seq (.w4 108582410490814390 100282390586918198 132508380577074662 277325559547364750) (.w4 197529160249318654 43559165326983586 98451725025214474 113790311753652278)) (.seq (.w4 294356698292360886 99433975589804343 181201197980522678 49330016652824238) (.w4 134196186834733186 191755740565143970 132789645134727918 66783771673431202))) (.seq (.seq (.w4 261323314561353886 55106700513712309 76633067842112998 98030315934521014) (.w4 294356831381556966 106328862805103431 204566034692379462 222546452580863978)) (.seq (.w4 180358323506054686 197530594793687578 191755740565144630 113790311753648878) (.seq (.w4 112768690588945906 125191500093915814 29906731343221790 23894241066685770) (.w4 108582298745118901 90989734738988054 113790079920182086 143342637322538482)))))) (.seq (.seq (.seq (.seq (.w4 134196186834733186 204568594467984878 106298919357976430 66083043325183518) (.w4 125190237383755490 76635936879609230 98030315934521014 112629417684438758)) (.seq (.w4 146445716991581026 222298683405835102 76635936880265978 197529160249318654) (.w4 191755736270046422 132789645134727918 95634956786273442 98908799841534242))) (.seq (.seq (.w4 219061300143268285 76635936880266726 250024243405855998 218075742726721390) (.w4 303960807896978462 96619599589349085 36246695973685970 62278028887786794)) (.seq (.w4 303926048622972034 10211098007247774 181206300274921326 76635936879609230) (.seq (.w4 134196186834738890 352657657763310 218075742714790734 204565411929198058) (.w4 106855847767248370 113790079986113794 282814987363618290 143347786969454262))))) (.seq (.seq (.seq (.w4 263503737378769634 23154501793810942 105908286688921842 181202499228867842) (.w4 125611680926076658 99574743027878534 218073646782685030 294356552237780970)) (.seq (.w4 174874500556299523 282819956546674470 125188987429521258 125611680926076646) (.w4 76635936879610502 294353365471270966 294354688390634755 106474496370974463))) (.seq (.seq (.w4 197530594793690118 191755740565144630 113790311753648878 279160781876565686) (.w4 265790716192686926 134201658471157494 29630233325574198 98449693678963726)) (.seq (.w4 130819608115748226 134196186794630398 215859183172518734 66081587307290493) (.seq (.w4 100282046875371234 204566313794604518 134199850456910574 112772500224941314) (.w4 181203336908313606 297906991157150774 0 0))))))))
def a20 : List (Nat × Nat) := [(1602,124528694463686342048120972),(1549,119860659757133),(1556,631422266265770909496708833422),(1233,72845418367507590174687262),(211,138552357429325),(1856,8892262941982351384606),(1983,631425893596708651633733132445),(1533,9408771776046218829854),(2116,461465097401932240769760465816873251233799)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132789645209048393 258889356706619667 80572918633142786 125189227956472846) (.w4 50036285415295706 493425184018410 132789645110215506 215830028781814606)) (.seq (.w4 218075742720171266 134197028595633314 29633407131164846 297871738126668650) (.w4 94368581436905462 49331382446001314 218075742720167914 300517696965383862))) (.seq (.seq (.w4 304768480677529990 61997094957554874 66788569168677814 49330016654921190) (.w4 98031630022676458 493030217289446 29770031267382098 95355388791561154)) (.seq (.w4 218075742557640250 261279458605862378 125614451198071838 66083042463293614) (.w4 222620505176082146 217237403834715049 95358279304811050 250020850465576506)))) (.seq (.seq (.seq (.w4 125193969587912994 143342658919536814 277331332033874050 98031630073138934) (.w4 29906731343220454 125333388523935050 125614451198070462 55383445689434958)) (.seq (.w4 125191293995522230 204564278067660174 134196186794630398 72275938525814146) (.w4 108264519730925286 110973191215847606 181203336792574926 197533034289890702))) (.seq (.seq (.w4 191755740565144630 113790311753648878 29768184500391410 143347787066711754) (.w4 110942178254067382 250027739521688010 100142834077865290 218075742794482510)) (.seq (.w4 125188987527303146 204601219116636334 211748526167481 198376703454019994) (.seq (.w4 112245364670005898 290136454821382986 98027493991191418 222298691937308134) (.w4 99578015871341598 47641098033629954 78462620829419802 290174503880295766)))))) (.seq (.seq (.seq (.seq (.w4 1196395377137601 144607771537902242 15137593000921686 77343747518831170) (.w4 106893242805065286 125188987453770874 204566034782817774 22872867783772942)) (.seq (.w4 45396779082159134 236509372898547934 27941573484151394 125615404587089986) (.w4 21745219724971494 144573438544778270 144893902248544930 96622279567541474))) (.seq (.seq (.w4 181343241022279434 21181617004939566 34833333674639374 242848379460191194) (.w4 7536716295245506 125188987425718890 204566034666819054 254808248593353422)) (.seq (.w4 83107447570236734 274228449951287338 41873274867483274 80295497043255474) (.seq (.w4 2190589032630422 144581745121499714 101685195626318058 204566034692377314) (.w4 7815008954649311 125615404755517814 22876625875439078 290658500597191710))))) (.seq (.seq (.seq (.w4 135464245725430382 222438540327718682 227226728950336162 70495457971882) (.w4 97890140857767446 125471291359167654 83812200241632950 97327762198300990)) (.seq (.w4 22871295748671966 129416974804653086 134619503091719194 274228432770894562) (.w4 41913570356173898 101686260583047029 204566034744544742 179795256562911898))) (.seq (.seq (.w4 283383430489772054 98024324214096078 204566034744544742 195561936494466594) (.w4 125332705532644850 71174058872302 292915982626788722 44971595555341586)) (.seq (.w4 125471295719407622 80292517505308091 195698902892611734 204565759736878626) (.seq (.w4 290136454812733054 134200683658022494 47078130907680498 173143574112968306) (.w4 144893902250773154 15129947908152614 41872480327764954 181203336652199494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55522375866714830 129416974662174030 245384179928603674 200659465592704742) (.w4 104359985113667721 108721490073026562 23154158090000754 278451571010241810)) (.seq (.w4 105908282246105238 181203336817740810 47220453269247670 253120322299692346) (.w4 134200683677686858 278420059979845362 208890896042887758 140807966840786434))) (.seq (.seq (.w4 181203349518090542 258608130868940707 95772193698024310 112100293744861374) (.w4 230321634988460826 104922029013539970 4152028661485474 15135350934536226)) (.seq (.w4 41872506004249154 125471295653744114 56790117116876470 129416974662174030) (.w4 245384179928603674 100137714534911718 290174499709452938 227220677302622765)))) (.seq (.seq (.seq (.w4 155306741310622654 261849314791721870 100846500049521230 125608906559527498) (.w4 204567469211717094 98027768900688702 254807763218533122 47641098029697538)) (.seq (.w4 290174499727548018 108441466827120361 125188987523637302 200664250251415270) (.w4 131666021445473313 172052556629213750 112102604335680374 145742837050838134))) (.seq (.seq (.w4 181202499228863202 83248782105843382 130536389186228722 8488602628984550) (.w4 95490615835693622 164070256937340402 104082092161308545 43140642437403190)) (.seq (.w4 31454989717013230 229192260541808642 106614001126285374 98032828467710938) (.seq (.w4 204566034744544742 129412074152463998 64248100144749594 77196206780384714) (.w4 66785124485892138 83810628206528906 100423974057347230 294360825731686026)))))) (.seq (.seq (.seq (.seq (.w4 22874289397342555 181203336722192882 220997644411670246 104922947951985258) (.w4 229200051681427458 290279932551302258 100420800278764202 77625119492084446)) (.seq (.w4 81981981598091114 48063443642681738 129409578728097118 130537046332082494) (.w4 47641076519732562 125194364873153562 134200683612804126 294355495675825906))) (.seq (.seq (.w4 101682910762538567 283416360035487206 25969135374240593 93100771326892346) (.w4 77343747715828518 98024324218953590 113790354677632486 83814704107294194)) (.seq (.w4 352125066089966 278487331072050138 101686037248942325 204566034744544742) (.seq (.w4 95778795255530039 278449728520921190 83816894639705694 181203336722189950) (.w4 125611680963170034 181199840739106539 292242788519813223 125194901601454934))))) (.seq (.seq (.seq (.w4 113792502195229726 176558453252787698 25548602374686562 109424705147177766) (.w4 134054680548281990 12596810547004618 41733409141096566 216105336094917502)) (.seq (.w4 227226462438491518 224972077276660142 125188987431488630 204566034666819054) (.w4 113790316084005646 85785028944268786 134619520277873990 256495513560221258))) (.seq (.seq (.w4 142328734284193906 141799073286784170 291960046387272990 189650360570281986) (.w4 97746014640216378 125611680990300878 294498724175218078 57355858776719739)) (.seq (.w4 13302765903742470 260437082360847082 57634301508264050 22878339685352774) (.seq (.w4 181202499228863202 97324085753876210 282081609889547678 8656671948341250) (.w4 2463230346072286 41307159374793370 141526290 0))))))))
def a21 : List (Nat × Nat) := [(1581,69218456445757905827905675),(513,626468390119456136476063047819),(1453,13892329549),(198,2810166144837298477726870715187279292746932230),(145,1143929442861986758229482528910),(695,89727778340759527165590786389464809488),(93,341703490734638974570481197062),(1390,4686036002955804123195),(297,76473450479738444687442079),(1000,5760877810342616217723334289399822),(1071,1337044158837664483324690161723),(1425,596752993030458038513786380318),(2013,703226112905805387095458684954),(141,4766920916563520278258025855574044),(2073,2841064325569755357191),(94,190078175607593859961644977216983878087632678216091527445628567569),(1978,343044673271756845128220997745712556269598),(1079,47192705332059186604225065164021669905)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75193640786269213 54256082078339942 57634301577989014 290696308237206854) (.w4 45675184223100190 242420991660982930 108441320813168874 125188987383914218)) (.seq (.w4 134620937473297898 97326216058179302 125614330938987042 262265703399464683) (.w4 249457324851530718 189650360578015234 105905421968147054 278452198154508786))) (.seq (.seq (.w4 134198725034053094 200624762283693750 41876241706749426 125188987431488078) (.w4 110239478753988326 80719364122417614 14710497166426126 56651157862946002)) (.seq (.w4 47500343371171430 73120819873390810 104920405402912126 134619228076579066) (.w4 50601369924210406 227221007898845286 4156083238149406 22873670997704706)))) (.seq (.seq (.seq (.w4 125611681006944686 77054179851870382 252132659993708638 77342854165628070) (.w4 134618399265330446 200624328465387238 81423119205375722 89868791246425726)) (.seq (.w4 95775037200992474 77338082593808486 125186401987005234 134200683612804126) (.w4 200624762222874354 294360954565758450 2463230527963515 88883680420495978))) (.seq (.seq (.w4 47218885574593014 258331487689314842 249178173450951510 101123117418220110) (.w4 278451669786496010 204566051924413926 98027768900688702 125614330938985230)) (.seq (.w4 303368951792246958 303403823571077438 112348371973378301 112103394737460366) (.seq (.w4 103235979267477758 177823390893673122 47500343329884550 43145298217737338) (.w4 6404361054913606 21890587196588034 125330553858362278 134197303374056942)))))) (.seq (.seq (.seq (.seq (.w4 163328825396760310 113790316055563954 49330016617696754 181200214261958506) (.w4 239747884696314030 267902040463967878 49330016617697010 278451489447679558)) (.seq (.w4 80157680344866990 76915741324546386 304491584087327906 62560156556659006) (.w4 50035147205184258 62601980942419322 106896841924746185 47219014599509434))) (.seq (.seq (.w4 62565508246734150 98031892164840410 134197303451782630 50035069961309942) (.w4 77618762976789882 51553337762848490 105907410320956062 94790793784003594)) (.seq (.w4 77618762835887502 44825694497120430 112379543895348606 95775281869163430) (.w4 51585480087243342 85781455675791642 47500343325951430 304633988217904138)))) (.seq (.seq (.seq (.w4 97324085754273214 66781443657239174 83533229130582174 239754542811390410) (.w4 134197015710733894 294502177398922986 87617236300897727 81001169989601690)) (.seq (.w4 21746267719664982 86068857566333798 59186833410034050 264101965074202626) (.w4 236794086271949558 100137272311356862 77624041326058994 94788225314129770))) (.seq (.seq (.w4 125614330938990314 134761674987474406 134619503091717814 200665457039444706) (.w4 183037639896143721 62137059311290162 97750554643858762 66219554603996190)) (.seq (.w4 125190091247912354 283348247372043958 112386286925578454 9218441023004742) (.seq (.w4 198094042879033354 112238814925489570 181205759109041894 50071194846695970) (.w4 49476324806822949 151926125219742210 110269216022402342 64956181554601598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 60167271343916850 252139038010705214 61996390573736966 112238815090117794) (.w4 125330553870814026 134760240476918814 84093593583031990 294358579418302298)) (.seq (.w4 237922257102938290 81277860246259322 83250169410159950 254812947210372838) (.w4 204567469185900146 84093099816847194 263856589290276258 47501610534508429))) (.seq (.seq (.w4 76774840390060174 88779153751476566 59747623016795009 97179242208887538) (.w4 240031637014387010 125330553774080070 294355392628986910 21890862210652839)) (.seq (.w4 105345229209930594 220998481908534758 102248897087608446 178244692798016342) (.w4 276484330031876462 58620142715604546 188380192709479074 64811595692966470)))) (.seq (.seq (.seq (.w4 73399739299077142 65374914895349322 158964485654513370 256501874379916606) (.w4 242424376076344318 80298788128884450 125609756739438742 181202499228863202)) (.seq (.w4 97324085753876210 66219554603993870 64775957224298054 305052665823430742) (.w4 75508198763594902 221735175076906822 62138141626533182 47641076638223998))) (.seq (.seq (.w4 97745177362897994 96478518362969118 106755507455068502 236793184358960870) (.w4 167940363004614326 199076439399794918 351979256619078 76780020286030810)) (.seq (.w4 134618399178164994 21887756973840970 181203336755874778 168009210088460834) (.seq (.w4 97603739614123201 81424357277635894 47503753546369118 61999989898812514) (.w4 236793184405755542 181202499203564942 204566051880636146 66219554603993806)))))) (.seq (.seq (.seq (.seq (.w4 178351110327047750 166146770439176806 38492933776934006 38913917702308842) (.w4 220327959175168542 110270800775811498 264940299766013566 85922077204880650)) (.seq (.w4 62137059295299398 254806676558646018 125471295653748338 204566051880637470) (.w4 66219554603993870 294354005308672798 104922029087558027 21181402339021882))) (.seq (.seq (.w4 197528494470397962 98026686715467262 204566034744544742 294355336717994678) (.w4 10912430912676018 35261413219440794 70529811415790 112097991479333038)) (.seq (.w4 96198928931035254 97609984676924478 261562600118754942 47500738479327622) (.seq (.w4 132789877131385854 113788151477898930 125189829230400034 181206300275183082) (.w4 204566051880636146 66219554603993870 50039016923532062 85964404123960738))))) (.seq (.seq (.seq (.w4 92818824089768921 99575881227634838 83533821876439382 75050889090893198) (.w4 75652892089457090 136587177940158286 258325109498643774 221734530766670210)) (.seq (.w4 77338082614252506 50034726253435466 134620937473297894 97326216058179302) (.w4 66219554603993870 93627142337140294 168116640234803858 177823210501511242))) (.seq (.seq (.w4 85782142786275950 48907864254777546 47500343386113662 252139038189231206) (.w4 292805850191829478 112246644576552674 134761674961653222 134619503091717814)) (.seq (.w4 84093593583028962 50033712633415514 254778537235912262 98032158499085646) (.seq (.w4 50033712633417446 221734203454494278 75373637572697734 47219229138028354) (.w4 252139038204691782 175469817342002914 0 0))))))))
def a22 : List (Nat × Nat) := [(1079,5760828287604881177273567122006033),(1592,76473450353601367008452624),(1347,2821349196840546725902903928343492238000766993),(2155,2810221966267064754552990592570900211792175164),(1087,792319408538911166999526899737),(444,343044673616602387531668576372398152589371),(1703,40047415450873956622862112874427695134),(1425,72845824344538330685726750),(1874,343044673413760957009281244736736233341005),(630,345768760362183318037422838059983116165259),(355,72845824344521838011310110),(1978,623994625624176188633507127326),(1246,141120393475257421896414904736482949037254111402683503389432253002717004564180760010027794727543478009886)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 278456347156876249 181202499228863202 204566051880636146 66219554603993806) (.w4 200622816558254238 77130355810478 264939028564479038 65516721875520254)) (.seq (.w4 100419021968056014 130537046351742286 254814274355273354 181203336722194034) (.w4 99578015871864550 50316020823165622 304600162164476702 83531794717022510))) (.seq (.seq (.w4 41878453639291054 97322964926143562 274235897618145519 249181180145244318) (.w4 83536751202994766 50034545831649002 200624233928918874 181202499228863246)) (.seq (.w4 294355427055570662 297313521309879055 70435317285930 219204090794017078) (.w4 236516919264352790 125611517650737410 21885566441033198 101683314268767242)))) (.seq (.seq (.seq (.w4 181205759117430246 46376062649670167 134196620551982190 253224300157013478) (.w4 195704349015739926 47782750370726546 254806676635323138 222298691937574514)) (.seq (.w4 111958087212270190 125190091247916062 232431326287861430 103232706599653850) (.w4 10908604966830594 252140240557509282 296891596640817282 253260582834215162))) (.seq (.seq (.w4 234962785368738726 29062959255978430 125611311575534702 181203341042453218) (.w4 204566051880636146 110380242095770382 103375119270354710 148236298485698022)) (.seq (.w4 154888802322939966 26111341756750082 10913638694193726 26389423851768482) (.seq (.w4 198932441938854006 98027494118064558 134196178118446566 99153544221234870) (.w4 47782140456672330 21885377626834250 280000343857271838 100565029450746690)))))) (.seq (.seq (.seq (.seq (.w4 26112166362286754 101824988031033346 134196178118185266 99152010917910198) (.w4 81565099121122378 274228449951286890 154922320097903242 202591616753145201)) (.seq (.w4 204001938008244974 100420216005663338 213855374616364666 154884601792370830) (.w4 134196178092884590 224971325505476278 129412065562529406 81558811212454938))) (.seq (.seq (.w4 274228449951287442 181200214426978650 94509764429062318 202032665432625418) (.w4 90570790722013906 34559598246435514 204283911161977846 92261517739755094)) (.seq (.w4 212446402114161446 140810779834911666 37507715357807878 70495454036718) (.w4 236509810917185046 125612935063735426 125471295653743330 134197303374059694)))) (.seq (.seq (.seq (.w4 80293775986593526 99153544364235002 57775227947255102 86766115461990946) (.w4 100283829241840990 181200214426978650 26355666580349106 125473541947195394)) (.seq (.w4 15132386477577246 15169994257269170 154882273822706609 95773641183265198) (.w4 84234275301823114 181203336722186890 224971914015870694 254808248593357850))) (.seq (.seq (.w4 47782866274026814 193129590262662474 492583397429194 21890029007733802) (.w4 46373481335817018 108582294517519602 125471291335575898 99575868431472814)) (.seq (.w4 13126342638111490 41312425183352306 181200184146202094 94223815163942843) (.seq (.w4 103800771886914094 98167364001795206 26389595608777446 73291479580790) (.w4 125615426234945842 97746014742711010 47219074653687526 21885377626834234))))))) (.seq (.seq (.seq (.seq (.seq (.w4 27945154444629022 101826693328606650 134193657046306278 112766766338212462) (.w4 27942913568212242 134193657024548326 112661246606476059 15130132644301970)) (.seq (.w4 134198725124230630 290697154291598107 21885386143635498 109002599937541130) (.w4 27939705107188538 253120356481567066 222298691937180746 80293775921058846))) (.seq (.seq (.w4 232431330425411834 57632016676618758 252137143930126754 54255695520929102) (.w4 105064896636327826 198519133184133794 225251310076758862 134759969885192814)) (.seq (.w4 80293728676813630 132224414502689018 43137214858336254 15133109141700610) (.w4 125611680963169038 42757995180786314 187536077146754097 18227263583884134)))) (.seq (.seq (.seq (.w4 256494087604208958 49470882899237886 105348055398157186 291827937484800310) (.w4 42716943819544074 125188987358085550 134760240476918814 50601992643742478)) (.seq (.w4 294356290259455662 97609546435822783 174727342166969346 47500343335126602) (.w4 296888869393996922 95772193773782534 202591719717669782 29068431021512022))) (.seq (.seq (.w4 101121300589642762 132787123886951446 163329327764541102 125330553870813530) (.w4 134197303451781850 224971325507571446 915164193726638 189506900107793346)) (.seq (.w4 13019156161303874 633342351971698 26952055801315342 125330553778406138) (.seq (.w4 26991943180946926 95772193932774265 112520225408095406 64531417811061418) (.w4 183031390737604342 134760240520302054 50738808826959542 294355031785933570)))))) (.seq (.seq (.seq (.seq (.w4 103376588004952747 165014892016899522 38493019496976626 229191959711908590) (.w4 112801803477390778 125471295653743274 50738314955918042 196017666697661186)) (.seq (.w4 148975667290510669 26389453780353762 195702471941619714 112804466409538710) (.w4 4016604201027378 125330553936349882 96479643609927150 84374020589421986))) (.seq (.seq (.w4 196021119999738478 43698992444151153 200485901544391722 15699013969319154) (.w4 200516623478887454 217659397114631561 36386758942332346 125471291424702910)) (.seq (.w4 21887705333569710 74951222135723038 220466690805406542 134198725033788690) (.seq (.w4 50738808826957558 98173165435199662 95778571846883210 101970600311456474) (.w4 65944023866218230 222297854472423506 204566051924413146 50738808826956494))))) (.seq (.seq (.seq (.w4 84374020589424254 65514737539947594 47783162636731946 48204065139131722) (.w4 125190091238219378 126880765314965678 23157289189187654 222298691844508506)) (.seq (.w4 220470805299399426 91269732269754034 274228449951287110 36388416836012382) (.w4 294356277393558350 229192367773876955 100700793302880774 96623387654817586))) (.seq (.seq (.w4 220471256345412314 245382053851237862 99574764581490406 99151108971895034) (.w4 84239162897532646 47783162636732230 48204065139131722 103623957891456626)) (.seq (.w4 186268988573687154 107600121407275570 183031390737604342 134760240520302054) (.seq (.w4 62137149534439658 278836933983406430 213011091587925590 6125003566812034) (.w4 98024457498074438 50738808877681370 57774738320983358 96568654))))))))
def a23 : List (Nat × Nat) := [(2164,42041723967216871099855274306861932683),(707,8892312542051391987742),(1669,554659705931130944938924679227),(552,91057290349709992489856061249141596237),(1799,343044507239979074290739560898141429915696),(1598,5111721883151915634393178664558622),(1056,1395308893196439261232633940549015779330275106044329645834945113079832),(1100,28913305319217750087666776208549609486),(107,8855337954476063858735),(598,5111707024545680720780784814219294),(682,1718873512964798778676240956770190785397113432264236298723168134348817),(1424,41873278327652790411504558637301743633),(1566,46590159924576731631906179279767865411254818414669),(1392,41875103945073682439383316919115800606),(182,14081011818207631993375832428524225317279843188846897060378068693620604945),(736,306313941091085410813236155764975715270151059318660182294299903977431767010801347462638983216240712204305)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48345167740077385 102105526946039130 294357986790542822 67911668784466819) (.w4 135464310196209406 109847390069788686 97461374278634418 255230890455141250)) (.seq (.w4 245382053950980826 80293707167895282 130535568875133178 254807797558086402) (.w4 56795301170710874 88877487057864518 68048029510732322 60308073240921406))) (.seq (.seq (.w4 15700598740288862 99575211159786526 134197015702735702 274794151884464302) (.w4 58625575663246158 46659534819232906 112661143353492762 57775524305507778)) (.seq (.w4 130536595326960966 274234772143015234 134620937498856162 99574743171796710) (.w4 84232935325894890 36388644506207555 113791243813588454 140811062268235250)))) (.seq (.seq (.seq (.w4 125611680961339638 34691801621135622 134196302647989758 148410886772592102) (.w4 195979901052984046 290698601648032902 125186663798343138 113787807795975198)) (.seq (.w4 43558899222515186 352254062428286 99152504930894810 105306962301356666) (.w4 112666499098812662 181203336635026262 4472248619568870 23154686483434537))) (.seq (.seq (.w4 54257744326890706 105067525212800382 138419617001439542 101827608098966234) (.w4 113790084182773222 294357986685947378 84515148887791983 134018547865160374)) (.seq (.w4 105062044913701194 96617559318794462 192178657593071982 80294561866388826) (.seq (.w4 113790311694665122 101829102615858674 192361945250336486 45676043116285061) (.w4 134198725033792858 155978191890482914 137857358568294658 278873302503065518)))))) (.seq (.seq (.seq (.seq (.w4 100278039650833150 50738808826957558 173849044002997986 187536081316158838) (.w4 103795553521567326 95772193773783990 177122353334125586 97748969680213590)) (.seq (.w4 113790311760073250 37652807948635634 250587398491316398 180919181687456866) (.w4 102246491846416018 37648474325323910 199073183759795182 232996776927499902))) (.seq (.seq (.w4 21890548555252746 97746014742842854 80296979966661662 113790316055561634) (.w4 44825436754906610 109852956419359470 295905901536808006 15695444788971014)) (.seq (.w4 102108486156359254 254526808033922194 64107654741297630 60167271355976222) (.w4 47500343325951590 253827754921630730 47361637370364030 224971325493282210)))) (.seq (.seq (.seq (.w4 97746006127480306 134760240476918814 225013042524916430 219342298525404045) (.w4 100838889386742658 47641098118434278 23157434145939058 55527426908553866)) (.seq (.w4 47642665657245698 97328342178798618 46376079784214974 106754914780646354) (.w4 212622981031205114 37650540196860841 190491366617455538 212587448826140186))) (.seq (.seq (.w4 15692897862222858 224971952579480530 181203336722189810 225007098387959526) (.w4 178526803381911793 95491362956312782 9218471011226582 633320885650166)) (.seq (.w4 34692858211008522 15277213858338114 125611517769881858 94789681378954730) (.seq (.w4 36386170553434734 204565759822859382 162340695005496535 112381863109269874) (.w4 253259483325209046 96477444574218070 112241563653047510 47781818319179822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47641076596411138 125188987592186954 99578015871341598 145777836697650578) (.w4 112804303152421833 286476172119313422 80292268431313634 134196611848019242)) (.seq (.w4 45713482384086710 143200980828881241 12596810547008650 250729738937631054) (.w4 146016718374243002 47502215935623818 58759295340059750 125471291346459946))) (.seq (.seq (.w4 134760240476916442 163327386480481974 125611680961594746 294361444282991214) (.w4 228631973448555819 108728538210831362 51583556038625978 77477780704137270)) (.seq (.w4 181203336731887850 94789737287192294 252554881040975250 47501387012179398) (.w4 294356565156895742 185990335615894971 51582181476864330 256495513548817994)))) (.seq (.seq (.seq (.w4 202591621022286186 36387515012421146 98024328751547686 97324068574401566) (.w4 132792685814418190 294356290289208482 113223775652715819 286476172106075158)) (.seq (.w4 181206300249623298 125611680961332626 112239940184377578 286512584770916070) (.w4 291964268398578825 107593812087734630 146021833829062122 77056259534422450))) (.seq (.seq (.w4 108862034286938206 252138277995480390 80293101540941774 132934574412598402) (.w4 49332524913725118 125609739648699554 181202499229126118 204566051880636146)) (.seq (.w4 224971767889201870 95777222107046062 355105773394062 191477224852755898) (.seq (.w4 15277213858338186 125615340248963330 134199979164503526 181200931639728714) (.w4 199920486469245427 172333374483795602 32023239721683814 104078613447379670)))))) (.seq (.seq (.seq (.seq (.w4 248900078634993458 62138175988631382 77196352974031542 52145238813247758) (.w4 129409578728097118 47078160973499994 274234772334380362 77478957434997466)) (.seq (.w4 21891545134996042 181202555046004006 125190091231661018 59045051139203246) (.w4 61996880345892158 225253376015801466 52146711962654234 77476655250211850))) (.seq (.seq (.w4 94793924789210066 181203336747882746 97326216058179302 13130637642238734) (.w4 99996869821666802 175995293738929286 175154768786824682 105062766347097930)) (.seq (.w4 70495454039970 22870303786997270 181203345337814030 100137714534914878) (.seq (.w4 224976651251944194 56795301170581082 47641098025634306 111959122360344178) (.w4 99575593575321318 21747147255554222 125188918671642866 19498031774274590))))) (.seq (.seq (.seq (.w4 97742982651249226 177928167464962766 202033717706162354 21040776371962470) (.w4 44543653477023750 197810588014680546 125330553870817838 30470471742328302)) (.seq (.w4 229191001971688518 56049635840426642 163193009848257150 112522673597252450) (.w4 98168532120179062 26393624288105062 23158311188758646 125329724914601094))) (.seq (.seq (.w4 47221411018642462 83107486233986362 47641098034677354 274228467131680434) (.w4 204566034680056042 96481310044786150 294359240888356334 184162367336385059)) (.seq (.w4 58624424640056186 47641098009511546 125189103302942322 202033351419207854) (.seq (.w4 92679070096884254 235811698317922918 125471295628447218 274230052098349230) (.w4 38491975986121838 38533881791579258 0 0))))))))
def a24 : List (Nat × Nat) := [(376,673511924299769971550215577677),(1392,39881606752359570708429309884768935984),(296,129968934380392119786619039),(712,46590516747419187370028961161045296171305950863390),(1057,117612771312168453534070477323210174448545987381468614940955617631116219105297),(1598,9298140911673002123294),(1413,36225661774778107218332368202992410654),(648,12706325284009848078840552965283747491935689265997871445164049),(273,258735028332124107382791102821685070701376823483314075219661876788738113349234104876736446470)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134197015556066437 72974210985133127 97602623064837162 191053118374874178) (.w4 96616756058592338 83390945601456674 47641098010691362 125190091238219378)) (.seq (.w4 188801915519436194 222297888778554038 87016715222196402 182608766031698958) (.w4 112802495033449566 84377886061174138 198935384037590758 134761674987211886))) (.seq (.seq (.w4 134619503091717814 83390017812499170 129271336781290570 90144360834600542) (.w4 82404129496171854 86766098281597358 294360825683838302 104928853603551355)) (.seq (.w4 248052745961406774 108443043020741186 125188987453770570 78185917641331742) (.w4 296788547357443406 148094173639810181 27801686508639994 73117860402629246)))) (.seq (.seq (.seq (.w4 1196653088148042 165721611877024738 10626013409116162 287040767051631266) (.w4 29069509220309898 125471291333479922 100140965824764078 47782866283073118)) (.seq (.w4 181200214264448330 165442953295536302 102246908608846382 125189829171682186) (.w4 134198725124230638 73120960525738162 224271636680739734 125471291359173166))) (.seq (.seq (.w4 139403027077336806 204281523057526018 23158311188759594 29070067476010014) (.w4 73114835890970798 199216798934698658 235809697101977174 248052909261783866)) (.seq (.w4 181203345337552358 56791530161114750 47922581589396342 90143832362912026) (.seq (.w4 129416489330869582 245383587063471130 294355448465264358 15270496469556107) (.w4 296710277071572454 254812088265284490 248089102920778162 10625682522183441)))))) (.seq (.seq (.seq (.seq (.w4 22877059648526422 256919611540047902 248052887728232686 125471291359166898) (.w4 134619503091717150 224976651251944162 47783128458923614 48204065159316810)) (.seq (.w4 274228458541484214 217763650085521530 98728054878050346 99998746552373082) (.w4 256780385991068286 104925774083985722 157562951885062970 222298691937176394))) (.seq (.seq (.w4 134200683612804126 100137761745473266 129414986125609730 77197263342345242) (.w4 274228449951287470 248052398106413178 263638887263837258 97183484751348330)) (.seq (.w4 241159370773826438 29067821232357470 160653584826531935 3307663932989090) (.w4 209775726912933006 98031707358955130 134760240520302054 47219074516977478)))) (.seq (.seq (.seq (.w4 50738808808342842 48064246813755626 48204065159316818 274228449951287810) (.w4 103758815569579614 10631012728768130 181203336729139082 47641098003482154)) (.seq (.w4 167514490980343410 58340591725117750 278875836549629482 181203336633977558) (.w4 57774738367778550 62137149534439090 103233398218492254 47922581589395630))) (.seq (.seq (.w4 90143832362912026 129416489330869582 245382676530404378 288303736465985254) (.w4 99153389536744894 60350181127560266 2466125192302905 56791396980951678)) (.seq (.w4 48064246790425462 48204065159316818 274228449951287810 254807767671180894) (.seq (.w4 134619503091718394 152596463490632418 135462806950316706 99152616562039938) (.w4 81565099120986434 274228449951287610 83149654407317854 234544184808770449))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181206300274924138 274228449951287074 94506934119801006 165721220857272842) (.w4 132230762497772194 27798190221498598 34973276594308354 40325544769160154)) (.seq (.w4 263671686592922666 288302585310943602 125471295628444474 130540263309513758) (.w4 129555723613965058 47782110551674462 62137931384030538 78182125297539978))) (.seq (.seq (.w4 59745135107743918 20200178323491638 101263451196427090 97461370158913446) (.w4 182189078963755122 21181402282529926 34695662792938890 139403533968548030)) (.seq (.w4 12596810549102906 23158311188758854 125471291295075162 204567469185898670) (.w4 68050529229540046 96477878331180350 78182825214679946 81981049448106166)))) (.seq (.seq (.seq (.w4 47783128268080478 253120322284881226 245382676690045250 294355448465264358) (.w4 139262812471402674 170508730629687970 60447316053263086 101260625108469434)) (.seq (.w4 97462937840060174 237919797204683586 64956628065913654 15558594252051766) (.w4 103233024415302078 181202499228862638 134619503091717814 224971419996457698))) (.seq (.seq (.w4 65515261717712478 53974280675199490 48345829112350014 47922581589394778) (.w4 50738808823291506 254812792625759974 87012600643657902 182608766031698958)) (.seq (.w4 46662317957913694 84373771482498330 248052767473600230 81982234887391354) (.seq (.w4 65516051832703406 47781818303186262 47923659673505374 253117826697332058) (.w4 181203336886295626 134619503091715830 294359322493127394 47224224339893875)))))) (.seq (.seq (.seq (.seq (.w4 73115558345639430 195979875357891706 22870303751610470 224972987735935714) (.w4 125616577206881966 204566034680056654 222761242711231974 153336699847644437)) (.seq (.w4 163470516227869346 278873302483013454 134758724297888122 80292281264442530) (.w4 108580864389745774 60167035177602790 294355237958256450 10625755744471183))) (.seq (.seq (.w4 181203336728740458 73114781186031919 98029641391344282 101825116982807714) (.w4 196021119947575014 2463135856394485 181203336728740458 227363192899672383)) (.seq (.w4 197526123616469254 111959663523730942 294356277459095270 294354731218141447) (.seq (.w4 92678043492192367 148971209202011002 227505115601502962 2468702222095922) (.w4 125330553851675242 242670465932268574 232853518233437566 23155833095396366))))) (.seq (.seq (.seq (.w4 87329963078782086 47500343342336414 107453353914473594 62000844366217654) (.w4 101826989678988302 204566051924413926 98027768900688702 125611681047710478)) (.seq (.w4 294502177563018654 294355001810520911 104645415827968399 57636474936952858) (.w4 251569710030589574 96339636409801850 493025755336630 34835562847993866))) (.seq (.seq (.w4 105485631688344538 95772193870255594 286900033921425666 104360049534899722) (.w4 222298691937176290 134760240476916442 163332720834841358 232994968692000158)) (.seq (.w4 101829712507901622 125616577206883358 108409715395469486 88883830721418510) (.seq (.w4 130816936432306678 296892644674313226 218356444464875014 134200683547790822) (.w4 100137693025996530 201190482555902202 203393870 0))))))))
def a25 : List (Nat × Nat) := [(733,84415755007608313004662449082377928911),(108,7379481334991404245041),(1873,792320314938127972791987970065),(1948,539804424906304066573258154014),(1582,4422077848832442796274540486189086),(547,49693899358669148236091597520248780042135245406225),(75,4868273528044354436309958833348615),(1392,344405636362743008130489642019968627728432),(1615,47192462123892557842584520889911738385),(65,326710122738554955660864501300696608669713),(1051,129966277905127018597703822),(723,4422077848832442868351377185660958),(1123,5192928284428202971740849022009483),(1551,163145876870159362766127676585456260541185647427330055)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 274230468744778781 104187590744673778 24984484178364242 72975984858303758) (.w4 118433785636523294 74524122986518990 119419407555693878 120123086407667026)) (.seq (.w4 120263802432458034 120685997706906914 121108192992627986 121389655084698882) (.seq (.w4 121671117176769786 122234058540649710 122656266711144986 122937733098310882) (.w4 123359932678737110 23154832380333262 116745257840217534 182893797219308786)))) (.seq (.seq (.w4 18233194915632262 5419331762979174 124063783249838462 351863048306702) (.w4 262268636847607194 34974316008243510 129552803079062490 198095237030025030)) (.seq (.w4 76774844780715030 125329724946713346 134196873993326062 94371351540207078) (.seq (.w4 134619460026962466 211462188808867254 132226368667585730 114211961567905182) (.w4 232994934315224234 61997807847675574 101829712588642366 125616577206883358))))) (.seq (.seq (.seq (.w4 186234415424807086 163469803301967586 69178787078151778 157423391263229778) (.w4 222297442054898850 96477092433826846 125189197864961762 104260277613825766)) (.seq (.w4 194151589320660909 125611680961335842 72975575803855674 251575607064727634) (.seq (.w4 125471291510691654 132930670307773146 113791789293044538 97786357528071666) (.w4 72975216085111061 232433337267719086 94505225594799350 213288799750128682)))) (.seq (.seq (.w4 104641305480594450 95772193781256662 254383716904014370 64108638314761142) (.seq (.w4 57633837640911390 252554872449074510 80294269952138362 125330553845124006) (.w4 134760240476917230 224971931097959118 232994968692524446 101829712507901622))) (.seq (.w4 61998696984810526 294502177563023422 54263362270036795 218356105143453726) (.seq (.w4 224972970478605910 232992456129973410 204567469350259534 72977216532619438) (.w4 101408453733452606 6125003562360178 186831075372763850 78609422811595370)))))) (.seq (.seq (.seq (.seq (.w4 57634739757324106 47500343401582214 158126262840007662 495701519960630) (.w4 34841275161445102 216108458719903746 101120583582685270 245379923585732078)) (.seq (.w4 224971845197172466 113790316055037342 274230103686188530 125192659628528670) (.seq (.w4 101164052870008550 182187799055372685 352490125988998 84378169619448794) (.w4 94370015803935490 204566034692377418 186233908618660534 101967233230635570)))) (.seq (.seq (.w4 69178787075133990 157423391263229778 222297442054898850 181206626622967542) (.seq (.w4 134197015614916842 57633893504456374 294355237947377326 37228924706129583) (.w4 197244691596116866 229197650551964726 70375187088338 152630611452429050))) (.seq (.w4 181200222799859182 13446071747121395 197526123616469594 294496074327856638) (.seq (.w4 212447226706174131 292103768871602370 101409072248062994 95772180894519766) (.w4 102246491991904498 81419280647259822 99157255024477798 125471295630934634))))) (.seq (.seq (.seq (.w4 98027769004232438 132787364513516302 232994745336532674 80296267132504910) (.w4 134197015723576138 101861843221026486 54256082293038533 61997971118294398)) (.seq (.w4 98030324375948090 224975117995937254 218398380734875038 134197015727639565) (.seq (.w4 91132988189674254 246368667897365830 34554087785828750 80291516827768298) (.w4 105201970662678490 98026845455453110 134197303399878118 232993976554557174)))) (.seq (.seq (.w4 201185663428400822 46693495126168606 89726550651898889 226524815207630142) (.seq (.w4 73114634932134134 222724185828033838 204566051924413926 98027768900688702) (.w4 125616577206884602 294396624394717990 232434904873894401 89582754972502770))) (.seq (.w4 73115077331192746 147993232261846218 65374914919205342 252554872449074510) (.seq (.w4 9221584929627258 195977074964890038 134761674987343334 98027768900688702) (.w4 224971931097959118 125611680961856926 61997808023964454 1763)))))))
def a26 : List (Nat × Nat) := [(1160,2921011168947074086376774270451729),(1084,39880004246396683468841432698564378653),(2092,42014858182026981705891869),(1551,539804424906304061075700015134),(2091,4422077853366468166266799253602321),(440,2431063009520020117840066375604099279225077777)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 44 then (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec90a11aca358c6af8b0915fa2b0c5478a8614ee29ac5180a0c12e623b03fe87dc0e241ae034905f80b0614e829c05210a301258205840a08120ed017b82c5051e0a0c12d824e03d8042008100a10032006000b0014 else 0x285850aca1514292850509ca1314252848508ca1114212840507ca0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec) else (if page < 3 then 0x28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d else (if page < 4 then 0x295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d else 0x29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad))) else (if page < 8 then (if page < 6 then 0x2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f053dca7b14f529e853cca7914f129e053bca7714ed else (if page < 7 then 0x2ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612abe5578aae155b2ab45560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e else 0x2b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045600abf957e2afa55ecabd15792af055dcabb15752ae855ccab91571)) else (if page < 9 then 0x2be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b3 else (if page < 10 then 0x2c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f3 else 0x2ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a9634)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b1675 else 0x2dec5bd4b7a16f32de45bc4b7816ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b5) else (if page < 14 then 0x2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8297042e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f7 else (if page < 15 then 0x2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a else 0x2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b))) else (if page < 19 then (if page < 17 then 0x2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb else (if page < 18 then 0x307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb else 0x30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b)) else (if page < 20 then 0x317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b98963128624cc4918913120623cc47188d3118622cc45188931106218c42988431066208c40988030fe61f8c3e987c else (if page < 21 then 0x31fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf else 0x327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c809900))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca2994432866508ca09940 else 0x338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981) else (if page < 25 then 0x340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1 else (if page < 26 then 0x34846904d201a3f347c68f0d1d9a3a347268e0d1b9a36346a68d0d191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01 else 0x350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b06958d2a9a5434a66948d289a50349e6938d269a4c34946924d241a47348c6914d221a43))) else (if page < 30 then (if page < 28 then 0x358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86 else (if page < 29 then 0x36146c24d841b07360c6c14d821b0336046c04d801afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f1add35b86b6cd6d1ad835ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7 else 0x369a6d30da59b4a36926d20da31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b30365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b)) else (if page < 31 then 0x37206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a26d40da79b4e else (if page < 32 then 0x37a86f4cde91bd137a06f3cde71bcd37986f2cde51bc9378e6f18de29bc437866f08de09bbf377c6ef4dde1bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b91 else 0x382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd5)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x38ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17 else 0x3930725ce4b1c9539287248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67184e301c5f38bc7174e2e1c5b38b47164e2c1c57) else (if page < 36 then 0x39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e511ca13940727ce4f1c9d3938726ce4d1c99 else (if page < 37 then 0x3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c07378e6e9cdc else 0x3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f))) else (if page < 41 then (if page < 39 then 0x3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f else (if page < 40 then 0x3bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b887704ee01dbf3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f else 0x3c4e7898f129e243c467888f101e1f3c3c7874f0e1e1b3c347864f0c1e163c2a7850f099e123c227840f079e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fcefe9dfc3bf677e8efc9df83bee77d8efa9df33be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de53bc8778cef11de1)) else (if page < 42 then 0x3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e393c7078d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e28 else (if page < 43 then 0x3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b else 0x3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab)))))) else (if page < 66 then (if page < 55 then (if page < 49 then (if page < 46 then (if page < 45 then 0x3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789eef3ddc7bb4f761eeb else 0x3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e) else (if page < 47 then 0x3f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f783eea7dd0fb99f723ee27dc0fb79f6e else (if page < 48 then 0x3fea7fccff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb1 else 0x4082810101fa03e407a80f101d2039407080dd01b2035406880cd0192031406080bd017202d405880ad0152028404e8099012a02440468089010a020403e807900ea01b4034806500c2017402c805500a201340228041007a00d4018802d005200940108015001a00240028000fff1ffd3ff87fe0ffb9ff6))) else (if page < 52 then (if page < 50 then 0x41048205040207f40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a042 else (if page < 51 then 0x4188830d06120c1418082fd05f20bd417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413c827504e209b4134826504c2097412c825504a209341248245048208f411c8235046208b411482250442087410c82150422083 else 0x420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838506fa0de41ba837106da0da41b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c94190831d06320c5)) else (if page < 53 then 0x4290851d0a321454288850d0a12141427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a12f425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107 else (if page < 54 then 0x4310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a52149 else 0x4390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c52189)))) else (if page < 60 then (if page < 57 then (if page < 56 then 0x441e8839106220b441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f6a1ec43d687a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d143a0873d0e721cd4398872d0e521c9 else 0x44a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f511e223b447488e511c2237446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d1092211) else (if page < 58 then 0x45268a49148a290451e8a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa254 else (if page < 59 then 0x45a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa294 else 0x462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d4))) else (if page < 63 then (if page < 61 then 0x46aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a326464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316 else (if page < 62 then 0x472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc237746ec8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac2357 else 0x47ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397)) else (if page < 64 then 0x483c907520da41a4832905d20b24154828904d20924114820903d207240d4818902d20524094810901d20324054808900d201240047fe8ff91fea3fc47f68fe91fca3f847ee8fd91faa3f447e68fc51f823ee47da8fb11f5a3ea47d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f691eca3d8 else (if page < 65 then 0x48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f else 0x493c927524e249b4934926524c2497492c925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f))))) else (if page < 77 then (if page < 71 then (if page < 68 then (if page < 67 then 0x49c0937d26f24dc49b6936926ca4d849ae935926aa4d449a69349268a4d0499e9339266a4cc4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f else 0x4a40947d28f251d4a38946d28d25194a30945d28b25154a28944d28925114a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f149e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e1) else (if page < 69 then 0x4ac495852b0255f4abc95752ae255b4ab495652ac25574aac95552aa25534aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94cd29925314a6094bd297252d4a5894ad29525294a50949d29325254a48948d2912521 else (if page < 70 then 0x4b5296a12d3a5a64b4a96912d1a5a24b4296812cfa59d4b38966d2cd25994b30965d2cb25944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0296012bfa57e4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b52b6256b4ad495a52b425674acc95952b22563 else 0x4be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e44bc697852ef25dc4bb297612eba5d64baa97512e9a5d24ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2daa5b44b6696c92d8a5b04b5e96b92d6a5aa))) else (if page < 74 then (if page < 72 then 0x4c6898cd31926314c6098bd317262d4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f5 else (if page < 73 then 0x4cec99d533a26734ce499c5338266f4cdc99b5336266b4cd499a533426664cca9991331a6624cc2998132fa65e4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d32526494c90991d32326454c88990d32126414c8098fd31f263d4c7898ed31d26394c7098dd31b2635 else 0x4d6c9ad535a26b34d649ac535826af4d5c9ab535626ab4d549aa535426a74d4c9a9535226a34d449a85350269f4d3c9a7534e269b4d349a6534c26974d2c9a5534a26934d249a45348268f4d1c9a35346268b4d149a2534426874d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533c2677)) else (if page < 75 then 0x4dec9bd537a26f34de49bc537826ef4ddc9bb537626eb4dd49ba537426e74dcc9b9537226e34dc49b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d34da49b4536826cf4d9c9b3536626cb4d949b2536426c74d8c9b1536226c34d849b0536026bf4d7c9af535e26bb4d749ae535c26b7 else (if page < 76 then 0x4e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f8 else 0x4ef49de53bc27774eec9dd53ba27734ee49dc53b8276f4edc9db53b6276b4ed49da53b3a7664eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba7564eaa9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d113a1a7414e809cfd39f273d4e789ced39ca738)))) else (if page < 83 then (if page < 80 then (if page < 78 then 0x4f749ee53dc27b74f6c9ed53da27b34f649ec53d827af4f5c9eb53d627ab4f549ea53d427a74f4c9e953d227a34f449e853d0279f4f3c9e753ce279b4f349e653cc27974f2c9e553ca27934f249e453c8278f4f1c9e353c6278b4f149e253c427874f0c9e153c227834f049e053c0277f4efc9df53be277b else (if page < 79 then 0x4ff49fe53fc27f74fec9fd53fa27f34fe49fc53f827ef4fdc9fb53f627eb4fd49fa53f427e74fcc9f953f227e34fc49f853f027df4fbc9f753ee27db4fb49f653ec27d74fac9f553ea27d34fa49f453e827cf4f9c9f353e627cb4f949f253e427c74f8c9f153e227c34f849f053e027bf4f7c9ef53de27bb else 0x5084a105420283f507ca0f541e283b5074a0e141ba8345066a0c9418a830505aa0ad4152828504ca09541228235044a085410281f503ca07540e281b5034a06540c2817502ca05540a28135024a045408280f501ca035406280b5014a0254042807500ca01540228035004a00540027ff4ffc9ff53fe27fb)) else (if page < 81 then 0x5120a23d447288c5114a225443a886510aa211441a8825100a1fd43f287d50f8a1ed43d287950f0a1dd43b287550e8a1c5438286f50dca1b5436286b50d4a1a5433a86650caa191431a86250c2a18142fa85e50baa17142da85a50b0a15d42b285550a4a145428284f509ca135426284b5094a125423a844 else (if page < 82 then 0x51b6a36946ca8d451a6a349468a8d0519ea339466a8cc5196a329464a8c8518ea319462a8c45186a309460a8c0517ea2f945ea8bc5176a2e945ca8b8516aa2d1458a8ae515aa2b1455a8aa5150a29d45328a55148a28d45128a15140a27d44f289d5138a26d44d28995130a25d44b28955128a24d4492891 else 0x5246a485490291f523ca47548e291b5234a46548c2917522ca45548a29135224a445488290f521ca435486290b5214a4254842907520ca41548229035204a40548028fe51faa3e947ca8f851eea3d947aa8f451e6a3c9478a8f051dca3ad47528e851cea399472a8e451c6a389470a8e051bea37946ea8dc))) else (if page < 86 then (if page < 84 then 0x52caa5914b1296152c0a57d4af295d52b8a56d4ad295952b0a55d4ab295452a6a5494a8a950529ea5394a6a94c5296a5294a4a948528ea5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c5256a4a9494a928524ea499492a924 else (if page < 85 then 0x5358a6ad4d529a95350a69d4d329a55348a68d4d129a15340a67d4cf299d5338a66d4cca998532ea6594caa9935324a6454c8298f531ca6354c6298b5314a6254c3a986530aa6114c129815300a5fd4bf297d52f8a5ed4bd297952f0a5d94baa97452e6a5c94b8a96f52daa5b14b5a96a52d2a5a14b3a966 else 0x5408a8094ffa9fe53faa7f14fda9fa53f2a7e14fba9f653eaa7d14f9a9f253e0a7b94f5a9e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b6a7694eca9d553a6a7454e829cf539ca7354e629cb5394a7254e229c35384a7054e029bf537aa6f14dda9ba5372a6d14d9a9b25362a6c14d7a9ae)) else (if page < 87 then 0x5832c059827b09b5c70ba8d968307462a0aaa55ac2be063eab33d9613262599ac82189faa8958b8aa6993f2f14631abd495ff2b836192c9dd7cfb22e609ac9cd829320160cac0e97d02e7956c8bee95d32ed25ffac9f17c3b02f5cf6c0e55c6b2c85f06c11975e2d7e5ce4cba57bd2a0d5410a81d5032a05 else (if page < 88 then 0x65ceb3a58e2b11a585ebac996f30ab5d54ca3158032505d44b96d5ce2fe155a0b4a9582302058e8c2819193087616ab8e973a30be5f30bded7d9b1a859c8c9c958a2f796272c54d8f4ae565d30be715a2b2355dfabd357d3325661e4c9558f0b1e75fa4c1d5741b251649ec2ed8972fb862d6b0cd7ec32cc else 0xb0ad94f3082653ebabd77daed65d1cc3097f1aabe641ec71156fad506162ba5169dab9b57d6c245801aade5d7eba4d87c2d36)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10867 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10867)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 27, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5659) : wantedMask i=outRhs i := by
  by_cases he0_44 : i<2816
  · by_cases he0_22 : i<1408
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
  · by_cases he44_66 : i<4224
    · by_cases he44_55 : i<3520
      · by_cases he44_49 : i<3136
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
      · by_cases he55_60 : i<3840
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
        · by_cases he60_63 : i<4032
          · by_cases he60_61 : i<3904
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
    · by_cases he66_77 : i<4928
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
        · by_cases he71_74 : i<4736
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
          · by_cases he74_75 : i<4800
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
      · by_cases he77_83 : i<5312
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
          · by_cases he80_81 : i<5184
            · have h := outPg80 ⟨i-5120,by omega⟩
              rw [show 5120+(i-5120)=i by omega] at h
              exact h
            · by_cases he81_82 : i<5248
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
        · by_cases he83_86 : i<5504
          · by_cases he83_84 : i<5376
            · have h := outPg83 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases he84_85 : i<5440
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_87 : i<5568
            · have h := outPg86 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
            · by_cases he87_88 : i<5632
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2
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
