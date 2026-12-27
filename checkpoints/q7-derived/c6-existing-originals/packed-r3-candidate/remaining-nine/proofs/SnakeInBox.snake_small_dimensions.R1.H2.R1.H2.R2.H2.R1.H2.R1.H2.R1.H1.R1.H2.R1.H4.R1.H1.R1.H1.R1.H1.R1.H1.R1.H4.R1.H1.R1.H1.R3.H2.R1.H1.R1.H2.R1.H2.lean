import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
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
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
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

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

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
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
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

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

namespace C6Projection
def evens : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
def mkStore : Nat → List Nat → Replay.Store
  | 0, xs => .tip (Replay.readBits 16 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 16 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
end C6Projection
namespace C6R7LiteralCase0
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x10a20c02803,0x4a03402803,0x4a05402803,0x2082102202402803004005,0x2e03c03803,0x4e05c03803,0x8e05c03803,0x20c2182302602c03804007,0x3204404807,0x5204404807,0x9204404807,0x3204404805,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x5a04406805,0x9a04406805,0x5a0740880d,0x9a0740880d,0x9a0b40880d,0x2182302602c03803405004,0x1222340880d,0x86903,0x9e04407807,0x9e07c0880f,0x9e0bc0880f,0x12223c0880f,0x1220440780d,0x12204407809,0x1220840880f,0x12204406809,0x1220840880d,0x1220c40880d,0x12208408809,0x1220c408809,0x12214408809,0x1220c410811,0x12214410811,0x12214418811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x6606c09803,0x740c815,0x6a0640a805,0x640a805,0xd40c815,0x2540c815,0xd40e815,0x2540e815,0xd40a805,0x2541a815,0x6e07c0c817,0xae07c0c817,0x6e0640b807,0xae0640b807,0x12e0640b807,0xae0dc0c817,0x12e0dc0c817,0x12e15c0c817,0x22c2582b03603c05c09006,0x8b903,0x4602c0380400640a008,0x4602c0380400640b008,0x4602c0380320580a008,0x4602c0380400640b014,0x4602c0200320580a008,0x4601c0200320580a008,0x2301601c0200320580a008,0xf21641c819,0x8c905,0x8c911,0x13607c0e81b,0x13616c0f81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x3a06c0a80d,0x7a0740d80d,0x3e06c0b80f,0x7e07c0d817,0x7e07c0d80f,0x4207c0c811,0x420740c811,0x820840c811,0xc20840c811,0xc210410811,0xc609c11803,0xc60cc11803,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0x6a0b412805,0xca0d416825,0x14a0d416825,0x2482903203405809411004,0x2482903202c05009411004,0x720d414825,0x7a0d416825,0x92903,0x9290d,0x6e0bc14827,0x5e0a413807,0xce0bc14827,0x14e0bc14827,0x6e0a413807,0x14e0dc14827,0x6e0bc13807,0xce0dc17827,0x14e0dc17827,0xce0bc13807,0x24c2983303605c09c11006,0x93903,0x1521a41c829,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a01c03005209812008,0x2501a01c03005209812008,0x94911,0x94919,0xd60bc1682b,0x2542a83503a0580ac1100a,0x95903,0x15a0f41682b,0xda0b41580d,0x7a0b41280d,0xda0f416825,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b41500c,0x2582b03603005a0a81200c,0x2582b03603c0600b415024,0x96905,0x96919,0x96929,0x620bc15827,0x7e0bc15827,0xde0fc1782b,0xde0bc1580f,0x7e0bc1380f,0xde0fc17827,0x15e1bc1f82f,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x25c2b83703005e0a81300e,0x97919,0x97929,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0xe60dc1a833,0x1660ec1a833,0xea0d412815,0x2682d03a03c0700d412014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0x9a919,0x9a929,0x7e0dc19827,0x7e0dc19817,0xee0dc19817,0x7e0dc13817,0xee0fc1b827,0xee0fc1b817,0x16e0fc1b817,0xee0dc13817,0x16e0dc13817,0x16e1dc1b817,0x26c2d83b03e0700dc13016,0x26c2d83b03806e0c813016,0x820fc1c837,0xf21dc1c837,0x9b929,0x9b92f,0x820e41b835,0x720dc1a819,0xf20e41b835,0x1720e41b835,0x820e41b829,0x820e41b819,0xf21041c837,0x720dc14819,0xf20e41b829,0x1720e41b829,0xf20e41b819,0x1720e41b819,0x1721e41c837,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a829,0xf20e41a819,0x820e414819,0xf21041c829,0x1721041c829,0xf21041c819,0x1721041c819,0x1721e420839,0xf20e414819,0x1721e41c829,0x1721e41c819,0x1822e420839,0x7e0f41d81b,0xf60f41d81b,0x7e0ec1981b,0xf60fc1d81b,0x760cc1581b,0xf60ec1981b,0x820f41d82d,0xfa1041e83b,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0x820f41681d,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a0f41a82d,0xfa0f41a81d,0x17a1f41e835,0x17a1f41e82d,0x2782f03e03d0740d01601c,0x1822f42083d,0x9e903,0x820fc1d837,0x820fc1d82f,0x820fc1b82f,0x820fc1b81f,0x17e1041f837,0x820fc1781f,0x17e1041f82f,0x4f85f03f0740d81701e,0x1822fc2083f,0x9f903,0x9f91b,0x820fc1e839,0x1821041f83d,0x1821041f839,0x1821041f821,0x820f41c831,0x1821041e839,0x1821041e831,0x500600410780e018020,0x5006004107c0e018020,0x5006004107c0f018020,0x5006004107c0f01c020,0x5006004107c0f01c030,0x5002083e0780e018020,0xa0911,0xa0919,0xa0929,0x13424845,0x19424845,0x12422805,0x19426845,0x13422805,0x19231424845,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0x28c3183305609011c21006,0x28c3183304e09011c21006,0xa3903,0x1921a424847,0x290320340580a012422008,0x290320340580a012423008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xa4905,0xa4911,0xa4919,0xa4929,0xa492d,0xa492f,0xa4941,0xb613c2684b,0xd613c2684b,0x2943283505a09812c2100a,0xa5903,0xda13425845,0xda1742684b,0xda1342580d,0xda1742680d,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0x2981b02e05009a1282200c,0xa6911,0xa6919,0xa6935,0xa6941,0xa6949,0xbe13c25847,0xde13c25847,0x9e12c2380f,0xbe13c2580f,0xde13c2580f,0xde17c27847,0xbe13c2380f,0xde13c2380f,0xde17c2780f,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3383705009e1282300e,0x29c3382f05009e1282300e,0x29c3383705e0a013c25046,0xa7911,0xa7919,0xa7929,0xa792f,0xa7941,0xa7949,0xa794d,0xa213c26811,0xa213c24811,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0x16c2b853,0x1cc2b853,0x2a43483905a0ac14c21012,0xa991b,0x1d42e853,0x1d429845,0x14c22815,0x1d429815,0x3543a853,0x1d42e845,0x17422815,0x1d42e815,0x1d422815,0x35422815,0x3543a815,0x5506a0740b816022014,0x5506a0740b014822014,0x5506a0740b816029014,0x5506a05c0b014822014,0x5506a0740b816029044,0x5503a05c0b014822014,0x1842e859,0xaa905,0xaa919,0xaa949,0xaa94d,0xaa94f,0xbe15c23817,0x1ae17c2b847,0xee17c2b817,0xee15c23817,0x2ac3583b05e0b015c23016,0x2ac3583b0580ae14823016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0x2ac3583b05e0b015c29046,0xf21dc2c857,0xab919,0xab92f,0x1842c857,0x1642b849,0x1e42c857,0x1642b819,0x3642c857,0xc21642b819,0xb215c24819,0xf21642b819,0x1842c849,0x1e430859,0x1842c819,0x36430859,0x1e42c849,0x16424819,0x3642c849,0x1e42c819,0x3643c859,0x3642c819,0xc216424819,0x1b21842c819,0x1f23643c859,0xf617c2d81b,0x1842e85b,0x1742d84d,0x1f42e85b,0x1842e84d,0x1f43085d,0x1842e81d,0x3743085d,0xfa1842e84d,0x1f42e84d,0x1742681d,0x3742e84d,0x3743e85d,0xc217c2d857,0xc217c2d84f,0xc217c2b84f,0xc217c2b81f,0x1be1842f857,0xc217c2781f,0x1be1842f84f,0xbe16c2b84f,0x1be17c2b84f,0x1c237c3085f,0x1c21842f85d,0x1c21842e821,0x580700610b816028020,0x580700610bc16028020,0x580700610bc17028020,0x580700610bc1702c020,0x2c03803085e0b816028020,0x580700610bc1702c050,0x5803085e0b816028020,0xb0911,0xb0919,0xb0929,0xb092d,0xb092f,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0955,0xb0957,0x2c41c8350660c818c21022,0xb1903,0xb190d,0xb191b,0xb193d,0xb193f,0xb1953,0xda1a432863,0xd219431845,0xda19431825,0xde1a433863,0xd219c31847,0xee1bc33863,0xde19c31847,0xee19c31847,0xee19c31827,0xf21c434867,0xe21a433849,0xf21a433849,0xf21a433829,0xf21c434865,0xe21a432849,0xe21a432829,0xf21a432849,0xf21a432829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x2d03a03c0690cc19024028,0x2d03a03c0700d219832028,0x1e23a438869,0x1f23a43c869,0xb4903,0xb491b,0xb4963,0xde1b435863,0xf61b435863,0xf61bc35863,0xde1ac3182b,0xf61ac3182b,0xd618c2582b,0x2d43a83d06e0d81ac2502a,0xe21b43584d,0xe21b43582d,0xfa1b43584d,0xfa1b43582d,0xda1ac2682d,0xfa1c436865,0xe21b43284d,0xe21b43282d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0x2d83b03e06d0d41902602c,0xb6903,0xe21bc3584f,0xe21bc3384f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0x1e23bc3886f,0xe21bc36869,0x1e21c437869,0x1e21c436869,0x1e21c434851,0x5c0780710d81a028030,0x5c0780710dc1a028030,0x5c0780710dc1b028030,0x2e03c03886e0d81a028030,0x5c0780710dc1b034030,0x5c0780710dc1b034050,0x5c03886e0d81a028030,0xb8911,0xb8919,0xb8929,0xb892d,0xb892f,0xb8941,0xb8949,0xb894d,0xb894f,0xb8955,0xb8957,0xb8961,0xb896b,0xf61dc39863,0xee1cc31833,0xf61cc31853,0x1e43a873,0x1f43a873,0xfa1d439835,0x1d439835,0x1f43c875,0x1e43a865,0x1e43a835,0x3d43c875,0x1f43a865,0x1f43a835,0x3d43e875,0x1f23d43c875,0xf21dc39857,0xf21dc39837,0xf21dc33857,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xee1cc2b837,0x1ee1dc2b837,0x5d87b0770e41982b036,0xbb925,0x1f21e43a869,0x1f21e434839,0x5e07c0790e81a02c038,0x5e07c0790ec1a02c038,0x2f03e03c8760e81a02c038,0x5e07c0790ec1d02c038,0x5e07c0790ec1d034038,0x5e07c0790ec1d034058,0x5e03c8760e81a02c038,0xbc911,0xbc919,0xbc929,0xbc92d,0xbc92f,0xbc935,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc955,0xbc957,0xbc961,0xbc971,0xfa1ec3985b,0x1f61f43d873,0xfa1ec3585b,0x1f61f43d85b,0x1f61f43d83b,0x1fa1f43683d,0x5f07e07d0e81b02e03c,0x2f83f03e87a0e81b02e03c,0x5f07e07d0f41b02e03c,0x5f07e07d0f41d02e03c,0x5f07e07d0f41d03603c,0x5f07e07d0f41d03605c,0xbe907,0xbe911,0xbe919,0xbe929,0xbe92d,0xbe92f,0xbe935,0xbe941,0xbe949,0xbe94d,0xbe94f,0xbe961,0xbe971,0xbe979,0x21441803,0x21c41803,0x1922a448889,0x15a2744888d,0x19a2744888d,0x19a2b44888d,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x6a0b412a24842014,0x6a09c12a24842014,0x1ea3545a895,0x1ae2dc4f897,0x1ae27c4b817,0x1ae2dc4b817,0x6b0b612e24843016,0x6b09e12e24843016,0x5b09e12e24843016,0x13e2744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x3685d09e13826c4908a,0x1ba2744d895,0x17a2744d88d,0x1ba2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x1822844f891,0x1c22844f891,0x1822844e891,0x1c22844e891,0x1c230450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x390560a814a28842024,0x1722d4548a5,0x17a2d4568a5,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x1d22a4538a5,0x15229c52829,0x1d22c454829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a0580a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1f23a45c8a9,0x1762bc568ab,0x3a85d0ae1562884502a,0x17a2b4558a5,0x1da2b4558a5,0x1da2f4568ab,0x1da2c45682d,0x17a2b45282d,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x17e2bc558a7,0x1de2bc558a7,0x1de2fc578a7,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1622bc56891,0x1622bc54891,0x1822c457891,0x1e22c457891,0x1622b454891,0x1822c456891,0x1e22c456891,0x1822c454891,0x1e22c454891,0x1e230458891,0x1762dc5a8b3,0x3c85d0b616628849032,0x3c85d0b416628849032,0x1722dc5a8b3,0x1ea2f45a8b3,0x1ea2f45a8a5,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x1f23d45c8b5,0x1722dc4b837,0x1ee2e45b837,0x17e2dc598a7,0x16e2cc53897,0x17e2dc4b837,0x1ee2fc5b837,0x3d85f0b71642984b036,0x3d85f0b816e2984b036,0x3d85f0b816e2c84b036,0x3d85f0b816e2c853036,0x1822fc5c8b7,0x1822e45b8b5,0x1722dc5a8a9,0x1f22e45b8b5,0x1822e45b8a9,0x1f23045c8b7,0x1822e45b839,0x1f22e45b8a9,0x1822e45a8a9,0x1f23045c8b5,0x1822e45a839,0x1f22e45a8a9,0x1f23045c8a9,0x1822e454839,0x1f23045c839,0x1f22e454839,0x7c0c01722d854038,0x7c0b916c2d054038,0x7c0c01722d85a038,0x17e2f45d89b,0x17a2ec5589b,0x1f62f45d89b,0x17e2ec5589b,0x1762cc5589b,0x1f62ec5989b,0x1f62ec5589b,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1822f45d83d,0x1fa2f45d8ad,0x1fa2f45d83d,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa3045e83d,0x1fa2f45a8ad,0x1fa2f45a83d,0x1fa2f45683d,0x3f05e8ba1682b04e03c,0x2023f4608bd,0x1fe3045f8bb,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1fe3045f8af,0x1fe3045f89f,0x1fe3045f83f,0x1fe2fc5d8b7,0x1fe2fc5d8af,0x1fe2fc5d83f,0x1fe2fc5b8af,0x1fe2fc5b83f,0x1fe2fc5789f,0x1fe2fc5783f,0x1fe2fc4f83f,0x2023fc608bf,0x1822fc5e841,0x1822fc50841,0x1822f45c841,0x1822f458841,0x1822f450841,0x1822e458841,0x1822e450841,0x2023045c841,0x20230458841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1b234464849,0x1d234464849,0x1d236464849,0x1b232444849,0x3a06c0d019231844048,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1c2364688c9,0x1f23a46c8c9,0x1b633c668cb,0x3b06e0d019a3104604c,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x1fa3b46e8cd,0x1de3446784f,0x3b86f0cf1943184704e,0x3b86f0d019e3184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x1fe3bc6f8cf,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1e234467891,0x1a233464891,0x1c234466891,0x1e234466891,0x1c234464891,0x1e234464891,0x1e238468891,0x1b635c6a8d3,0x3746c8d5,0x3d46c8d5,0x3d46e8d5,0x1c23746c8d5,0x1f23d46c8d5,0x1ee3646b897,0x1b235c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x1c237c6c8d7,0x1f23dc6c8d7,0x1fe3dc6f8d7,0x1c23646b8d5,0x1b235c6a8c9,0x1f23646b8d5,0x1c23646b8c9,0x1f23846c8d7,0x1f23646b8c9,0x1f23646b859,0x1c23646a8c9,0x1f23846c8d5,0x1f23646a8c9,0x1f23846c8c9,0x1c236464859,0x1f23846c859,0x1f236464859,0x7c0e01b235064058,0x7c0e01b23586a058,0x700d91ac35064058,0x1be3746d89b,0x1ba36c6589b,0x1f63746d89b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8cd,0x1fa3846e8db,0x1ba36c6a8cd,0x1fa3746d8d5,0x1fa3746d8cd,0x1fa3846e8d5,0x1c23746a89d,0x1fa3846e8cd,0x1c23746689d,0x1c23746685d,0x1fa3846e89d,0x1fa3846e85d,0x1fa3746a89d,0x1fa3746689d,0x3f0700dd1a83304e05c,0x3f06e8da1a83304e05c,0x3f0700dd1b43504e05c,0x3806e8da1a83304e05c,0x3f0700dd1b43506605c,0x1fe3846f8db,0x1fe3846f8d7,0x1fe3846f8cf,0x1fe3846f89f,0x1fe3846f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x1c237c6e8d9,0x1c237c6e861,0x1c237c6c8a1,0x1c237c6c861,0x1c23746c8d1,0x1c23746c861,0x1c237468861,0x2023846c8d1,0x1c236468861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1de39c718a7,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x3e0748e61c832054068,0x3c0748e61c832054068,0x3e0780e91cc39054068,0x3e0780e91cc39064068,0x1da3ac718ab,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1e23b45686d,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0x3f0768ea1c83305606c,0x3c0768ea1c83305606c,0x3f0780ed1d43905606c,0x3f0780ed1d43906606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1fe3bc678af,0x1fe3bc6786f,0x1fe3bc5786f,0x3f8778ea1cc3385706e,0x3c0778ea1cc3385706e,0x2023fc788ef,0x1e23bc768e9,0x1e23bc76871,0x1e23bc74871,0x1e23bc68871,0x1e23b474871,0x1e23b468871,0x1e23a468871,0x2023c468871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a068070,0x400788ee1d83a0680b0,0x1ea3cc718b3,0x1fa3e47a8d5,0x1fa3e47a8b5,0x1fa3e47a875,0x1f23d46a8b5,0x1f23d45a875,0x1fa3d46a8b5,0x1fa3d45a875,0x3f07a8f21c83505a074,0x3e07a8f21c83505a074,0x3f07c0f51e43906a074,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1fe3dc5b877,0x3f87b8f21cc3585b076,0x3e07b8f21cc3585b076,0x1f23dc748d9,0x1f23dc748b9,0x1f23dc6c879,0x1f23d474879,0x1f23d46c8b9,0x1f23d46c879,0x2023e46c879,0x1f23a46c8b9,0x1f23a46c879,0x1f23a45c879,0x1f23645c879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fe3f47d87b,0x3f07d8f21d43685d07a,0x2023fc7e8fb,0x1fa3ec7a87d,0x1fa3ec768bd,0x1fa3ec6e8bd,0x1fa3d46e8bd,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3b46e8bd,0x1fa3745e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x1fe3ec7b8df,0x1fe3ec7b8bf,0x1fe3ec778df,0x1fe3ec778bf,0x1fe3ec6f8bf,0x1fe3dc778df,0x1fe3dc778bf,0x1fe3dc6f8bf,0x1fe3bc6f8bf,0x7f8fa1ec3b86f0be,0x800ff1ec3b86f0be,0x800ff1f43b86f0be,0x800ff1f43d86f0be,0x800ff1f43d8770be,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7e8c1,0x2023fc7c8f1,0x2023fc7c8e1,0x2023fc7c8c1,0x2023fc788e1,0x2023fc788c1,0x2023fc708c1,0x2023f47c8f1,0x2023f47c8c1,0x2023f4788e1,0x2023f4788c1,0x2023f4708c1,0x2023e4788c1,0x2023e4708c1,0x2023c4708c1,0x708c112a18420815,0x608ab12e10415817,0x7c8c912e1e424817,0x7c8a914a1e414825,0x608ab14e10415827,0x708c114e18420827,0xf11aa29c38827,0x7c8bd1521e41e829,0x7c8bf1521e41f829,0x648c115212420829,0x668c115213420829,0xd51822a420829,0x708c115218420829,0x7a8c11521d420829,0x7c8c11521e420829,0x788c91521c424829,0x7e8f91521f43c829,0x608b31561041982b,0x788c11561c42082b,0x7d8c11561ec2082b,0x7c8c91561e42482b,0x708c115a1842082d,0x7c8e117a1e43083d,0x668c918213424841,0xd519230424841,0x6e8c918217424841,0x708c918218424841,0x788c91821c424841,0x7c8c91821e424841,0x7e8c91821f424841,0x708cd18218426841,0xe11aa30430841,0xf11aa30438841,0x708d71821842b841,0x788d71821c42b841,0x7c8dd1821e42e841,0x708df1821842f841,0x748e11821a430841,0x768e11821b430841,0x778e11821bc30841,0x7b8e11821dc30841,0x7c8e11821e430841,0x7e8e11821f430841,0x7c8ed1821e436841,0x7c8ef1821e437841,0x7a8f11821d438841,0x7b8f11821dc38841,0x7c8f11821e438841,0x7d8f11821ec38841,0x7d8f91821ec3c841,0x7e8f91821f43c841,0xf91aa3243c849,0x788d71921c42b849,0x788e11921c430849,0x7c8e11921e430849,0x7c8f11921e438849,0x7c8f119a1e43884d,0x7c8ed1c21e436861,0x7e8f91c21f43c861,0x7e8f91e21f43c871,0xb,0x8b,0x13,0x93,0x18,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x1682b01a02c,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x5a034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0xfe,0x1ac3202b048,0x1f03203c048,0x1e03303804c,0x82044008,0x155209,0x15f2ab,0x1692bf,0x1732d3,0x17d2e7,0x1872fb,0x88050020,0xc9187a21,0x19c325,0x1a6339,0x1b034d,0x8c058030,0xdd9b0a31,0x1c5377,0x8e05c038,0xe81c5a39,0x1da3a1,0x1e43b5,0x91062044,0xf79e4a45,0x91863046,0x1f93df,0xfd1efa47,0x9286504a,0x1021f9a4b,0x1029faa4b,0x94068050,0x107a04a51,0x108205a51,0x94869052,0x10d20fa53,0x10da10a53,0x9606c058,0x225437,0x112a1aa59,0x22f44b,0x23945f,0x243473,0x24d487,0x25749b,0x2614af,0x26b4c3,0x2754d7,0x27f4eb,0x140100,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x2de5a9,0x2df5ab,0x88851022,0x174adea23,0x1752dfa23,0x2f35d3,0x2f45d5,0x2fd5e7,0x2fe5e9,0x3075fb,0x3085fd,0x31160f,0x312611,0x31b623,0x31c625,0x8e85d03a,0x19331ba3b,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x9686d05a,0x3766d9,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x1c5b80a65,0x1c6381a65,0x99873066,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x208c38d884c95a719244a74ad18ece1e42567c45102212b361678367085e0df42318442959718f4329854295930334018808f034e0292563c35308ea134a562c5cf114a1a523dec7c10b921ef240dc81110361272561c0cf02c207041184ac188422afe0f684d2957b091412c4abb8472095a1c0c38100ca0e120b9c8590a8504860bd8172823f004c090811e8ba31a542e88692957309c41404ab7819a0d4403c8ab587060e2c04c473b81721cea08cc11900d12ace4a4809892d703544a5c16d02ee043a4a4c17502d91f3e03d8530880f101c1c7846302620ff4221470f90ee21d436787d28e0f1c143878706884b1f343e784248fa71f4c212c425083e10744a44425929610944b54ab1834a122c24f4a9d8d261a5431e8a9c955f140c3e585ac8dab1d9c36a4aad88c610fa1d7c3af07452aae1b3837c95531f6c4054aa78ec6150a552c37b073e0bba551c64915431a7c54fc661153b19ac2a14a9b8e7e2a663b18792952f1f7c4004a958ad61642549c42f02912a46349867f0d392a3e22a8440951b192453d4a8b88c60dea544c7c10ffd2a1e3278a7a950b018402e837b0986127a2bfc1050afd2a0e2318440950317142b5859894ff19a42dd4a7d88ae10fa2bfc57f129922be2e788af0d2529ee2b088b10d2529e6324869294ef17343d7859294eb192434f4a738cce1a52538c5cd0f4e164a537c367054929b62e687ab0b2529ae44c87928b0316044a84a6983f2134a533c6450d25299640287ed0ffd298e3b587908fb320043ec880494c30374016810e94bf03540954a5d804e03dc0884a5b81ea044252bc8a314a71d943c847a38f460e8a4e5c7250f1d1ce639c8a5c8f371e6c52949c993962722406c7a70f5204423dec3d707ca1ffa29ec0930a791e8e1d280128f43257c31b86330882110c1ea8415082e10644aa879f92ae251c36f879d8a061b223cdca5714b61ce652f8a6114ca298a005c80d00151cde3de800a8e6b1e8c005400980161e84004473380161e7c00446f180161e7400446ef80161e6c00440078e72001a376c737000d1bae39a80068dd31ccc003400f8de2003a373c6ef001d1b96376800e8dc71bac00746e18dd2003a36fc6e7001d1aa6372800e8d4f1b8c00746a58dc2003a351c6df001d000e00586a900051a8600586a7000518de00586a5000518d600586a3000518ce00586a1000518c631b80068c5f18d4003462d8c66001a315c631000d175631780068ba718b400345d18c56001a2e7c5d5001d17362e9800e8b97174400745c98b9e003a2e3c5cd001d17162e5800e8b87172400745698b8e003a2b3c5c5001d15962e1800e8ac7000c2b4800a8ac3159c007455f8aca003a2adc563001d15662b0800e8aaf157c00745558ab6001a2a8c559000d153e2ab80068a9b1554003454b8aa2001a2a4c54f000d151e2a680068a8b152c00345438a92001a002c0070a8e00122a0c0070a8a0012296c0070a860012295c0070a820012294c52d001d0036007852b0019149e00785290019149600785270019148e00785250019148600785230019147e007852100191476007851f0019146e007851d00191466007851b0019145e00785190019145600785170019144e00785150019144600785130019143e00785110019142e007850f00191426285800e8a0f142400745058a0e003a281c505001d1406281800e89ff140400744fd89fe003a000c00309fa000227dc00309f60002235c46b001111a6234800888cf119c0044401880200221ffc3ff00110ff61fe800887f70fec00443f987f200221fbc3f700110f061e08008877f0efc00443bd877a00221ddc3bb00110ee61dc8008876f0edc00443b5876a00221d9c3b300110ec61d8800887470e8c004434986920012167c2cf00190b36166800c85970b2c00642c985920032163c2c700190b16162800c85870b0c00642c18582003215fc2bf00190af615e800c83bb077400241db83b600120ecc1d90009075e0eb800483ab075400241d383a600120b2c1650019058e0b1800c82c30584006415f82be00320aec15d0019056e0ad800c82b30564006415782ae00320aac1550019054e0a9800c81a70004069800881a300040688008819f033c00640cd819a0032065c0cb00190326064800c818f031c00640c5818a0012061c0c3000903060608004817f02fc00240bd817a001205cc0050172001a05bc005016e001a05ac005016a001a059c0050166001a058c0b1000902be00280af000d02b600280ad000d01c60028071000101be006806f001d01b6006806d001d01ae006806b001d01a6034800c80cf0034033800e80cb0034032800e80c70034031800e80c30034030800e80bf003402f800e80bb003402e800e80b7003402d800e80b3003402c800e80af003402b800e80ab003402a800e80a70034029800e80a30034028800e809f0034027800e809b0134006404b80960032024c049001901160068045001d0106020800c807f00fc006403d807a003201dc03b001900e601c800c806f003401b800e806b00d4006403380660032018c031001900be017800c805b00b4006402b80560032014c0290019009e013800c804b009400640218042000200fc01f0001007600e8000803300640004017802e000200ac001002a000a009c0130001004600080110005) ((.seq (ReplayFast.packedGroup 6 0xf745e7884a97eb110c23183868e0f1a8431a870686f324fc00086f1127a0de25bdc0d516f52f564a9893712662f525b2c7dd16c92fce137828097e31f044a34bef8d4218d4384895a97db108426947078e0e256a5f5c9570f8a161a59bcb5f1016201c3718b3697d32d7c31b8633082e10543fd8be7928e1e744ab4be5840e2ec44b2894d0b8604ca5f1c7dd10012f8649b89330ed22a7c2a1863b0d3d2f7e217894c97bb257c5a9843f00da05940af8a910c9e251a5a9c89b12be24dc49984250d8e161c20d89470c9e21cc42b85c71541161e31b86330b0d1d0e3a1889b0d3d2a7644d8a9c952b2a5449f46cd859e12e426184c506f60e1402e806304b20a7422046c78c6e18cc20a84190b0f255c363851d0d990de607f858686ef257c4b18bdd059e1ccc37786370c6613dc23184d306f20ddc1ac8b5312ae147428187d50d992f7620b8415128e255c2818b4e97b714745a74bd98db625625ebc6e50d4e2f4a596cb2d12b52f3e1ec8bce97ab1d8c3b48a9f171e1a5a52aca550916256a5e9cabd12b12dee0ad810e86d70dac31b863506ce2dea5e8c9610f5a2f3e1ea8b628eab1ffc28e85ac8e8724dc49987430eaa2a7a5e6c9590c6e18d424988870db52f2e31a863309fa1ec437286bc8bf70d9c2fd4bc98dae25625d6c36717590f7e1ed83df16c52af655e8954978f1a8c365850b0db12f164aa895f0732118c12c843f048a2f0e5ae895897831b9435c4bbf86fa0e8418746d38c6e18d44ac85090fc62bd43694bbd90b221d25ddc85915fd2dee5bd89648fc31f844ac4ba98b9e257c2e5893f17520f7c2b1c56312a920c642b88748bf70dac5da449392b61bc400484930bf622144184bb992b22d6c36e86d6976f254c49b8933153e2eca5dac6370c6a256436d87e50fb61f8c4af894d16ba05642214bb392a624dc49986950d3618e457f4bb1840e25945d7c7dd12992eb6122830e9757091402682a49753172c2e7893f07b6257a5d3c56b127d2e9611a822697471a9c4538ba18ece1e4a5cfc4c508952e76020894696b718dc31a8b5a94cf18545334b618fba04ca3f0c7e116c12e6e322869c973301040954b97848a2e563b389588147032c59c80a29727255431a86330f561b9c35b472392aa1ec43918b6297231f9436d4b8f926e24cc5654b8d92a624dc499869b0d26156c54f4105929a0004378893d020a16125c5c94d1527056454945f98d4218d4381888d0a9b15342fc4b8984e21e8a5c3c95f1002201c371895704fe108c3e189628f8f255c37186370c66102c3e3879d128d2e162c88b838ad6251a075c0e701d52e064b1895f0e661bbc403880116be1b8c3e84b7f8cf219c42a148058dc61f144024b65912e2d9236dc6db0a2a1b4a5bec6370c6a25643b98b7896f725645bcc7db0d521b6a5b0c6370c6a25643548b608f5b25841ec895f07c71eb43d783e296ef1ae44aa4b758dda1dbc4474b7386ce25625b8c3e50b292dbe30a86450d3d2d9e5b3895296db07b40ae822696d722945b4c6690d3d2d9e0ab820704512d963e0880696c718d431986b512a92d8628486d686131a8431a830896bf1f1c211895696bb18dc3198415082e10644ab89470d461e725adc6d912b12d662c9893e8d6b1ad429186ba8bf317e45a84b5792aa18d4319800d0a421ae25aac77712c92d4e1be838706b22d3a5a8c001126e14fa5a7c6370c66255c37086ca969b1b2c4ab4b4b882e10fa5a4c591127d15562aa8542968f146c3644b4586de0d9c3844b438a2e1b2a5a0c0cd0d4218d404d8add01221c1259fc2cf0596257c3d2895486130c243bb8708967b24fc52dc15514b52cee27684d29673113c21f4b37882a255a59ac617129d2cce4a988b70d292cc61968b228f2f13f435c47958f2e149c3ca4a558d4218d4245848f14aa2592597c561116e003c3c8453f812214fa596c6a10c6a208c52ac7650e111ce639c8a5496571a54449888d000e2bfa55dc2c515752ca6014824904b12c9e30e8b2591421a52591c48b011e2bbc24f4b21861a0c2c1524b1f862a0b740504b1d87aa0f6435b45338bd214cc2f54b1b8ab21da43c94b198b06042256ec0cd15b92c5e35387670f2d2c5630d8b1390222142588c45904b106ee0dd8b0f88f212721fbc43f07ee1102584c8ab16111cde2d685b30e6e1f5a586c45b08b209fc02b825696170b3420a823906b6134c27784f704ae017c21f4b098c9e1a4a583c4ff0c9a154a05dc0b10176004a1d4c3a3075202c2582c00f116e2002099c00f11462002096c12d00b604ca581c0210f452c060f380cf09a613d41bd4a57912e1f04401422f8f4e2274400422d845a018c11749698c72191c2a148b18b8e22c44a1c64f0d3d25060078a568adb122c4a8866712c9158e00685210ac5039e2b680e7128d15ce28e85170ac718cc31a86b687cb158c4a3894f01ce15ca1f1c3e512820f8c4a143e587ca0f9c4b44aff8aae156c2a14afd819a0ccc57dc07901312be612282a495ef099c12c4a8f952610bc5474af58ef61d9c1be4af388ea1272578c823105a127a577c4ad0135094e129801295db1cf43a68a9e94a71c5c5294aeb893a2ba6262843e95cf01340a44ae582222b8e257849c95c30cbc55d4adf84ae0a4413f4add86522b6e047809a952701345494ad98582023c1b3809b07160df256bc7a515ab) (ReplayFast.packedGroup 6 0x25844ae8bfb07b624fc30e856112c61bbc0048bf7109a2ff437c848112a22074643869f0cd2221c08287910a46164a643c93f12ba158449b89330bc2164429187910dd21da44b44bfb92aa1c945b14737806624e235dcbc112c60d844ae856112c2257c0b286350c661cdc49f8bfb0e4a1b943cf86bb165a1e4449c82cd06421ba43b480cb037e10fc27b844f08a2324404d8c93011e1a7c307895097f71cdc49f8bc112ba15844b0896312be0594377800912aa0b345fd833b0dea1c6449c895b019606fc64689510cce20943078c150d3e120440e86451896251c04984171672026a5fdc95f12aa0b344ae896102ca2cb464783210c1e18844a88939011e032c643473792ba258439b8bc38e4a2f2a39bc9610c3a2f044b1836112ba15844aa8c8f06761c644ad87370cce2f0c34f473792c21874647895d12a21cdc0d08c8c978707fc340895f12aa0b344b0896302ca2fec60a84f708b2120455e8bc309a5323e4af8955059a2f044ae856112c205944268b2d16162ff441183210d3e25443348bcd129a2af4217845908812f064ae896112be1bbc37886350c661ecc6478037192a24fc3db80350e4a2f0264ac95f12c21ecc64787b112aa00cc49c47b387ba1ecc4aa4c8f92c60d844ae856112c2257c0b286ef0de2323c3db87250dca1e7c59687910dd21da43b38959058610fc27b844f08a23244649869f0c2e188449c894f01960c9457d4c93927e199c3348951129a068459e4c9192c624dc49981ff1921323e4b1836112ba15844b0895f02ca24dc499861d0f6225541668c8f0cce2fec34f84f708b207fc585833b0e321df43c282591576256c122895712b22d6c39e8b5d0a0e32464b484d308fe253a647c95f12c21ec44aa82cd0c3a25742b0816512a21cdc0d08c8d165a2c2c190869f041619a44a680f51272023c64780cb0135323e4a6895f029e113c5498c1e991b257c0b28c8917c3032c49c473792c22f8439b80cb12712f864a881a312711cde4a8861d12ba15844b1895f02ca1bbc6448b2d16161a7c1058669020a322c11881e703da253c4a38a810ad6148c28b87910b5a1ba420c8be10e9a1cda645c9550642257c166826d08ae2e52644c95f12aa0b3419d87191272256c0478c87813609942278b95957a307a585c1ff12be2554166895d0ac2258c0b28b2d06422c2c4a38417087e11645eb8abd172a1e42585c54b12aa25742b0896312be19144a7847f1616255c370873d17c21e42642c7c10b59098e13180689907255c3df8586846708cc0344c8196be31fe3e2827e98fb03ec63dc6770bfd2de631b863512b21d9c5bc4c7996aa2fba63bc50b0dad31d649c81bd038a253c324869a97db145c5a4435986b22fb2639c5f50bd531c627e8b4898df15ac5a44c6d927e1bbc27d85270a461a7c2c88c6b8c9e0f92634c50b16b50abe157806898cf24dc499879316362a9a632c5050ab9318e29387fe98c303344ae4c5f88e2251a04ac95112b614e449d8003126224d404a4c5d82ae253262dc37b12b9316644b87c1189914d64ad882b0d4218d429a87750e05315e293869e94db13f45364b939726255262ac6350c661adc4aa4c538422085610a801298a315f42c18111127d313e2eb85e6989b21643208876973310845cc4c4789fa311a625c6670d3e177c3004c498bae1802623c6350c661eac35e4c458a4e1444621c6370c6a2564620c7db0dad30fe325869a987b06fc49f4c3b92b209144ad45c18b3e17020f4c1e9044d15d60ae81e3044d038649f894f0dde13ec49e80e10ae90fb61f686350c660f541eb8955127e1b9c27e86b69873079c609416b9272073c303860d0132253c49f816302d5025e3338ac4812b004c04b8094986f127461ac4ad013130ce44e882510a105ae307860d12c212740b58c30972713f45c94c31821e24fa617c037006600c45c9893e9823251c49f822b025604bc2b7813f18221662096c13f0259304e609894e985b1b244ab4c2b860e026a614c5710b5914f6000895b127224dc29e4c2792b21d9c36d4c25957a2e52611c9550f4a2d8a610c649129d307e4ac895f0c6e18d42208b9112c930760de849c983715ac2d64c19891230625c8c7671721306624287a2982f145c2d64c158c1e20944508850982707b40f889470ad6178a608c57d129911c62b586450bc501d64b1893912ba03341bd838b09ea24ec0018931126a06d40f38b010132026c26b847100ea022c1fd87a2981f15ac32b85e29817254c303806d02c6057c0ac893f128e25342be8663181530363cf895498171914540851f0d390e9e02183a707451e7e31b8633082a106420b879e868725741a1803312be05941678441087e18dc31984150832105c5ae895712ca251c4ac85030d9210c42178515001a25346048675127e16ec0df87978b0604422c4c95f17a21bbc37886350c6625545b186e50f2e1ee207dc94d127e0004378893d01f61622604c95d12be0594067837b08c61104218842f12ca301e4a68bf98cea2fe2602c431085e25342cf85bc9807257c03685c7087e105c4a34c01904a213a5ffc8a114e52f4e4af89630d8e1ccc37786370c66255c2c387d50a061b2c36f86a317a52ff644f882510992fee4af86370c6610fc2208419082a105c5ae8957128e256428185c5086210bc364894d0a2a2fe62be85ba97ef))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x2f605186bb12c2258c0908c9500ae257c36382cf12c20594596831f017a10fc4818bfb006624e205ec56106a6033c22d8463190e02f41c341218d76257c4b180a30d8e0b3c1a980cf12c2059409087290e4a1c643c1878d127225544ad837712060f6c49f861d0992110c2fd8bb5120e0e1c217824507160e641d0894d04b619a458f888d011e20944a844c9927e255449c80cf0c6e18d4227846308aa11641c3836712b21b4c5ad86db129a143c027850b120e164c5a788c30472052412d821d18550dde4aa895f12c61b1c0b2843f08b22aec5e941218ac2257c4b180a30d8e1aec1678353019e25840b28b2d063e23ec086890307be2fec49f861d17ee2ff4426848112a2048422185fb070e13d426981ff0d3e19a45ef8bcc82431aec47d831f0ac2028c4af82cf12c60d4c067846306ee0e1c0ff8367179a1a7a086c31f0ac2257c16780cf02ca10fc2318459070e2f5c05ec9010f31028e4b186bb06a625844af80a3017a00dc08687b302421bd429684c90e6f255436f8c548a5b1d642968760899302f4019893882431ecc5b180331271043605e80a312be1aec167896306a6033c4b0816512761ccc0018931126a002408686f5066a0dec1cb839307320e84231843f08820fdc5ae879f082e103c5f3895912aa251c28a842d085e10c45948035005e253409080130cd220d41d28c0511260e8c37684c910b904364af82cf06a6033c0b2830708c610fc3cf8955006624e205ec0a312be1aec167896306a6033c4b08737066a0dec23180bd0f661e2408688e38a3e149c62a410d92be1aec167896306a6033c0518737066a0dec23180bd02ca1e244aa879f08860edc4b0871b12b624e43d9838b021a24fc1e781bf00ea2b7404d894f12a2024c30b882518963052086c95f0d76028c39b89630f1225543cf82cf06a6033c19a837b08c6059422188e312c21c6c4ad8939017a1ecc1c5861d159a1a7c086866715ba25423c4c95f12c21aec167896306a6033c0518737066a0dec23180bd0f660e841c983970dea05941ed893f0c3a04842218acd0ab61a0c3ae86e90dda1e245da412192c224fc30e8335019e258c0b286ef00122d745f3841912b2148c4a78b4908fe079c073881d182a21444a8870d104e06644ad8bad024208c2566c93f12be0b3c4b18353019e0cd41bd846302ca18dc31a844311c61a7c333866912a22534082842f0866164c4ac85230a1e1b5a471c2cf12c60d4c067833506f6118c37a86810a961d7437486ed176a1e26218888e8e6f028c4af86bb059e258c1a980cf12c21bbc004830709ea0e2c23180bd0f660f7c5b1893f0c3a2fdc42686f909022094411881d12a2256c20c84d304462b7449c44198832105c5f389470a3a191460d453b92b6258c1a980cf12be059426981ff0d3e19a45e68acd129902f64af86bb059e258c0b280bd06ff303421f430798b60dfc18f895b104631e205ec0a312be1aec167896306a6033c4b0816512761ccc0018931126a0024197837b0732118c21f844107ee2d743cf8417081e2f9c4ac8bc504ae251c28a8b29085a10bc218895b047a253441180130cd2224c1d28c0516ea217426483a281471aec3c38789014600dc39b8b7681471aec4b08787165a23ec18f895f12c61e245f38561059e0d4c06781650146240c1ef893f0c3a21345fe8951017a1a7c3348bcd129a0d9c2178bf4817b258435d80a312061e1c4af83df11ee2cb447d831f0f121dfc2b082cf0a75028e35d89610f0e2cb418f895f12c61e245f3877f0ac20b3c1a980cf02ca24ec39986ef000624c449a8937126618dc319843f09ee118c2268459070e0d9c4ac8b5b0a1e013c285850700d22ddc47682591576095c126830712ae08f43a6873d0d92004c54f8c910faa011c34f88e30086188405e80a312712dde31a863316ed1aee4b0896312be25742b086bb1746256464b87b317f632640198938993325844b1895d0ac21aec5d18959192e257c3d98bfb07b624fc30e82c30d8e059464c87290e4a1c8438c893912b6032c64e869f0cce19a44a8894d193f068c047842f0136113c2214c9d92ba15845d1895912c22fec4ad82451272032c4b186ef001224dc49981ff193a1e4c58d876b0ec625a44a781b508fe01e440e8099182a214418d8951104e023c1874c9d92c614745a7835b0472096c277829109a6321c23f8041129e326e32289469933258430e895d17f615845d1895912c62cb43c787951796213412283210a3a1da43b18887169e1a7c1ad8239192213bc12d4c9792be0b0c363895d02ca10fc22d845918ca015c643878f192b1c94647c93900662552643c51d0dca1b845a7895506b608e413f4c6592ba2f0439487250e322af44ad4bc192ba2cb43c786e517ae0c844aa46bb92ba15844b0896312be05945e08bfb059a1cdc35d83db127e1874643833b0dea1c643be87851272256c0658be70a761a7c333866912a2253408281a3011e164c04d850f089e2d6c21784428a77257c4b18be712c224fc30e836102ca1bbc004868103fe14ec4128c150902207426985e109ee1644221850f16b610c4446453b83fe1a0400089390196256c4b1836112be059449b893312a2068c047853b013608d4271844f0462134c2218207041211fc4a6894f0fce223c3768c6512d12f9e31b86330832105420b8be6990f) (ReplayFast.packedGroup 6 0xe8e1fa83a287570eb41d142d787560e8a058c3f30161085e16b80b0808f085c0584043808e010a079c0f30085004e214801287e30fc4009427584ea004a100c2010025042e085801281e303c40094047808e004a201c465080501a6226806887130e240344289851201a2255c4ab00d102ae055806884c31384034402389be008a00dc261003504d609a801a85fb0bf400d40a98152006a4b9c973135125c64b889a892e725cc4d1497192e2268a4b7c96f133925b64b6899c92df25bc4cb491b9236264a488c911131523ee47d898492ef25dc4d7479b8f3625ea207c40f13c520d641a89e2881f103c4ec46fd8dfa2762380c70113b11ce639c8a588ec31d8452649b5936a29323b0c761148d230e4618a46936b26d452347618ec22902461c8c3148126ce4d98a40931326244fc4987930e27e24c1c98313d926064c089ec932b265450949919322284a4d6c9ad146926d65288a489367290c51e49b1947228ca4d6ca3b146126ae51b8a30934f28bc51549a5945a28a24d0ca271445267e5128a209337287c50d4999943a28624caca171421264650a8a0e931f282c503498d941228124c4ca0113f9261e4ff89fa930727dc4f9498193ea27c24bfc9f513dd20d64f489e48dfb1bf441a47018dfa1c024bec9c3138125e64df89bc8f4326ec3d04977936a26ca4bac9b5136125ce4d689a692e326ac4d2496f9342266a4b6c99f1331246e4ca89909223263c4c648fb9312261a471c98313011e6e4bf897c8f131e244ba441992e610623b0c79b0ec1230e527876194962912207c9eb13ce103a37ec9df13b5103e37e8761081d20d64e9840e8d771aec4e247a1937226da3c4c97912ed10664b884188ec3275c4e8470193aa274237ec9e113b91aee4e489c6883325bc4b6440f939e27321ecc89915350e962e78b6a86ef15845d140bd8d4e2e8203ac96312be059403a8475017a033c1a98331059e041448586bb06f600dc27a84c308c60ddc4aa879f1602134c21f894f03da0f641eb8617152a251a1bbc96312be05943d084751276000c4988935006a00a401783d5127e004c21f83f708320e945ae840f129e25640db81e7085a12a426c8467074504164af82cf0662258c1a980cf08ea0594082837b09ea130c231837712aa1e7c58084d3087e253c0f687ad07ae251c49f861509fa31ba1bbc96308ea257c1ea8377093a2d745f381a50382256428a8951181224fa35dc95f017a0b3c03a833112c60d4c067847502ca242c1bd84f50716118c35d89550f3e2c04269843f129e088c0f68bcf07ae185c4a3883f127e11c449c807b01311aee03a896312be059405e82cf06a6033c198890b06f6118c3d089110e6600241ea88f1087e2f143638b5d082e2f9c4ad8959128e1454411842f129a19a46028b751126246c42e40bd80ea257408280bd0baa24fc35d86bf9786255235dc07512ba041405e803312711756018893889932a0449f41058392257c4b181210c6a18cc1bb89550b121afc08283ef87ae2c7427e893e820b257c4b1812103920ddc2c4895512720714393847502ca18dc31a8105093a0b0c26289591722111a1bbc475066e0b341ea81048393257c4b181210e661bbc1ad836112ae2d3c2c385030fa9048620a8be70dc2255a082c165087e13dc26284d30446127205ec95d0ac2258c03a847512be0594082895517f61c94372879f108e0fbc596878f0f220c8c47f86e90ed21d9c4ac82c3087e13dc2628c91017a1a7a082c07512ba15844b1847512be05943998009066e0b341ea88f1020a212441c871912b60ddc051877d017a224434f86ed1236175442e410580ea23c44af83d5059a0cdc4ae896308ea059459680a3020a183c0e4895114aa12a2082c96312be01d423a833707aa25745968165059a23c405180bd06ee1584585869e817b199c2b68951034a12a2051c4b9098a2e5203ac96312be05944b086bb019e0d4c16780a30d8e02f4090833506f6118c21f87b300ea00dc0828c550a4e24e401884c8820b01d4019893880eb257c4b086bb059e258c05186c702ca0d4c06780bd02420cd41bd8463087e1ecc1c584f500ea255438d893912b61d644a886670c1e305424084d303fe238c34f407592be1aec167896301461b1c0b28353019e02f4090833506f6118c21f8443076e25843d984f50dde00241e683db127e1874082851f169201d44ad87150e1a214424084d3103a07b45c140759272258c1a980cf06f60e2c27a89610eb201d44a8894f182a15ac2408abf128d04164b0895f0d760b3c4b180a30d8e05941a980cf017a048419a837b08c610fc1ed893f0c3a0f3422183b70f6613d43778009099213f437e895b0e2a1c34428848109a620740ff81ed0d3e251c33386690ad6254408285968dfb24e44b18353019e0cd41bd838b12c201d44a7875912a2209460a8c4b0dfa1c04398475983462b72264c961127e18744af86bb059e258c05186c702ca0d4c06780bd02420cd41bd8463087e1ecc1c784f50b262d2426486d38d3e14ee33386690a5b04144a844c992be258c36381650e661bbc0ff84d308fe253c2bd856f128e1f5409580410b0d048605e895f12c6028c36386bb059e0d4c067896102ca0c1c27a8463087e1ecc1ef8b63127e0cbc30e8bf7109a120441288231602134c4a8894f03da14ec4a3851f18dd))) ((.seq (ReplayFast.packedGroup 6 0x251c2e0894c824b258403a889b12be24dc49982cd0d220cbc067845f110e0eb409286c70b0e106c1a88239128e316c327838b10e221cc4cb880f1026204442c8857154a253c57f808300fa2c1c5a94125910e117c34880cf065e257c166896100ea226c0b286370c6a0d5c62d838b132e1a243b8842907b614bc49f86f50d3e14ec092859312b2148c28786d911121b5a37ac3db127e10a437784fb0c92193c37a83e518e1049649f83910716033c33686690a7625342cb804d02960e2449c812510de219e4a387798ad6253a37ac42912c2226c4338bf70dea2142344c3ad113624dc49985270d122f9c49c886f129e204443b88590dda2bfa3b8c95f059a117c348832f019e0d5c62d846302ca11044b0838b132e0e641c68075113624dc49986370c6a26744ac87e50db61dc43bc8b8f0d3e324c54f875712ae2b8446586d2933b257c166845f0d220cbc067835718b6118c0b2844112c20e2c4cb8399071a01d444d842f0862253433488b90d3e1b4c4658984932f07444bd49858c92193c4a7894703662dea369c961127e1ec436948b9926e24cc55d8abd12ae256c3ab874510462234449877502e5221e22f8691019e0cbc4af82cd12c201d444d81650c6e18d445c82e508520f6c49f861d120e110c36985110a3e149c2c9888712b21f9436b48879272155c34180cf113624dc49986a10c6a10bc218894d0afa25440d18b5115b2256c411870311261dbc5dd46d392c224fc30e889b0c6e18d44c28959110e1f9436d84fd0ee21de42c98b8f0da5261649f861d019e226c37784fb085e10c44a686690d3e1924327894f07ca165c2be8951127206644378ad90716256c1be8777121b208c446488792c224fc30e889b0c6e18d44ac87e50db61dc43bc8773171e1a7c4438851109a203c3984907819e2584227846318b60df41a888f706ce256c4118b15120b253c437893885cb0cbc4af82cd0d4218d421f844f08c6116462d837d06a223dc1b7836d05ca0d9c4ad88230e361c22172c6a10c6a095c11e82e516522af44ad88230e0624e40508091012923de4ab86370c6a18cc4ac8af5178d22e622f8691019e0cbc4af82cd12c201d444d816506ae316c1c58463087e10a41ed893f127221bc4a78811162a305441189510eb2256a437c1b515f914be4b083db127e1874214889b0dde13ec29784fd0b262d2429d869f0e871924635452f92c20f6c49f861d0852226c297842f08622534334869f10ca219c4498bf70deb208c37a87308a5f258449f861d113618dc31a89590fca1b6c37487790ee62e3c34f8743110e1cc4426445f8d22258403a889b12be13ec49b8561121a23dc43783db127e187422f890510d2106c4a3864f1162262c5a9887101662c1c40888b90a5d117e4b0895f0d2221bc1ed893f0c3a10a42b082cd00ea226c0b286ef09f6261422f8443120e1604217894d0cd222c434f89470c92265c1f28bed169d265e47680cf065e0d4411c88f5053a096c1488881808209fa14ec295053a0a141cd83868b0318dc31a8c2688bf258449f861d11ee0cbc44d86ef09f6113c22f8581102620444a7888112ae21a45a787cb0a2e264e1f28b4891030cbc1a8823905de01e449c486f8ac223b4197895f059a01d444d816511021164437843f0c9e24144a3841b10d1220619786370c662aec4ab86e10e961b2c28588810f061c645ad8abd12b522065968c250f311a464af82cd12c201d444d84fb126e25742b0869111e610a41ed893f0c3a22044c287b30d02198433486670a5a164c29185170f261e3c6338939110e1c840598b150aa601ec2974881927e25742b0889b075a21a420d89470c9e22c43348667131614b443985931102148c3c9498592c211342b0889b130a262c145869f10ce16024c5c93712661cfc3a88a9e930b158449b89330e7e1d4c3a5875112ae2a7c11c88b104fe01044a3497b8c2e24e457d894e91e72574226856112be0b3403a889b02ca04141d68869083608e44a3864f10de097c12b87250dca2cb45cb879090df158403a889b12be059413284590882307c217894d0cd21a7c0e886171272253c435c0cb15f521a64ab874b0b0d04164ae844d0ac2257c166889b020a10fc39286e508b22cb45e087910e961d9c4ab89590f5308e4122825e8d2325844ae844d12be0b3403a816511e60484082842907b624fc30e86910e3224e44ad80cb0f520ddc4ac87b30cd2199c4a68c9f12a11ece4ae856111361a7c31e86530c9231b463347a98ac2226c49b89330e7e21bc3a88aa08d23158444d884b109a21ac434869f110e1e522c0c961182a212c4a887191272256c2bfc0cb09bf023c0d1809a820b2574226856112be0b3444d843f08b22aec4ab874b18ca0ddc4ac407580ea1a4445088a712c204144ae407592be258c0b287330dde18dc3198075001a146c2e38ba917ce251c3ea81ed0ae6137c23a84d309ee10fc1648c2c89bf258c03a85730b9624fc4b084e1006a137a2b9c51b001a18dc319835b06c22d32270c9550ac61b045ab44df92c2258c03a85c7128e07b42e5893f0ad225344af800d17ce1a2c5d486ef0de20b3460184f708a2134c240846512a2209460a884f0d5e1eda232c1a114b511363948321165910a63d987ac86f30de44a844258ae625521fac93f07e715fc2c043e38f520f8a1d6c7c30849) (ReplayFast.packedGroup 6 0x31d45a68903927225744af82cd066e0f5449d8003126224d41a8823918b60e2c261839908c6026404d849f093a097c22083f700ee0eec23b846d1605234646a816b12ba033c4af82cd024a0cdc1ea810d00ea059437786f111a2161c44383ad087e1314231837d120223dc1b7895b11fe1a143dd86af17de2bc441581a512a123fe4ab86370c66148c5a148d182d62574067895f059a049419b83d5021a01d40b2835118b6130c23188d1087d23560b5895d019e257c1668125066e0f5408680751136059449d8003126224d41ab8c5b0716130c1cc8463087e11041fb88d50d0624e463a80990136127c24e8077077611dc23682e90f46008412f48d5866e24dc4ae80cf059a0d5c62d84c307aa226c49988d112ae1d5c3a28a9f154631d43d948d1927e257406782cd066e0f5444d891d083613f4435c9470c9e1a7c333853b12a22a040d287b3961e253a0b5c95f059a049419b83d5021a01d40b286370c6605ac06788ed0f66074437a893f11aa2aec12b825912ae21a4370874b075a1b2c21f8045098a118c034849d11ee0a7c17183868deb074430a8939129e11e437a886e8f671bc4377895f024a0f54086816b11da1eec2b082cd066e01d40b2852f06ee114422c8abb169e221c28b868511a21702342c89b0dde13ec49f8593169214ec53a83e486ef158444d895f0882307c5ee842f0ca62da44a6416b8ac2049419b895f07aa043403a889b02ca1ecc0e083770d0a21ac47f890302d6032c49c490392be0b3419b83d512ae21a45a786e1075a140421f8c67098a216424e847508f621d247fc1c10c2a24e44a780cb11e706ec03c8c3490d7257c0b28075024a04343d9837703820cdc1ea889b0e96255c435816b019624e20b5c2390ac2257c166833707aa235455d825f0dca05ac3c887650ece30ea0b5c95f059a0cdc1ea87171272256c1228b31183e254422784c508a205aa46ac2650972099c458c49f037604444a78607127225440c3809a90d7232c30a8abb1272253c132886a86ef15844af82cd07aa226c297837712b2211c34f866d0cd2199c4a6895101ea2a3a423c95f059a0cdc1ea86530c922f744a784c503751ece092833712be0f54086893f0d22074430a8939129e032c3b8c07908f230da37ac4ad09391a4649f856112be0b34092833707aa043403a889b02ca14bc1bb89590c7a19a4333853b129a25442178441098a1a24558859312b6148c3b287928d131bbc37887bb0dca1abc3c7463d8ac2226c37786f10f661a7c3dd863d0ca61b94633452f8ac2257c166833707aa226c49b89330e7e1d2c3a8898b1546255c63a845f9162253c4a3847908362baa086c12500ea043422f8985108e21245b1445f821a00cc49c410d92be049403a81650a5e117c086877f0d22033c167868907ae23543b885c1071a114462d843f11fe0d4448745c191361702344c955127e187427e897a8a5f257c092807502ca0f544788337059a23cc067890b0ee2240c48e89570d121bd446a852f05ca243e48785868a5f033c44d893712660d5c3ab874518b62a7c1c6852e8d13255c31b86330a32149c34486ca923b0d4455d839918b51a26067807512be05941ab8c5b0716118c344843e9207242c067895f059a0cdc31b86330a46145c4818c5b11fe0d445a649038a2e148c4af82cd11e20f540b286370c660e642318ae1087e255c48786c88deb01d44af812507aa23cc166833712161dc406788f1113624dc49986f506ae24e462d838b073221bc570894f12ae19243ab874515411bd649f807512be04941ea88f3059a0cdc4858771019e247444d816505ca1bd448786810a7621c441d8592824b01d44b081251206261430e8939006224fa4c2c03712f600c449c497b8efe255444d893f0f6231542c9853b0d3e19246364903824a00cc49c490198b624041be488792ae1f2c2c347298cce1a7a369c729089a2f2c4aa412592c201d44af812512aa117c06782cf021a1a44369842916c61c6c4ad88870716316c1be835712030d441b388f6910f24e44b0875910de25444a7881118291b4e4b081250efe257c03a810d0d22117c16787710da51dfe4aa851f0a4e2ddc3608c548ee3033c0e886850c2e18744bd894f01c224fc08d838b16f6316c4a38351155e255a369c6d312be01d44b08125021a1a4422f82cf019e226c37a866d0cd2199c29d894d12a21dc449f8c9301ea0e340a88a9318b60d4447b4771819e25544b087b109fa2b542c98c5512b60684352893915b2256237ac95f059e226c34f865317ba118c62d837d06a2161c47b886306ce0dbc4ad882311211b4e4af807512c20494086869108be0b3c0678955113605941ab8c5b07160e342318997087e110434486d30dea1a7c64986690f6213f44a68c55085e1a944ac46f592aa193c4c289470f6213f420d873712ad1a4622f833312711706649852e821b257c03a845f059e033c4aa889b0ac22fec39286e512061ec45968b77063e143c28b85c10f322d3c4808351070e04341c5838d0836265c64988b1128d170618f893f0ac2033c44d877f0ea6262c5ad8367070e0e2c1c689970a5f261434f445f92aa226c49b893312ba15845fd87250dca10a43d88b2d16ee1e441ec878f127e24e428787690ea2262c0df80cb064a2e3c2a1869f0c2e183c4bd894f12a20de408d8b7b14b6))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x11442278457020a25545fd87250f622cb449f8939019606fc1928229044e044404d81e7011e024c4a789510c16043641286770bfe160c07d410588b2118c22b889f1276000c49889350472113455d825f0dca1c945968245049a25642c087670fc62d6c4a68511009e1e44067838700d20da41b1803b007e02ec0f08205045501d64af81650e661bbc378807511360434006851b0b8e2ea434385cb128e24fc0b582c90836010408289610f7207042b1843f006a08e419b84c508b6116424e8abb08ea11ec47387d304fe23ac438410592be01d4086800d0a3605ac16485c7128e2ea40b284e1020a2574067832f024905ae31b863311a904964ae895f08360d4421f846318b50416086851b001a01d408286370c66255c3a586ca820b0434270844d12be0b342e5893f006a171c4a38ba900ea059420d8239020a10fc1a888ed11ea2c32086c07512be059449d8003126224d4092810d02d600dc02e80610376074414c87ad179e0f541e583d718aa1cdc19f8955127e255c37286150c1a257449c894f12a20d44015802508f201e462d80f1072e0e2c2618393013e128c0c1817d046205bc0f180ea853300dc37786f1053225741bb893f0f7200d4013802d0e6e0b641a8895686ef0a644ae833100c2257c30a8939129e00ac012847905b212741ab8351098a161c1d6843e85330a6449f803112710a6602e86150c1a24e44a78951067a00cc23c807912aa162424e8717095a256c047809e837705ac01b810d024a01d444d895f03761eb41ea83d7053231520ddc16b037600c449c42d992ba0cc4030805d12be24ec0018931126a2a1462d84c308c60b8a0ddc1bb00ea049416c816b00c2017401b810d12be059431b863306ee255c1df85190a4e1b3a1dfc957126e2574198889b12be1bbc37889330c6e18cc3d98587110e0eb4342843f0f76131436f849d0d9611d423c847b0a020efa1bbc12503762574198807505b205ac030805d021a257c0b2893b000624c449a8351150a316c49c84c308c600ac01282e3893a11041fb847708da0eec3d141bb82d606ec01889388377158403a812505b205ac0308037021a257c44d81650dde1bc449b89330c6e18cc0dd895710d21b843a587cb0d960ddc3428501098a1eec171849d08ea11e423d83bf929e19244188aa285c70cc4393878e8377158403a812505b205ac030810d12be226c0b281bb12aa1624372833f0e2e256c171878706ee131424f849d0ada11e4569869e85c715841ec82e306ee18f4262856d093d0b8e2b0889b12be24dc499875113162a8c22f41bb80ea049416c816b00c204344af81651276000c4988935066e00bc014852f0d2208e41bb88ed06a223d42628459161a127c24e825d080a104423683bf0f4505ae086895f024a18d4319816b12aa06ec0e882e30f5a2f3c1eb833f127e185427e8939129e2c7439b80cb00f201bc3728957013225741a8838b18b50b8e0e8895f02ca1bbc37882e312ba0cc406782cf0dea1ee44238c5b06ae0d444ab88ff0e6d0b8e0e889550b120cfc38b895b1272032c59889510c1a181c49f88f3129d06ee0b58955021a049403a889b12be18d431981bb0f5a0f5c49f84fd163a0a665ac85270a76250c34241bb80ea049416c868312ba033c0b5810d12be059437786f10c6e18cc0dd85190a3e149c62a886b0f7106ee03a812505b2257c341895d059e033c0b58955021a05940dd89570dbe1ecc14c88ff11f61064471879b0f1106ee1718075024a0b644af868312ba0b3c0678331021a226c0b2835118b6130c1c68463037612742e0843f129e11d446988cf119a0eb420d864910e221dc4a386ed08e215143af42e380ea049416c868312ba033c086895f02ca18dc319893f05c61464293886b91aa24e44af895d059e0cc41a88c5b0716130c2318afd0132127421f894f00f611ec20d8c5e85c705ac4aa893f09fa10643c48075024a0b64341895d019e04344af81650f3621ac471895711f61b7c14c42d99136069463a829f8cce254214cc95712be2574167833111361aec4be89790f4225d431b86a10c6a18cc48887b30b0e1b2c1d68045087e01a42628463093a316c1be88f705c60b6414f8299123625cc4b747b3926e2574198889b12660d5c3a2875718b62a8c26187b290d724fc4af895d059e033c0928331021a01d444d816506a2316c2618463087e106c435468382d62554086895f024a01d431a86330b121584372833f0e2e256c49c81c501960fbc49c889b16622544333869f0c921dc44a7416b821a257c092807502ca0f5419b82cd02d62574067868303a21bd4481884718b60d5c2c383ad087e113c262849d05ce026449c4847927e0e2c261838d11611a0e0b5895d019e04344af812500ea059431b86330d06070442385190a4e240c46ac9570d9f1b2436786ca908f1a0c0b5895d019e257c1668125066e0f5408680751136059446a88470d3e19b43348667129a254407a890f0b0e0eb421f846308aa2a4c47b490f92ba033c1a8891d18b6232c1c685c091ab049434181c1126e05ac4ae80cf12be0b3419b83d5021a01d444d816512660d5c62d84c3071a118c0dd849d0b8210fc4a7847511a6232c1d6864910ee247434f86ed12ae23463ab8a9e8d0705ac4ae80cf021a257c09280751136059431b863311aa234428c85270d06) ((.seq (ReplayFast.packedGroup 6 0x24ec0018931126a089c5b681ef008507a60f480cb127107a60f485d5127e2f0c4aa8033127107a64af804701460594161843f08b21144227845703c601d40f4893f127206fc192809b011e0444114810d812604344a842d998022542079c45108ae24ec0018931126a30c411381e703de253c2b880e901e203cc024806883d3078c3698bc31579028e0908963075a21a2023c1e312be05941648047020a028c60f844f08b20d7449f81c31272032c06240a3808e04144af82c903c6028c067831f08e20e2c03e893f03860312051c1050146032c49c41058baa24fc5e18c8e8147011c082895f0592078c44f807502ca028c4aa877f0dca1c945e187910f1e24fc3b482d90386031411a844f0452089c21f84410ce6190c1d6841b03a1031649c832501360264047807912a2182c4a740a3808e04144af82c903c6227c03a8165126e24cc11c844d06ee091421f844104be0eb4090841b085e09b41328947129a01f449f80c5038608a4113867b0cb621c443981d1107a17bc0f4407d8c46184c4a88adb1271011e02385d5127e2f0c4aa80331271011e023810512be0b240b286370c6a028c067807d12b2307c3b386a70db20ddc287819992aa1c945bb407d820a24b406781e30646257c164889f00ea059423883970732118c1ae8abd087e110449f8725124a24ac20d81c116c601f4113883b11ca21c2051c0a3019624e2051c10512be0b2444f81650c6e18d40518959183e1d9c35386d906ee14444aa87250f21028e0518047113e066422f89550efe1b944e5445f927e07040f18323020a257c164889f00ea059449b893304720ddc122843f0882097c1d68121083610bc1368947129a08a4113865b0cf621c443981d1107e20440f4c8570f2a03843b485ad09fe150a0ccc047014624fc0e081e3064604144af82c9113e01d40b280c512aa1dfc5fd86e50e4a20ec3c8876905b206640f4843e833324e422b844f044e026c04c8643011e01e403d8951189e253a062c95f05920ddc22f843f088201041d6807c8147078c0238323020a257c164889f00ea059449b893317860d744aa80a3191611640cc843f0882307c0e088d9075a106c218842f0452089c062894d1192231c0e8887110e620fc24188570f2a12a43b48a550a8625442af857d0f1e14542dd4047808e032c49c445f8e961d4c226823912be0b240f1824504be0a4422c827f03d311041d6841b00f9011e02385d5127e2f0c4aa80331271011e4af82c902ca041422f843f0836251c09083ad183e11040f1889f00ea24ec0018931126a011c4aa877f0dca1c945e1893f00fa24e43c781bf064a11c41cb838b0452089c04d809910de074c32d808b00ee01cc10081fc808f257c1648165020a117c2208c1f085e253421f841b128e0eb40f1889f126e24cc11c844d048a097c1cc8471008e1b943928bc300fa2c6c3c787950a22157c3b180838a8619c4602404783c6257c1648165020a117c60f844d0472091412f839908e20664132826d088210bc4a6843f083604841d6807512761bbc00189310de224d402387b700fa020c49c81bf013602641148227191a022c04380770cf6074c6294083913e2ff4425884d0f2a254440888790342253c0f4887280fb10bc4a689470862227c03e808303a20b643b48505111a16ec412837888e30d441b3838688bf117c2ea893f17862554019893888bf116422781e3113e0d7449f837712aa1c9449c81bf064a026c04c808f00f225444a78825077f2044427437788b2118c0f1889f1276000c49889350c6e18d411c844d1576097c5eb8725048a09344ac87670db2144402785070f321e4403482d90ea60e1c01d803f016e0da41b180ba86bb1b4c5e182f1957625520f1c95b0e322cb20ccc95f05920594226893f17862aec22c8441183e10fc20d8121020a0eb413384b904da01d402380c50332071449c4199885e25344a3889f02ca24dc4998229044e19ec32d81d110e221cc41f84831076215c3ca84a90ed229542a189510abe31443c7852316b10316217894d128e10c444f807d0106074416c87690ab222344128827107225443c881a50a3a12a42d684790ef1011e226810512be0b2444f807502ca2aec1368459087e110460f83ad0242106c218842f128e253402380c503322544412857d0cea22342ff87690eca14f20ccc191033208ac4a7865b0377204443840c5885e25344a38431113e01f404181d105b21da4446882512a2068c49c40838c82219416c8769111d01f6338867905b1011e4af82c902ca113455d84590882307c217894d087e106c4a38431085a10440908105075a0fdc180826d0472227c03a893b000624c449a8229044e19ec0e9865b03a201f41a6835d06be09f44388263101e204c4088049018a253c05d80470752020410882f119120b4c596407d928e196c4a6867b113e24dc49981bb03c60b644388873101e204c408885705de253c2a1808300fa157c27f855285b324dc49982998e7e1d442a141e3913e1da42ac888d0f222094646895083a310bc4a68947180a167c28585ae8377251c32d81d3129a19ec44f895f02ca24ec0018931126a145428e85bb0b5a15f42c5856b12a2253c1048c8903ca2cb4425880f10260bdc16882d3075104164af82c900ea05944b181c9024210fc08285d5127e1afc0198938820b) (ReplayFast.packedGroup 6 0x146c006807502ca1ccc37786370c66078c2268413048a10644ab80a302d61b244b187d50b8a16a4191893f08b21754241823d047624e449f80cb037e03ca20cc1e3008613842098245089a257c16682390832120e12f825d0baa11c65e1893e8833104c4af816508b21064217894d0aca251c20d843e88bf1d2c3a9827e883311644af81650881104e289800d12b21d9c5ad43bf92720c9406580c5068507a60f4839592a210c4217894d17f219d42be85050a7a17fa1bbcb5b0a221e421a1c93905f6253c408884f104a137c4a842fb836a2bea0d9c6571835011e16984910621010e0218037008e255c0d9827b92aa1cdc36f83428367010c0198938831f257405b83571201011e021803712be011c4ae82cf019e059449d8003126224d41a880b70742118c21f844107ee10440c7819912aa06cc19a88430e36315449c895b0a2a1a94018802b004a256449f842d18120d9c3d1895105a6023c2488312836706644aa8b630f6224fc0188938833300cc49c418f92be011c4ae82cf02ca033c1a880b708c610fc20d894708220fdc2208395008600dc49d8003126224d40cc895504f606cc360871b127231544ad80310056009428a86a5127e164c5a4895907e615ac2168c09129e1e8c4a881b502ce023c248818e836706644aa804316c61ec449f80311271066602180331271010e4af804712ba0b3c0678165008606644ab81b312aa0bec36f8463087e1e7c4b1816b0a2e10944218b7683670664021895f008e257416780cf00ea059419781b3016e0e5c1c5838d127221bc0e3809b129e08a4305861b12a224fc1b4c17f02210666021895f008e257416780cf00ea05941a880b7072e0e2c1c68463087e110420e84150836258c0cc835d8c3624120e1c86f129d06664a3893f038608a411381111862196c0a2894d0fce19ec07085ad0a160d7462885ba81c315c4070404392be011c4ae82cf019e05940cc89570086255436f82fb08c610fc3cf896302d6145c21283438d822dda17dc95712aa1b7c4ae80b706ae0bec47f890116ee020e38d895a808706644ab895f008e257416780cf00ea059449d8003126224d419781b3016e0e2c261839908c610fc22083f700860d0c4b18895075a0b942c3842d0e8a1d5c04186df0d5e1c6c0b5893910de256c0228503129e1d641228389128e20444a8825f0092104c412823d10a21e8c0e2846d090a12a21a1c95f12ba0b3c0b28463088210fc1cc838d072e0cbc067879f17ce2d7412b82590a3a256411e82a104920e2418f893906860c1e0d189508087257c023895d059e05940678199036602dc2318441087e0e641c68397065e255c03a804312c60eb42c387450eae0b94218842f0106253436f816b060e142c49f835d0cea16ec49c81bf18a10b964ab86370c6a256435187e518ee05aa041c89512be110449b8933086210bc45c8b7f1299010e4af8463088210fc1cc893b000624c449a893712661a8431a879f17ce105c5ae825704b22f1428a851d128e256411e82a10492256c217838910461c243b78775129a010c0598082836725741a9835712c60b941d685868333257c023895d059e033c03a816506a202dc1cb838b071a118c21f844107ee107420a841b12c6251c44a81b312aa066438d86c1127221bc4ad8425129e1d64408865712a216b4412856b0ae2214449f81c5021d06664aa8947019e059431a863316c61ec449f81990d7224e44378517037e253c61886571851066649f889502ca14543528959086210bc4a6835d104a19d42dd819918a10d764a6893f12a20de40d085bb0cf608a213dc333127106ce20a8963112a106c4a3841d127a257406782cf06a202dc1cc838b0e6624cc31b863504720cbc48e825f03661aac357871b127221bc4ad894f048a1d64408865712b2254462687e5104a1b5c428850b0a1216bc47085a08367257416780cf06a202dc1cc832f0472097c1de891d082a258c44a86bb12fa25e43d0841102ca24ec0018931126a25dc0d9895b10462fbc3b98959085e0a8412483890076042c3d1827b060e24fc4a6838d071624ec49c81bf1682044458c8950860f18d431987b109fa1af213dc82312ba0cbc44a86ad15aa2154236891f10222a944a78079127106ce1de8239112a0e3449d8003126224d431b86a10c6a18cc122824d12b21a943f286d70a22143c027850908321af41c4894d0f121ec401d827b0f3624fc3d188e308ca0b4c47d895112e220944b6891b122206660d981c1077e253a05bc95d18b60cd4183404792be059402380a3016e0c8c16c81988647257c21f8447058607a64ac87e50b01066608281e3089e0664369807c8333113c49f81c3018902de4af80470146255c370807502ca18dc31a81e912b216043b387e30db21f94288850f009e142c283844702d607240cc82cd05b202dc019893885b3032c49c40b788b2114423184f708ae01a44ab86e10c6618dc365873d126624dc3a68543016e05ac4a681e3113e11341918791070e0da41b182d9178624fc07d846512a2209433788910c5e180a16cc9631276000c498893504ae096411e824d063e02ec05f84d3045611d4240819105b10c8e22689570dc218cc31b86cb0e7a24cc49b874d0a8605ac4b181e30e321c9449c853d04ae096411e824d063e068c0da8951129e20943378c48863f))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1e8c4a382d30ad60bdc239894e81e724fc4af807d12ba0b3c067807501e604b430d862306ba253c49c823507160ccc2ba8c5b128e0d5c1a88886825b257c021807d127e03cc151889512ba0b3c0678429169204b41d689390666070c4ab858706ae02dc1c5886f129e082c13d83d51629082e1058938838724e44ae82cf019e0d4420d80b7128e0e2c2b581c2854722544ae82cf019e10a4291851709fa05ac4aa893906a20f5419780b7071621bc4a78b150417208c4128131824a256a096c0f3112a24fc4af807d12ba0b3c0678043085205945a48593025a255c13d83d5065e04c422182e5085e10c44a6857d12a224e40d18ad912b6208c2fc8b150eee253c1be838b10dd050628c852702d504c64ae80cf08c6241c1ab8c5a825b22544af8937127a01f44ae82cf019e010c03a81650e661bbc0048351016e0e5c1c5838f08c6110c096893910de0ccc4a788110ad615bc4a38041071204ac098865902821c3c4a688590afa25440d1809b045202640bd807b0bb2179a0dac24504b504b644a842902ca07a4113822b0322126c4a888250afa19dc428894d10c210cc44940f3927e257c03e895d059e033c021842900ea05944b18353016e0e5c1c5835d01e62f9c20b8523128e2d240f4856b044e253c0da893881e703cc4ab807d12ba24fc4af80cf059e258c1a980b707160d74231838f09ea0e5c021842900ea059439986ef0c6e18d43198443025a148c287851709fa1b244aa87d5065e2ee449c886f129e15ac0678165001224dc49e842f086225345fc89510346064404c809b045207c403d817b041617ac60285d8825b258c49f8b490b2607a4269822b032211fc4a8894f0afa15bc2b5894d025a251a079c07d12ba24fc4af80cf059e258c1a980b707160d74231838f09ea0e5c021842900ea059420a844301e60edc1cc82cf0c6e18d4291850f09fa25541e6832f0472096c5dc8239065e24e44b18415073e0e2c27a8353059e033c0b2893b000624c449a8245054210bc21584310492256c1c4894d104600ec5fc87a312a211bc0d18b4109ba1c5423582f681e7258c49f8b4903d2134c0c8847f12a2253c2b589470082304203ec95f008610a439986ef0c6e18cc5fd83db127e03cc4ab80a30dc201f428d85c5040705ac3ea86c880fb257c021842917f601f4019893880fb24e406580f312ae1b844af804308522fec1ed893f03c60c8403a816500fa13ec101893901961c6407989570dc2257c051804308522fec1ed893f059a0f540f18321113e059437782d902d6011428b850316920f9458a8825104e25442bf808f0636113c055844305ca0914151830e85b324e406580f312ae1b844af80a3008610a45fd83db127e0b340f1832102ca1ccc37786370c660b644ac85810ece1f945ad84430a1e142c2278b490d920bec3bc87d485b307244b182031272032c38c895f01e6028c021842917f60f6c49f8bc3078a0f3416683d503c60c8444f807502ca091416c8951104a21441ca84810886115c27b844f08aa1164269825b03d208f45a485970a2e0fcc2be894d1526013410c80690136022c18f42d9848a24e4065895712be0b3419081651276000c49889350afe068c047823504ca0c6c2278b6d008e064412d8443128e07bc11e842b0a060e9c3d180490155080e07989570dc2257c021842917f60f6c49f83d503c60c8403a8165077e24e4065820300fb186c309862300fa253c4a882350aea06444a381e70a0609f60b58962840724e406581e312be010c2148bfb048a03cc05183c5079a0b341ea8321113e01d40b2893b000624c449a884d17fa208c41389510afe068c04782350636113c1148047061e0644221820304120dc4151842b075202fc0554191844e064411541e983ce07b443340f392be010c2148bfb07b624fc5e182cd02ca08e407984130ace17144a68947009a01040f48033127107a60f182450642096c16c826281e7257c021842917f608e41ed893f17860b341ea81e30642227c0b280f30e3224e401980cb04fa096c132845905f615fc03e894f12a2209458a8963024207a4221427d81e624e44af804308522fec019872104720f6c49f83c5079a0b340f1832102ca18dc31a8245049a25642c087670d4e1b643f2804f0a160ddc22189390196059449d8003126224d4090841d080a106c4b189470366253c17d807905fe02ac01d827d0f460b4c17a4377809e143c49c80cb127e113c03482fb00fa01045c2894e81e7257c021842917f603cc0198938868725643b386a706ed03ce079895f008610a45fd823907b624fc5e182cd07aa078c190889f00ea0efc122825b04ca0d0a1dfc93f17f6078c19089590b021f8c4a682d9077e01f43098623046a2d9c4a843bf92b21a9c3b38b5b0a1e16043f1893f17fa14b42c9434392720efc0658623068500fe01d803f017503ce4af804308522fec11c83db127e2f0c16683d503c60c840b28963024203cc12d824512b216043f28443089e0b6403e893917fa04962bf895081e724fc5fd81e30642099449c80cb0afe01f45fe89508087257c0b286370c66010c006851b09c20b34079895d019e04944ab816b0d96258c1ab8be7155a02da092c4e112ba0cbc4af82cd0a26003431b863506a2049405b894708c61594220894d083310cc2178bc881e7257c02184e1059a) (ReplayFast.packedGroup 6 0x104c28d8521001a257c021896100ea059437786f1023a25542b18b570e2e1ee4393893912b6163c2b385c5038a25344a38295085e01344b1844102d603cc20d802b004a01fa08ec95d00fa104c28d800d12be010c4b0807502ca0cdc08e893f006a070414a896302d6063c21f8441083610bc4a38565129904764ae807d0826146c006852512be010c4b081650ace17144a68947085e013422084f708b6117408e889902d608e4020841b08be02f43c987650ed62be44ad411d92be258c0e4812108ea2afa03ec95d008625844af86350c6601f44aa86e507de010c4b084fb0002257403e89550b1224e40e280cb0e2e256c38f87270dca257c03a816512761ccc377800312621bc449a8009126e24cc49e829512c622640a1803700a600c40158025127e103c03f80a308360eb42028411128e047425b84c5044e08a460f84410cb6074c216842f08621d843d1894d147e11b4242867b136207444d389a113362654506898d1312048c0d981270a3213fc4198c67028f1df4446412392c61bbc004894f103e07944388751130504764b0893b000624c449a849d093e11b4057c4890f4501fe49d893d000213ec49a8937126624c4207897f130e280c4c78003042a080449f895d008625844aa858912720714393829512c62264065871712b61c7c372895f00ea059437786f100120c8c22b84c5044e08a40a3849d093e2ac40e9894f08f611dc236848d0912254432c87390f4618244618a3f00fe02bc4ab814102d61d2c2808bbd18cd02be4a8867712ba258c44c811d0a221e045ad889110ae02ba08ec9510cee25744b18899126e24cc1ec80af12b21d9c05e8b5b11221d442838172815f254433b89630cb2074c22a895f0e661bbc138842b02461c3c42c885b1322100c4cc811d133e08444d280af1359048e49f8609024613241fa857d029a253203fc96309f6253c32c8937128e07f460780b300fe14c20a1c04312c225542c48939038a1c9c14a896301961c5c4ad86e512be01d40b2893b0dde000c49886f1126a18d431981991662253c4a880f3183e10fc22083f70146106c1d68411085a10bc2188947129a195c33a8127127e1ee421286b70b5a143c07085bb021e160c08d8ae50132026c236807701161e8a093c1b30a162fe2079c961127207140658b3112a206644a789631276000c498893508ae113c2628451044e08a404c809b093e206c32c81d30cee01dc039807b0186022c049848d040208540fe821101e624fc0888c310286049c03440f392a2253c4aa84fd0c1231542f1858b0bfd01f64ae895f0086258403a81650c6a18cc1ea833700fa00d40e0829512c622641518c1f087e11041fb80a308361044216823901e60b4c55d825f0dca09144ad87650e2e1e4428f86bc85a7251c4b18961127206644a78657019624ec001826d04ca12e41138229013212740e9807308da0b5c0fe40f3808625844af83d5066e01f401a89390332253c4ae8165054610fc051841b128e070414a8963075a1bbc37887b901e614640d942a392ba257c021896107aa01f401a807502ca063a14ac95f008625840b2812108ea0c8c13ec4c5093901f603e8033127101f64ae807d113224fc0218961066e257c1ea807502ca24dc4998939019607140cc894f04fa063c60f843f0882028c20d83ad085e10c44a381b3129a195c2b585190a3a145c28584ff0b6216541ec8bf90b3e16d44a88543164602d43b4895b0f22223437f855c831f258449c81c501960cdc22784c508b2026404d849f093a0ba412b818f04be1c5c186895a84fb010c4b0895f07aa0cdc49c8199129e257403e893f00ea059437786f10f761abc0798519028208e40c7843f04ef106c1d6820b8366251a0ccc0cb028e12b417d418f92c224e40e280cb066e115c22784c508b208a404c809b093e097c03b8021018629541868094828f06dc58740f392ba22640218961066e257c1ea81650dde1bc449b89330f761abc356868906861e441ec874b0ea21da43b289570a86256c11c824504be12e422c8ab1087e11044a8841b075a19bc4a3864103a101f60218961066e257c1ea816512c6048423a8323098a12740e289388087257c0b286370c66010c03e895d019e0b3c079800d0a26146c27083db127e159c2e2894d128e04b405b8463027e110c20d841f185904fe31b8635083104b61a9835104f903ce4af807d12ba0b3c0678043085201d40b2893b000624c449a80f307ae0f6c1ef8955084a0cd438d893912b600c40df818f072e0e2c231822904160bec2bf80c50132026c061894f12a201dc049808b0cee08542ff86010bae04b44b18895162504b64af816500ea033c11489510cee089c0e982cf0e6624cc49e879f16da07c422189470422051c09f80fb0b4216342d940f392be01f44ae82cf019e010c2148165127e03cc01b812d0332186c309862312aa1cdc5b1894f12a224e44ab83350e3601e41a8895b016e023c1c5809e825b014c01b8057127e257c4ae82cf08522d2449c80330056009419989550e6e2d8c62a872312ae1c6c352835112b6256405b8367073e0e6c1ce83a108c60a541d8843703860a9c1dc827702590a564ad8957126224ec49a800307e2257c214844304fe0a041db842b07660a543d183e905a6121418b41c394de2562096c93b000624c449a84050836))) ((.seq (ReplayFast.packedGroup 6 0x148c03785270086254c593861d0a762a445ac878107be0a4412b459d92be2554006806f0a4e1bbc37884290f76095c021859d0522254c3c08a908b5f1b7c4ab82410076202440785af005624e20cec19d0939203e372895d066624e22d7c6e712be1b9436f85af0dce257c21486e50dbe203a2d7c06302ca16ba407c95d00de203406689388f03255c20c827f128e10543c0480d92ba255c1a8895f101a316a404c6df12ae00ec12086e512ba0d44373895f00de2d8c197802f10120594067804318b62f44406c39b08c60e24141829b08812026372895d16c60cbc373895f0dbe16bc06689388b5f25744ab835100de0dec09dc95312ae003428e806f0a4e1ccc499893d07360e4420c827f128e105420e89631136193c34b85af0d0a1984336894d0b422a4c09d804d0711004627d80010021005600a808101ba006a403c245009a0afc131825e900b0224013811b013518ae31585a08ebf05840d0875e8fc7172440247d39166173c40042a5809a10bc15247cb80c6019c1bd47b7857e2ca2201c03108051ece019824505491ca644d87288d0b19a434247a1866203f2034c15b008201a20dcc1b915f91e6e1d687bf087d0a9615782a48813003c45687fe80b7019c02d84091571048e0b0879b114a254a00cc5710032048a3cdc16312bd1e662b088b50f211e5e3c48958865709bc155430f86560914047830f0afd1e2615f8af88f03193c4b143e78f4a0f9a3bcc959057e2eaa3b9c15105e905b606a81f302d90c3e18d830e8edb296c4a84741851209fa01fc26f007d16e637185b88d871db436146f38c1e20a4426424b847a08ec12587a28d871d0437986c30e751c061a9847f09a51bf625c8aba8aa306a42a8876080231c0400886fc8ec306a452d44038372100a1fccabb06a20e641c040c180a6030404d43b187620fe43d1475f81ea04523abc5ed0d2d0bd617a894c8ea71f943ed84408e97178c21b86248a7f1d2c53540d392a214fc49c407180e2034c3d1473f929e199449c468791561a1a39ac93903362542393c7db0d52295a391c19b15f91c3e033805b0f9231fa2e9c32f0ba51bfe3e286e30ffd1bd60b2895e8dab05944af46b38306128a316c6a70c59190611c825a8c63222c42f888c8b3f167c32085b28c5b14243f186d48ba7019c031805f06a22b841cc837a8b731efc3ff42438c5a174c2f54007911a224c00386310a85044e28c811315fd042635e82430d65034606881088b2b16542c985790c51161639a85b90b090cb6196857e8dd7056c02083888153005405445a9882216a236cc51d0a32229c54c46d3858203340558098837722ac40881bb0dda21da253c649094d047e020803b023d045e01a80f502aa06a41f081168d9f227456b46c585822aaa360c207034608a235fc883111217fa35dc04d057e08ca356c0cf0451152628c878f0f221524553417390ae05ca348c64f19091a26007855c8d0f193c34d468591361a5a341c8b50ac21a4a33cc24904b519ce3ee8bf88ce319a4562466f8c9e22ba332c1bd15f9198e03380630a19197e3ee8a568c87003c4568a888c7b099404d462f914a1f744034623801a149c30b8a788c0b0d9c122837d073209621f3c3e715ee20322fcc57d0f2d17be3b2890c8bab1a5c2f68694863f06f418f45d1914e15522e0c5690cd21a5a2d5c1430c0e25a4332869487eb171c3038b9a8153037405440ff81fe0fd22d4c23d0175163e0eb814a8b1b12b4251458b8fbe162a0cbc18d032e052454987df0265162e21788008aeb019403184408acb172c45a861d0abb1e44250878e8ab31a9c4538ad08aab172c3068a728aa7229c3a8873f153e1a5c43288908aa312bc24f454580ca018c02e825908b21102250c6e909410936014824d04b1044e36286eb0d9103b608880ed022514c62b083d90ed22b2a297c76905310ca6066832915b11496404800d100d1436198835306f5141e35485cf0fb622944004503837229820ddc6490375137e2e38b08899301e423f82ee894f22ac34944a58b5607ec5cc44a18d261a542e8854b0aa911ce0188472892315a433186948907002c24085e2863310fc262831888e7069c52d445d8c0e117222fc03103722dea22ec6490d3110de2f285dd0bc5106620d8880877b0ef43d14411819201cc04c4405810e031c04d440380f2252a1f8c323095a0d0a1f7c615129e0c8c49c43bf80ee02ea1dbc1ad16610ea60af8b4a874f06b404f407f89160cb403f425184a609421cac079037202721a1c1bd06850dde0b18a5e8633127418c84a481b715c406d894686bb036406b87a286870cf419ac47909410c8e03c83250643066c047809c863f01e404e400b8bc617ac0058820862f11e419e8c1c814f129405384a685eb03d457342d98396027a169c08b01750a8e1a782d105e503e630a8a8c81ef03dc07c87a2852b154428641e583f619444a241d184e226d20e0c64f028503f623a84a6804f009c07e8110813f0cf4579409d813a017404f418f81ea2a4a0a6c6950cbe1a720a1c6930c0a1a5a093c03b0082048e07880e8823b012415240f386b6134a03fc1ad093d01f6021896112be18d4319895d00fa01bc16182c9059a25644aa85890ece1c9c5ad89390a1e142c0e28b1d02d60a544b1407d808625844af807d001a148403f87ad07aa315203fc95d00fa) (ReplayFast.packedGroup 6 0x3428e806f0a4e258419f809712aa1b9c37286a50dbe257c4ae895912ae090401d835101f20e2c1cd838d04fe106420a841d128e258c1d781b30cae24fc2d68163005a0f5c070880d021e033c0e68a9112a50ebe49c802b0e7d03e64ae837b019a24e204bc30912c20cfc006851500de24ec00189350d421aac11e802f01f2257c00786a90dc625744ac895700760d4404b83e3078e0f441f0893f0b26096c1228833019e20c41cf84c307360a0c138826f05260a5c41c8389112e1fb40ab8963129a11d45fc8951034a128c24383af05aa0be403b8938812f03e44af800f12ba1b8c4ab8351007600bc11e83090d56258419f806f04ae2b7c13283991062254c45280970e7e254c006852714ce18544a38a91084219244b1409781f2257c037830912c20cfc007895d0dc6255c1a8802f0d5608f412b83991062254c4528267052200ec00685270dde1bc449f87b5002a2e1c4a787dd129a1d844a88607012d03e6017823d06121aac4b0833f00de0f5412b839908b203e43c683dd07f2255c37186f281f300bc18486ab00de258419f823d07aa095c148895d0dc21e2c4ab803b01f216bc4a740f992ba003c03e89530dc2255c006806f0a4e1db407c8a67039210644a345af8972258418b893881f32574007807d12a61b844ab800d01f21db21eec02f06121aac0378961067e08f41ea825708b20e643c6838507ba1b8c2d785d302be1f2c331894706ae221c4b145d38ba60d4c1ab89630f36161a2e9c961067e0dec06689388b5f0f54006806f0a4e0d442e98831087e207c220444d928e204c4a643dd805e01bc11e83d504ae0e644ab835106f6033449c438580de18dc31a89590d461dec4ab86db0ba61d4a184c06f0c6e18d418489590d461a9435386a912ae25544ae895f048200bc1978351101e24fc0b183df04ae0e6422c83850ea61dec36d4309801a148c03785270dde1bc42d78955047a00bc197830912ae1b8c370895f12ba0f744b08bd104ae1eec25c839908b21b144ad86f3089a20ac578882d12a206c40d487a1034a2d644b189530a760532379c95d12be255c379837c8d8b25744af895706ce1b14379c38100c60d4c1ab843f12c61f342c343dd8612255c370895d0dc616bc4aa832f005e08f4037804307ba1bcc4ad43dd8612255c37180430dc225744af85af12aa0cbc017823d00de208c22683dd0de7091412d82650cdf254c0068527127201dc06680a10132023c3108bff12a10f764118953114225744aa832f001a01bc2938001126e24cc35086350e0e1c243ba876f07ba095c1cc866f06a6258c565814301a50f7635088230c6a1c243ba87071142000449b83dd07aa1bcc069466f92ba01bc1c2444d8d4218d45a243098b5e255411e802f0076113433783090732003c4ae8351065e01bc41d895b06ce0e0c0668938907719bc226800f12ba1a8431a8823168a16bc4aa844d001e25741a8866f047a00bc01d8309073201bc197838486132274007895d12aa0cbc0378001126e1a8431a8ae104b60914383895b10461c2418487751072254c41d866701a520ee4a98527000224dc562860f01a520e61f1800f12ba0d44371800d00de033c1c1839b04fe0a0c21d8297170e0e243cac7dd18b919be226800f12ba0d44371803b0b5e2554197802f047a003428a806f000224dc350863512c219bc3ca83e307c224fc2c9825b048a1c1c4ad8833019e20c4261839b05060a5c1c4815702ba25344a38b650fba258c5fc847512a20694251848f0e121dd40694833927e1b8c007800d0a4601bc2938953114a15544a888330d2a14ec53b483392ba0d440d886151272253c39f8ab705160a4c1414593927e003c4ae800d0a4601bc293826505220e644188953114a2e1c2aa87dd0a5a164c30a873e9063033c1bd47958b5e255411e844d001e01bc017832f04ae0e644ae835112aa0cbc0378c5b019a24e2337c00f12ba0d443718955065e003403785270d4218d41f687f50ff61ff412b8adf166e0fe425c83990836258c1b3836f18b6251c4ad8709019e20ac57889530cde06c44a8444d8b5e2554197802f047a0034037852712be1e54370895d06a211345e882570ba60e6422c8c5b088210fc067881f885e105420d8953129a258c4a388138c9e1a12226c5af12aa0cbc4af803b005e08f4006852300de149c0218953089a24fc593861d0a7619a45ac894d08520564217825708b21102226c04312a622844af8955065e00bc11e800d00de149c1ef825708b200544a786170c462a444b186450752251a197c337065e2584226895c8f2b257c01d85af12aa00bc11e800d0a3a01bc27d8795127e0f7c12b8291002a253c3b6835115be106420a841d128e258c32b85ad0ae2006c03b89388edb2554037825704ce257c03e895d0eda07244b1841515bd1db64a988a7127e00342938649151a1a140a186190eda25323cac03b0b5e2554017823d001a01bc29389371266203c03e895d12a6229c2aa895110260d7c0e487950eca1da43b1895b15960914548825b04ca0fba409c52712a6229c2aa895112be2554006851d00de20244b08bd114aa095c56f84b9082a106c20e8963128e06cc4a783431271203e4af803b12aa00bc11e800d0a3a01bc1a8880912c22f4412b8adf04ca105420d841d12c6251c0d9873e901316744af8955001a))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x19b433f806500c6017403582fd0e4a1c644aa824504d224fc07a81a707ce162c17a814f04d60c7404e825b05ba08e418a895706e606d2134c18d127203344ae8b7905fa1c944aa82450b9e0c94065867f00ca0174035893712661874349826904b608e44ab81b50efa1d8c5a78547153d09a649c80cd12ba003c2e78b790cfe19a44a682fd0f4e162c03580cb0c3a1a4c0c6866712a219b4335853b00c624dc499826504d609a419182f5129e165c253856f0ad625a44b189470ec612940da895685fb24e4066895d16f2173c0c6866712a2023c1928669129a019402e89610ada06b40548b93048a0bf424f8297095a12e42608717013a097c16e831085fb173c334894d12720634333895112c206b40548b93019a2574007808f064a032c33f806500b201ac39986ef0f5e0f540998a6511121e4c0da898b12ae258c1ad842304721f4413f8a6705160c7c4a7429792c20c94032805d157a12e424f429387c60f844aa86e718a90a0e0b58962836701ac0678075128225720cbc9610ada0cd20c6c18d032e25820c6c9390366065c0c6866b0cce256c0ca833f12a219fc02e806b0d4218d406681ad12ba1d9438887170e0625544168885036a255c0e68793001e257c1ea86fd093d07364aa8957047203344ae80cb0b9619fc032805d00b201ac4c5835f12c60734264894f14ce251c2108adf0f5a0f545c041cd92aa019402e805906020c0c12b87ad07aa2e1a0dac95d0cfe24dc49986e115da1e4a0cbc1e3032d06ce00086670cd624dc0698706831b24fc4ad86350c6606343d683e112aa1ad438b819798c224e20c6c6670cd225343358197031a258a0cbc0010cce256c3358937032e034c38341978cd2199c4a8894d127e01740d48b3d04ce19fc330866b067e065c0668938832f01740358937126625743b287170532255455d8bdb0f250656000893701a506360008937031a034c383418d88ea254449f81a901ea018c02e833f15c904ee4ad8001126e1a8431a882301a61c0a09ac0010cce2544335805d126e1a8431a86170c2a18644b0893f1272034c066833d12ba02a4383895b0eca1c5c3818955105a0f842a840a9819a25745bc866712a224fc07a89610cda018c02a805d0ada023c0cb818d0f5a065459e4097914a19a43ab8670805f254c2b086670c0e2cca016c06d12be299440187ab0fba24fc0aa894c803718d431983d7163a13f449f4017875a108c4b1401580de0c2401680810036005437386e50d4a1b7c38d895f008625744ac89571272256c1b3824100760334015813b07050056184802d0102006c0378955047a00bc00b801500b200ec4ab86a3015225641cc81b4802b005c4aa802f047a0c240168081003601bc0d98135002a096c04b82450d52256209ac043019e003c4ae401584ca00b4184808112aa00bc00b80150dc219bc4ae4015805a254c450829112aa00bc11e83090102006c006806f0a4e255c09a827f002a253c30b84a70d26258c3228421128d06ce006806f0a4e00e44af804312a6025c1328291073202a43c08a910c420312054c06f0dc21a8c4ae8b730705025e021895f12aa01bc12b825b07b6091409a86a312b100e64aa806f001e1aa44ae895906ce09141c1839904b5005e4aa802f047a0c2401680810036025c006852300de13ec4ad81e310461c544ae893900ee033400b80430dc622745be8957007600e449f87a70152026417d81c7129e21445a488170ade0bf417740a984ca0a2c1c5825b05060a4c1c14039819a05840df80990da60994145825b052e0a0a00bc02d03c62574184895b1272033403b882312aa00bc11e808100360034037852712a62284054803b0072005c4ab89470dc6257c0e6893f03660f6c34a82570c42099404c41cd92a6228449c861d0aaa299c5488b09129e19444b1873508fe2aca054c953005a078c4ae8309127203344aa802f047a020400d800d0a4601bc29380a9127e04d430e8b270dc61a8c29d866912be25645ac894d085201340ac826304ad02a601689531142078c4ae830912b624e40668077104600bc11e808100360034037852703661a5430b8621129e02a404c41b392ba000449c80cd12b624dc35086350cd6199c06989510e06069c5aa8ab4826b254c00685230a4e24fc30e8b270a762d64538859c81030c9c19d872b0e3a259a00dc02d022e010c4a988a1061201bc293801b12ba1c9435386e103c6072449c895512b2255c122862300ee00ac11e803b04b6253c1328015064224fc2aa8950803700b408b804312a622844af800d0a4601bc29384fb06a60d5c1a889630b0e255c3118887075a1b7c13d894f128e08f4017808102be00e4071801b026a04ac12b81f507b62a4430e893e822f003c37181cd12b9025e0168309001a148c0378527108a21244208347012e255411e802f022e010c00786e312ba06cc0e6c35112ad06ce016852700de148c0068309108a21244208347012e255411e802f022e010c007895d036620c208bc95512a61a545ff853b0cd225445ac894d07c2095c1338761022e22fc2cd41b3812e2554017823d061200b41a3884100de0e6c1cc825704b60f541f0895f0d521b8c4ac895700760a0c41982931071025e184802d068e01bc37386e50d4a1b7c4af804312ba25644ab8939048200ec1a880cd005604ec07c402d8612) ((.seq (ReplayFast.packedGroup 6 0x9e01388a500d624e4066820703f6256a103c5cf114a006c03580cb0baa253c0d78725015225820d7c8a50b9e006c03580cb0baa253c34b80cd0dce018c49b8933188e2cbc3c7893f0ed21d8c298854b12c6150c23f81f90c76054620180d5128d009e023806500c6015402e806b1276000c49889350c6e05441978939019a06bc4ae88a70dca07ec4ad808f033a187439287990c2e24fc2ac876b129e2564191824502360994158831b004e140c12f878905560c5413a823908560b44139419d9272011c4b0819d015218544a741fb8dca294a0cec961127203344ae88a7008e06bc03a801b00d61a8431a819d0baa253c31380a90be217cc0e6c95b0eca1c0a0cec93f00ba15a44a6825108a21d820a8c075008e006c02c806b126e24cc31a8633127203344ae88a70dca05445ab86b90b121e3c3c885d50d2e13f40f1854b0ed21d8c298894f127e150c4b183230c7e18ec3cf813706ee251a0a8c9390dde1bc438b872512b62584054894f0c2a087c2ea40a989160fc2023c01b00d6011c197815112be07340548341127102a603a86ef0de22d5c0548b62808f006c035804712be2b14065893882a3006c0358ac5019624e2023c01b00d60544023819d128e09a427b845103ca15a42e5894d127e11cc49c41e5829a1a5454889631142229c3cf81fb12c22b1c4ae419d808e006c0358151158a019403185c7033a053426289630f3e10fa023c01b00d60544562804700ca018c0f2895d040e09a44a385c7033a0534261896306a610fc1c086cd070a2f9a134c01b00d62b140328251029a0ea44b14251801a144c2b4894d027e15d2103c1e512ba0544023801b00ba01ac31b863309ee131422c8abb12ae081c0ce8947082e107c4b1814d001a2d1a0cec5c7029a1a545488963114219144b0894f08ea0672103c2510b8e053434a8a9112c62284328820684a32b144a38203029a1a545488963114207ec103cac712c1080e4ab87330dde18dc319800d0a36080a0f2c01b00d60544562806500c6229c34a85c70ad2172c2098947129a24fc21781a9088a114423989388353106c0514151819624e2023c047019624e2023c0470ad2073449f895500360194031806b029a2b1434a896311421e7c4b0843f035211d413e4047839a006c02e806b0dde1bc44a6804703ca258c0a88207029a2b1410fc7b90ac505460e68150808f006c03588a109c21a54067821f12ba011c0f141e5927e25843b081a908ea2b8a0e6c95500360194031806b0b962e4c03a814d0d2a2a445938963114e25843cf847512ba10fc1a984f7032f134c0c6c1f90c9607920a8c151127102a659287b8808f011c0a88938808f255400d806500c601ac2e58b9300ea053434a8b2712c6229c4b0879f12ba122c21f84c50f41006e035866b0cce19a433f866d12a225340c68939019a032c192895d0152257c13481510b96011c217801b039a065c349827904a225544b18bc30aea258426283a6832f0c940d7861507de18744a784ad032d09e60c68047048a199c4a88939064a02a413486690cda257c0a8894d085e006c2e5853b00c615d42a284550d5e1ac417a8b5884a3257449b893307b22b2a0e6c5cb12be0194031805500ba0164035851d0d4e1b84372878517ae2d3c4aa826505220ae422c8239048a0fbc15484450d2609e43c0401b808e19a4336866712a224e4054895f02a2172c13480cd12ba0634192853b00ca017421482970036147429186e50f0a2d3c5ac895504720fbc122810384ca096a00dc0a912be10a4334894d008e10bc336866712a224e40a885cb019a2574065818d0cfe19ac02a806b126e24cc00d87670ed61d8c120896117f618743c48693056225a4191894e80370944054895f0852011c334866d0cce254449c815104d203344ae818d064a19fc0358793036a1bec4c5896303922f9c081896100360732128c0a912be10a4334894d008e10bc1348939019a25740c683250cfe01ac39986f10fd61b7436880bd036a262c4b181c917ce040c4b0824187aa006c4aa410392ae019402e80590e4a2fec122823904fe0406148825a808f19a4336866712a224e4054895f04d203344ae818d011e0c9433f806500c601ac4ac85810d4e1d9c05e87e5036a262c4b181c917ce110c4ab894d00ca018c02a80591276000c49889350c6a116c22a846104fe0a040a4814b048208fc11c8101020610044aa82510f461c5c0234151819a25744a6806300aa24fc07a829708e60544549814905bb10cc2c0429788520f6c1eb8bfb12c109a6054895f127203344ae8669129a199c4a8866d00c601ac2ac8959085e09a449f83df026909a613480a9127203344ae818d064a032c33f866b00ba01640358937126618dc35085cb0c3a15945e186930dc225544ab8239101207241af82959596194c0b98bd50e7509a6054895f0cd2253449c80cd12ba01ac2ac8959085e24cc0008055052a063433389510cda19fc330866b00c624dc4b08bd10ada06b409a85cb052e13f437285490a5104d64a6893f0ee611ca054c939019a25740c68325019619a44a6866712a219fc03589371266173c00782690aba1e3c59781af026a262c3b1894f12c62a7c191807908fe0d843a4874d05fe0bbc4ab823918462e4c0544269927203344ae800f16f2173c0c6866712a2023c1928669129a) (ReplayFast.packedGroup 6 0xe6455e8abb176a255c25086ca80bb15a4334869480b325741678c5b0a1a0d5c1a880559906258a01cc95110561802017c6e3022e255c11c8038804f0f8c214895e8023032c066801b0d2a229c4ae4007800e032c49c4007800e2544071895f027225744528071004e2584031806b005e15540a18939129e24fc23c80110c9e19540a84011804e2584003895101c6257c09c895d00e200bc4a78479127201e406480c700d622942aa893f00362b143088143001e2de405a806300aa24dc49a89331262004441a893b0dde000c378893d12c607e420180dd01aa251c326863b1302261c501898f01ca0d0c4178059100629943ed87dd0fbe1ed44a680fb035e07ec38f895b00ba03b41ca811b029e0bfc52e82a30176076c2c740ed80f20324063895100ca015449d8003126224d4590808b01260c142fe82a302d202ea02ec94f08f224e403c8951001224dc49e85db02e217f40ba8093063d016649f894f08f2018c49c840301aa251c06e80df12c601e45bc80b500ca017402c893b000624c449a87c50f92255c1ad816702e213ac0ba828d02ee135418f828101da119c07f416792c6255c1ad847912720324063893f00ca018c02e80590e661bbc378800908d21ce40b384d503ba26444cc899f134a26ac4d9808d072a046c14580ed05020f040e8408d92a220bc3508635015e023404581cc815f24ec0018931126a02ec04a84cb015d059e4ab893f12720194031805d00b224ec0018931126a138c27284f1063e03b414080ff803e0f045c440e580d6038c4af88a5000e25442aa893f02722574038802f129e009c4b0847900c624e40a1896303f2100c06a894701ba01e406480c700362b14308800f16f202d4032805d1276000c498893509f212b425f84af096612d425c831f01da05c400f8095157a06bc38f82a3017607740ed81d701ca200c3e287c912ae0d6c26a40e580c601543ee87df02962532071c071004e25840038951003601ac07288a5027225740b38195158a00bc0a180e30c2224e44a7865101fe11e44b1809f09f2134c1ad836117d50656065893882cf001c4a880e502722574452807100d604bc4b181a9128e03fc06589388273033449c412f97d22f9c3fa8b3681cb01c4003895100d601d407280ff12c604bc090895d019a24e2097c02712c201ac003895100ea039400d83f5129e0194031843f098a0c5c49c40ff91360702072c94701ca06a44ae80cd1271039603a80e3114e2574066893881c7251c038800712a2006c03586950aaa050c2ea8611129e07d409c4071804e25840038951003601ac2e785c70b96257c03a8947127e09442628451127203340e5845f12ba027c4a788a708ba258a013c0271271011e20d84170505009e00389510c1e006c032805d00d60334065895d158a2ffc0f1895f0b8e13842098325128e091413481a908b2080c11c825e800f019402e8047000e257c0138617129e24e4066895d16f2078c1928323040e099455e4027804e25740668938804f001c4af8961016a011c0d8806500ba2de4013876512b6122c03884b9157a081c49c40b5867a24e2013c00712be003c02389610362173c452801b00d624dc499802700e2121c2478a551122122c4ad87111272033406580c90f2617542a9894f12c60d8449c807908f2258c3998003126224d400486a10c6a1c0c2f881950a82001405a853710ba0c7c26684cf05fe085c16a82f280e3127c4b04027800e257c5bc806500ba12e4013895b157a081c49c4027804e12e402e82f1000e257c38b81af1271009e257800712be003c02389610362173c452801b00ba01ac4ab80270e2e06cc62385d5127e2cf44a7894d16f61f744a387c51005009e25c84af000e257c5bc804712c206c42e7806500ba1bbc378895504ae09643db823d0476091c01387b5167a2d844a6402792ae12d425684f9001e06c42e788a5003601740358003126218544a789390e7e11e406580790f2614fc34b874f12c607e40b884d302ce1f1c0384007808e006c02e806b004e25541978273114e038c2e7800f000e187c30a861d129e24e44b08479019a032c054869712b609e43b284f909721e4c55d8957014614fc3a78a6912c5001e13980e316f2229c0138955065e011c00d806500c6017449f81ab000e12bc133845115762af4051895b03c61d944b0844b15e210d44464007808e24fc0d5827301c6003c2e788a7004e006c031805d00d61bbc378893712662cf46188111129a03fc3ee85bb0b7e1414072894f01aa251c09786970b4e193440587b5106e001a097c0cb127103962e7806b17c2025a071c04700c6017407185690b96253449f825101ea06ac56740e380ea09cc453802712aa0cbc023801b00ca017403586350baa253c071861d03c624fc49c8323023609942398abd129a18b44ac40e3808e09cc4538075003601ac2ea894f033e1a5c0138955065e0194031805d00b224ec0018931126a258423c8275128e06a40fa8939033a01e413c84ad096212d425c84c5013a04ac097817104b2111404480e501c60ff40b383bc84f3256c3b2893912c2229c4aa832f0d4218d424f809f091e22444b1870310c60244434831f04ca2aea09cc94700ba016449f8b7b02720dda13ac9610c9e19444b181c90242134c27c849c84e725740668938804f009c4ae80cd1271))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x6644a786ef160a1ffc5af84d303e207b4112894702b625545c98b631862038438f800a82b724e44b0833d02ee258c0f6894702d208940f88475129e071461786ef00c62aec47488cb0906038461840819272020419c8c2282a3253c23f893900f224fc0a8815b033d0dde31b863312ae05a432e854b0a021b2a1b9c939035a069c49f85970bc22144425870d09250dbe5c987a706bf09a43ff43599272185c3108afd129d0d1e12b895482ef1b9c0bb895486871cf43e842ff8c2a181c59e895085df255c3d5895b1272258419e89530b9e1ccc378893712661fbc0e885870a32128424885ab0aaa2fbc3f486ed0d861cb20bbc939185e1b8c373817681ab0f1c1e480d483e724e449d8003126224d425684ab013201241df416d9272187431086170c1e24fc4a7895100f20c8c0ba816c82a305440f98b34858b258c5af89390196134c27684f1045605744a3816904721c3a031c93f0b9a24e40658339185e000449e822303ce07c40f68063129e1a7c4a3859702d20fcc2c285f504720d0c299807b01320bfc17742218e061c2c3824051927e173410c8327044207c40f681e90a2e251c2d9859702d20fcc2db8239058a2534640805102910d0e4a7893f03e207a434f8c730b2d0cee19d884a8683257c45489530c46173c30b87ff094e09a43bf411d8042047206ec2c1127203341998c2f0dc61b9c4ab895501ba08e40148094867f1264240819306771c3442843378a1e148c16a4335927e03242c8894d0ad6054c4a3433192c611d44a986370c66147c29185170d3a0fd43258947158e0d645af8c2c865f199c197824d92a6258c126895e865f254c49f86150b9a149c29186e30d3a0fd42c889570c96251c2b78b98849b1ffc34d8b5f0c962b1a076c95f127203b4452850703622002067c0cf070d092e49d8003126224d4126825704960962193c93f03da07a44a385c516910c861a883570b0d0c76269819109020c56619895084bb0c244ac836b03620914405825d0dc608e44ab43098d522aa2182c35106ae23da181c9590ea61602180c431085e301a172c2e5086210bc4a6856717f2145428581d0809f1734027428d819e0a320ebc93b000624c449a81d685fb0e6431b863304b22aec150895707121b8c02286c885e72db410b412f825e1ff45f342d58c6e18d45e441c396f2091415f800f1146070a155c0cf0519013e4038263129a013c33941c38fba1f6c3ef894d009a070a105c0450082082a154c93b000624c449a8c1885470dac3cb41a592a606945b3429592ae1b8c4b181690b0e251c5af81ed158d0a3602a836b070d0a0e45485b884fb0cdc4ae8055059620c2134c7bf04d109e619b8953038a30bc5b68abb042d06864a985c9128e258c0f685730ac60cbc4b085cd127e01b44ae8249019e0b2c0d08c5b12a213d4619848104eb17244a3896303da15cc28d800d1582134c5af81d084e725741658953019e257c02a837b072e0e6c114826917621492124c95312ba015406782cb06f60e5c113403f92ae08e4162893b000624c449a827f007e0a12014c0290cf102fe4ab8239058a24ec0018931126a09fc1428057017e09bc12d8249017506de4a981e9044e06dc4a7856f0ad62e644a3426992ae08e416280170f822e7413f4251865e257c4ae8055019e0b2c1b5837b01ba0e7440081af8fba1f6c0d741c38ef2070c531422f92be01544b18a65045e2d7c3ee8ac709a614b4123c4811865064e24c8481109503f64ae8961066211d428684c3032603f207ac94d01ea055431b863505ea05244ac804f0d5231020c9c1930939087e39e873a842f05a44a34207859601544b1800f116e173c5af84d3031a0544349894711da05a43e2823915c2015c13f41f992c204845cf80fc83eb24dc49989571906039446841dd931619ac49b89330c6e1a8414a8a7a83b71b644b441d788ee11b43d141d18c6e18cc6164063831a07a4349403592ba2554165805506d60e0c231838d1166173c31b86350cd214ec333894d12a200d430280dd12b2141c3ed86d70f4e142c49f846500c500d601b803514e224fa07bc93b000624c449a80f681cb03944ab41cd98d205aa0e5c95d00aa0e0462d836b05822df44ad41c195e21dbc38141b3929e2544324872883631f740d7c7df0ef225320cec96312be072409084d2833724fc2e58a91033a053429d859882e715b44ad41179522257449b89330c6e1a84286837b06fa258c1ab8351029a194c47b866b153a05cc1b7873a81cf2a4449b8933082e107c20d896312ae161c32987451539011e4af895d059e003428d85c7022e011c4a340a5929e01e4073819b08fe252405241ab8dde13ec323864d07c9067e4a7896b127d067637784fb0e85065649f88a50b9e1a7c1d28667129a11cc4a840e38b9e257445b80e282ef2aec4ab416992ae18dc31987c50f39059e3d28ae082a306340f6869282732564353850916b5045e4af806d0a362ea421f812d151503fe4b081c5013d03b66178325001e318406e405586ae0152072c7451905038e49b89330d12257206ec6e7005d03565c9893e819324fc2be8b58818f255c4ae896306a618dc31985870d921ba4280875c80d701ac4ab405586a20d4c02a40b58dde1bc42e785cb1752087a035c7bf10d1018e4ae812d12aa0b2c0038937126618dc31985fb0706) (ReplayFast.packedGroup 6 0x2db42518275128e005c4a88759010a02240c1895b0d5a08b45be8161075e24fc3e2811d822e2e4a00bc0a712722574066896512c20cf44af81cb072e071405a896316da251c27a847504ea130c25180270716026403b841101361cfc17d8399071a0e741cd805502461bfc4ab82c7002e05840ab893f066a25342878672802f2594417818b12be24e40e286a10c6a08a400b80c30fba1f6c3ef894d12b20134590895b012a14e438187770239048e4b2893912c20cf44ae80cd12be072c27a80a712c611d413a81c50986128c01380b50716026403b841101361cfc17d8399071a0e6c1cb80550fda005c0918157127e0cd44a6850f17f1005e4af8027127207144b18b6d128e1f8c4ab8965105e062c23a827501aa24ec11482270186074c126895517261b9c49f8a6507a6005c057c4dd08ce02bc045801f092a045424b836e849b255c0138939067a0f8449f83af064e005c27e80bf066d02d64b0895d12ca24e419e80cd12be072c1c5873f07320e6c2618055014e173c45280b501c203fc0bb89630c9207045c987ab06bd070649c833d07160bec0e2893f02c20e0205ac96512be22942e7896112ba24e419e80cd03960e2c39f838d0736015405380270a0e256416080b50c9216e44ab81970e520e944a8894d02ae01341c480450082251c348856b0ae21d7c49f419792be147c293835f18a902d64ae896512be009c28389590582258406a8939067a029c0e280cd03960e2c04c80770822026c39f839d0736130c27a80551276000c49889350d4218d44b18475094602d44a88759010a0244044848f090e256c3818777032e134c1d884d8832f000c49a89311276094c4af80270a0e256406a88a50b9e18d40f681e1128e02ec37f895704de045c4aa824f0dce2a5c156411783c2009c1f0803f16be0eba05ac96512be141c4ac88a50b9e24e44ae80cd03960e2c04c807701360e64333818b105e00e41288093080a2e4c2ff80dd17c603ea01cc667126e24cc350863512b614d429c80390e06175c3b7896915fe1a7a053c93912ba03344b0833d12ca254c053803700be01840198031185e255405a893f12be03f408b8963033614642938141025a316c2618463062e10fc13b894e822f257c49c895d019a14343cf8aac81fb25544a9893912ba033419e8965004e090439b852712ae2a4408b819b06a213d44b184750f3e065a053c953127225740668961067a029c0e0804703ca03f44a7873f095a0c5a07ec961014e254c49c895d019a0cf40e0804703ca0b3c4b280fd12c6226c32486930d36144428c85270cd204b44a68c5b02b204fc54140fd92ba0b3c4a98939019a25844b280fd0a1a25442318667181610fc1d48be7128e149c1fa41e592ba0b3c4a98939019a0cf44b2802704820f541eb85270a4625545ac8a91022e14ec27a838b03ca326c39f41c1814e254c49c895d019a258419e896507da016402a85cf114a13d41c584c3071a0e441cc873f02ee070432488af0d3614440a08c450cda199c334853b05e225444a681ad02b204fc59e82f514d907064b28953114a173c4b083ed1272258c23a83a7025e25442698667187d029e4a9893912ba03344b0833d12ca000449b86a10c6a257c0e585cf114a13d41c584c3071e1cfc19780a70c9222bc34d8b8d0aae199c069895100fe06b40e0895a814f259449c8961067a2574066895f03960e6427a838b09860e3c19781770e7e254c45285cf126e24cc4b18475074e0b640538951127e20bc3338b930aaa1a6c12682cb188a18e43d58b2b15c218143ef82ee865f258439f896512a6257c45285cf004e0cbc32488af06631a6c28f853b05262d62197c02712c21cfc4b2895312be22942e7896308ea0f8c4a8866706620a4c19a832e87c7258439f89531272033419e8965126e24cc3508635035a2b7404d84a312b6024424787030eea1dbc4b48b8c865f258c4b2895312be22942e7832e87bb00cc01883dc876b1ec449f41299272032c17d894f1276000c4988935127e06fc04c809b021e0444113807701b60ed409480e9003e03c21eec47112a90cee49c833301960bec3ac894f12b6204419d43cd92a61bbc27d814d0d0e147c4c943c98032251a1e3c9550e2e16221e2c44100ce0b2405143bf8b8e2a1a1dec53701a50c1e1838938867324e44b081cf013d0c1e1ac861d006224fa125c93900660ce4065825704960ba44ad809910520c1a16ac8ef0f4a2fea142c5cd0e6624cc49e8b6f11ba16d4315427f83da251c2e4843b004e24ec0018931126a24fc19383af1726148c28784fd0fe21f141e683c502d20b5411c827f00520a1401d8b88875f07b44a381f1127e0c9c0f48c1681c7254c2b082cf059a038c392895486d70dac1cac08f06260b7c05041c992c607241a9895c80cf11240338446870b0f5412086e512a90e0e49c80cb0c16184c4a7893f05f6079c0b08ba486df036c074427d92be22a42e6836f12bd08864ad86a10c6a0882060c95d1272071419e80cb185e09f4165838b0712026404d80c1003a01dc04a4381927e253c49c833d0716130c1c68099103630c40cfc07b02b7036c2f140e192ba24e44b081c5067a032c617895504fa0b2c1c584c30732095c04c82e90939002e4af88b70ac224e461780cb12c20cf40e2896301fe12b404c807b097205dc25784f908ea))) ((.seq (ReplayFast.packedGroup 6 0x24e46178961067a009c02c80cb038a09cc40087ff16c200a43ed87df0f861f043df894d00d6251c0ab804d057a010425580ab055e026404d828b09460a5617382e90e810a2e59080a6823b24e461780cb05f6253c4518001126e1584324869f0e5219ac442895101a615fc1104029805225844b184751272009c02c81c50196259400b895f16f2228c0078c2f067a24ec0018931126a1ffc5b08b5f129a055c0268281023a128c25b84f9095a12bc25c84bb095608a41138b6d05f6026404d8411008a08141068947129e01dc04686ff02e613744aa8b9316c61c5c49f895b07a6022c00c80bb022a131c26580f68503258c49c80cb12ca2de400782bf057a10940b4808d128e2db40f68b3a823b259400b895f16f2009c5b0894d009a01640ab89631146003c3ff8b5f005224e44b081c5019630bc19e811d046a0994145838b015608a41138b6d16ce0114102820f041a251c4a8808d0dfe05a4417803b02e625545c98b630e2e03ec38f895b0bfe0a340fdc53d0a5600143ad8b1a82e7009c49c833d07c202fc49f84fd064d04764b2801712be2de40138b61129a013402c81571146003c40087df0fb600a44b1893912c207140658c2f067a026c053848b091a101459080930116254415b82bb055e08a41138b6d008a31ec4a3808d01f61bfc08e402992c2258c23a8939004e01640e280cb12ca005c4af8b791146003c617833d0ac2173c28388010ffe2d845af894d02ae013401484a309f212cc043808d022f011421282bf0955021e4a6815712ca1f7c2e7896308ea134c0ff821b00c61a7c5c98667127e0bd44a8402992c2258c23a89650fbe0a0400b856112720714065802716f2228c0078c2f067a24dc4998029010e0afc15e8955172610944ab8169169e07ec07d808d0e7a1d344a3895b153e07b4245848d09a625442ff84e30126026a043c96112c611d44b287df050200a400b8b79129a01340ab85cf0ac224e406588a3001e30bc04384e30156011404684d300c607fc4aa869f03f605ca031c475004e0f84031408d86b60d845a7408792ca005c5bc894d009a055c2e7856112c2258c23a8939038a032c4518c2f067a026404d841100ee029c1968093010e15b42468485164225442ff869f09e60ad407d83f303fe2e4c0a484db07a2081404640298b9e258c49c8961038a032c4b2801716f230bc19e805505822424067828d06ea0db44ad80a717de026c3c3871709c60994145829512aa2b1c47a82390052045a140c965002e2de44a6804d127225840e280cb185e0cf41c584c3073a026c25180a7065a024c2b6848d164225442ff82bf172603ea053c001126e1a8431a895b0eca20b438185390779016600b896512be228c0078939185e258419e8001126e254c2b085cf00222b14400866703ba19ac442895112c6034c0d684750442023c2b6858d0135005e49c8961067a259449d8003126224d44ae80cd014e071400b805f00c200ac0128c2f12be01d402c812312c602d40efc83106fa0d441ab834b06aa255c47b88870b0e0db44a3879b0176115c0ef8226816b257c49c8961067a24ec0018931126a130c23182e3093d01664b280a71272005c617807512be00c449f803312aa0094015806100be014c01b805712c207144ae80cd067a009c12083cb07861cdc2b18b490a2a1a944ab895906a2316c1cb838b09860e741148059129e11e418f84a30186060c4a8809506022c8202cc4630986257c49c8961067a259449d8003126224d42b5856f128e101c20d87a303ae110c2518301090e254200bc93912c2029c0e2895d019a0cf400b82cf02ca02d402c812312c60704418827786a20d5c4ab85870f36113c262809905ce12720e0c96312ca01d44b08939067a06644a78165038a24ec00183970716130c1c684630452089c04d8411093e1274220843f07ee074c0c1865908ee11b41dd83ad02520b5c4a882e5083607f2091c93912ba03344b0850d098603fa02cc0a712c224e419e80b50332253c00b816512ba0b3c0e280cd12ca1a8431a805900aa03841cb838b09860e6c1cc86e70132026c04f849f093a01ec4b1847b05d20bb444b81230452089c0c1865912a207042f3882f1726173446b87ab14da311c2fb826904be1cbc43b880b061a21f4381412391de19245c981c0816b029c00b816512ba0b3c49c80cd12c20cf401383ed04820f541eb8523001a255439b893f16921a944ab895906a203e41c5839b08c61cfc2b5894708360104221828105360e2200bc93912c2029c0e2895d019a0cf44b2895f03960e5c1c584c307321cfc05a801701c2127c07f817712c600b411381230cb217340e0402d92be225c0ae8bf10059048e49c895d019a0cf40e2896512be072c1c5809b0e7e0e5c1148227030619640e087ab0245005e05a895f014e258400b824d04e714842e68293127d09364af8965112e009c49c833d12ba03340e5839b00aa16e44ab82c7045a24fc5c98269049a1e54292424d92be2e4c4b288970b7224e40e2833d04e6048a116c02712be225c2dc89570526148c28787d90f7a310c3ee8947129a0134375412392be259444b85b912ae257449c833d019a072c1c5873f073601545c9826904a2082c0604017804e02d449c895d019a258419e80a7038a25944af81cb0716026c1cd84c309ea0e5c02a896308ea) (ReplayFast.packedGroup 6 0x8dc08d82b30452026c06c867d014e1fcc246863081b32de416188a3001e0c2440584350fba2534026828a81a3013c49f8961127200a40e2833d002e002c1c2849d08da00b46178199129e206c24f806b02ca032c4b28b79058624ec0018931126a251c0d4804101a2178c03d80990236113c0558c310222112c02483c108560d72025c1810095034649f86ef09f624f406d8576809f25944b08017001600a41c28939067a30bc0cc894f005a071424f80591036027c035816501962de416188a3172608e406c894703520104027822904da115c068823281b3253c49c84fb126e1f0460788710ea2035e3a387ce809f2e4c11c896516f20b0c49c8c2f03520104027809b04ca113c05580d184be0a84225404f97262de449c8c2f014e060c1228951009e097a02cc8a3000224dc2b085cf0c92245434f87290cd615b40698220805b005c4b0800b070a24e419e8c2f005206644a78165038a032c4b28b790586003c49d86ef000624c449a896308ea048407f84b7095a12bc25c84c50132026c225807700f610b4217802d03e207b44a3816905e2036449f8c3115ca036c00f8483021623e4462822902fe0342016c939095a1044065809b09f212dc4b184d30462136c1a7808d0186076402281f28053002c4b2801716f20b0c4518939185e25841c2833d000224dc4a985610b9e001c56286710cce0774335894d12a2034c4b18159085e0edc0fc848f0441002e00b893912c20cf44b2895f185e003c5bc802900b2032c0e28199129e002c035811701ae12dc25c82f1005a08a411381d30cb205742e687ab0231057649c8961067a12b404d80c3013201ec03b8411095e12fc15e894f12ca24ec0018931126a24fc618811101b6007c0bf874b042a025405d895108f62064168834d0cee0bdc108823f009a049c255411992be2de403582bd127230bc5b08643129a251c02680410955035e08b8965002e257c5bc800b00d60af4014896112720cf461780590332253c0e280cb1036035c03685cd0b92170c49f8947129a01040268119015608cc6188099044e036c03d86590e95035e0058059002e257c007896501ae05740ab89470cbe253206bc9651272258419e801700b207140058029093e076c24e811712be01ac0658c2f040e0b9c04c823504ca089c17887ab01ad081e4b2893912c20cf400b8059038a002c014849f03b6127423b895f185e06644a7881b022e2de403582bd019624ec0018931126a081c49f80d7044e08d411b828f0132026c1568c31022201dc174801f0cae036c1e081d7024e251c138813d881a0a1a06bc93f001624e44b0833d0052257c61780590332253c0e2881b093a127c08b801700d6032c4b28b79001e1ccc499893d0cb20ab411a811b045230c408881d301b606042f489510bae012c4a387c114ae16c43ee85a1027a2532025c96512a219dc15e893b000624c449a804101ae02ac0258049009a314a156c93f12be2de403582bd129e003c49c8c2f067a1bbc27d893d0132026c03b807b014e178c0458489061a0c2c06d81d7021e15dc13882b30e4e295c3ef82ac840f25945bc806b057a24e40658c2f17261eac11c82f104da09941488229013609a40c180a70416013c4a841db92be2de403582bd1272032c451800f185e20045b086430fb61f7c4a6894702ae013402080ab055e0a2c04d4117802e257c005806b0052258449c833d185e01640cc894f038a032c4b288a30ac2173c32487290d3e25441db854d12b608843838af101731c5c25c82f0801700a44b08939067a257c61780590332253c0e280cb12ca005c5bc88a3001e24ec3778003126224d449b893312c603fc25b84ad095e12e426180990136104403b807b00162db44a38169057a0bc408b87ab127e058408781110452089c06d817f003e030c0e981f109061d2c2f58951012a02ec38f86f90bae0a3405c8b1b0f1e157c2a1411792c6257c00b800f00b224e40658961038a00a407f84b700162db44a3816906b60cf461784b905e212b404c807b013611d427c8275097612bc0cc894f12ca2de445186ef0ffe2d8437f8b5f129a134c0ab81f103c208a406180d9127e30c452e80db007e120c38f8b6281b325844b184750dde00246098c470dee2082005c93912c20cf402c81c512be30bc065802912c603fc256809900ee104404d847509f209d425c84af096e06644a78965002e2de4451800f126e24cc2b0800b022e0a6c11882070426030c15f82c1057a1a7c5c98169127e2b94618894702fe007c06c81db01ef000c49a8931127608544b184d309b2102c0ec80bb0422131c07b429b82c205740ab893f128e25343348b6e840f15844af84f904ea12dc4b18939019625945bc88a3001e24dc499823104261a7c3228947040e01540edc361011a2c6c0ed420792be13e413a89631272032c617896509a62b045af880303a21f74022894d009a12aa08bc939185e07fc0f68195128e1eac1788168801725844b1847512be016449c802901fe13e413a80cb12ca005c5bc8c2f16c2002c4a6808d02ae013408b40598052005c4b2895f1146003c49c8c2f12c20cf4000893712a615842e78007158a199c0ee866b12a2034c4b181ad076e1c1c23a809f12b6088427c84b909761d9438b888512aa0bc44018957040e06d2014c965002e257c5bc88a3001e))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x2c4af889d03da251c37f8957058e078449c80cb0102072c1c8839b07160e5c02a8c2f10021ffc3ee87db0fbe25344ac8157009a1b041c4895100762094028809b0452030c06c895517261b3c07d80ce81b324e406589650016257c04081cb07320e6c4ae8055113a30bc12880bf0d9e256a028c939037e24fc0288b9281a3257c49c80cb12ca002c04081cb09ea09d44ae802f185e0e2c437894f00aa22744b181f109a62d7c59b87ff0fba148c37186e7129a255c4aa8157158209244a381bf0af62d22017c93912be30bc1c5886f129e13d402a80cb12ca002c44e808112c6173c28389590582005c06884d316be2cdc3ff85270dce1a7c4aa802f0cce19ac444813a81a32594005895f113a13d44a780170a0e25642e7839112c6089410d80d116be2cdc3ff862f075e1f7c29382f5053e1a7a068c9390016257c040838b185e032c111809900f601dc2e78965113a258c0f689470dfe026c10d822503c213d44a780170a0e25641cc839b09ba034429386e70d3e255405f8667010a2542068c95f0b9e259444e86ff12ae141c4ac894f072224e40658c2f1276000c4988935001224dc49e87d30ffe1f743ef894d009a0e240a4814b003e0ffc08f85a50486230446f88bb0bd6236c2ec88250cce062435f8890815b22740408939185e009c240833f186604c2043c9390052032c4b2800b12be02040e5839907360e2c27a839712ba015444e8c2f004e258c24d82730136026403b808716da251c37f80ad03c2013c291850f10021ffc62187dd16be25340ab8b6704522544061882502e625545c98c2301f61c6c067cc7b0126256a056c9390196258c4b28227158e055c5d78b36810f257c139896308ea24e4014895d185e032c4b2800b0102072c1c5886f129e13d402a889d004e005c0438293009e24fc5ac822f0a76315a043c965004e257c28389590016227449c8029019602040e584f512ba01544b18475185e0e2c437894f002e09cc1c8851f0a460e943e987ff16be021a027c02705260c9a014c9650016257c44e802712c624e439986ef001224dc49986370d42254c2e7802903c62c1400785610d062d843ff8bff00222b140c68b5f12a214b4335887f11122214047804f109a21443908481103a19144b4821f0fa1013e013800b17f6020449c8c2f12c611d424d83e101362d642718517011a134a014c965004e257c4a9850712b2173c005889d127230bc4b1895d019a015416080b709ea0e2c1c88049031a00a44a787230e0225445af8c6317fd01264af89530a0e25642e7889d0d261a6c28f85270cda199c334853b16b21f4c4a8894d0fbe055417a402980522594013895f12a6141c4ac895d058201540058939019a02dc231839d09ea173c44e89630c8a005c5c08481067e21444ad88850bf62b14076877e80532594013895f12a6141c4ac895d058201540058939019a02dc1c584f50b9e2274617896308ea1cfc00b83310d25005e4af85cf12c6192c32284d3128e2d7c21087ff0dc6255a005c9651272258419e801700160e14014804f098613140568049019601f40b28075059e10fc0d4812101460d441c3801d00660f1c4ad83670605007625b893912c207140658227128e196c1d686ad03a612bc256833d1276000c49889350132026c20881990e7e04a403b81fd0b8a0804105801d09550126056804f098a12b4014801712c2002c1c28939067a25944a983bf0092001c4a3894f02be06a403c81bd087e018404c40ad809e131427c8029002e2584005838512ca258c0e484750242134c03380ad00fa0594167843e815b254c2b088a7031a2a4402e800d0a2604fc4a6404f8052005c4b0800b070a24e419e896512761bbc00084fb12621bc449a8009126e24cc49e8317129e00b44b188990092032c03e81c502ca01d4167849f093a206c23b846d0e72013c04f8033005600942c483c7081e02d43c3895b12fe21d424482a9130e215c42c88c307ee280c51f8457131e1ab411381d3132226644cf89a5135a0d8c1a58386813f25841c2894f12c624e40e2804f08da11dc4b2807d059e01d40b280cb11320cf449d80030382033c04f8235089e1ab411383c5087e0fdc0e9842d085e06a41d682d70756253443881fd0cf61e1c0568a550421027e49c80cb12ca026404d82e7013d033e16781651272032c4b289590b021d9c3538753039a113c1a8809b013f033c18580a6809f259403e82cf00ea059449c80cb0cae19644a38227035229f2024c8991272254c2b08649151a017434c800d00da144c2e58413129a19b4333813f026a2542016c96112ca24e407f83a705b2254c4a8893f0ac21742014c01712c2002c1c28939067a2594617800f16f20b0c01480cb038a06640b2894f005a01ac02484b7095e12e4178804f0452089c0e9865902ba01665c98c470472097c38b824512b5013e49c85610c9223bc5c981948093005c016806b12c2002c1c28939067a30bc0148199129e07144b28b79093e127402c804901a21724027404982ca24e40e280cb05860e1419e86570cb2251c11381a9008208d422b844b04660264215842d009201dc0eb404f92ca258400b800b00520e1449c833d185e06644a7802d038a127c02c881b013e059406588a309f624dc499804f127e03443e08c5910e21d443a382990a5e1f3c2f180db021e) ((.seq (ReplayFast.packedGroup 6 0x259400c81e30046004402188fd0ac2258c01383ed087a10ec14b803b127e173444e8081127230bc06582fb015a15fc4a784d312a220943338c330d3e178462585970a7a153c2be8063111900ee021893f0b9a2f0c5fd81e316f209140078081127230bc0f081ed075e0c9c0f489470f8a145c2cb8169011a0fcc11c825b04ca09ac2bf803f12a208642be8b8a8033008c4b2800b0022010c21d83ed010224e461781650196258c49d8003126224d44ae81cb00aa0e5c27a838b073e0e6c1c6839107320bec056894f04ea134c26e81ed128e00ec01e895517261b3c49f895b079e06fc2bf8229013602644a886770126022c41285ff003203ec2c18114807b07b44a3843d0102009c49c83db127e09fc1d7846b0ff205a411c82f705f2205403d8c38807707c40218439113a009c10d803b07b61dfc1d2869f01ea0a7a01dc1ed128e07c449f832703d2147c28b85b3050a165a008c023004e258c005896512721ccc377895317522284014818d0076021c01e81e317f60a5c2b08325059a00cc49f8bff002201744a8894d0a5a023c0ac8b590b2e148c2878517014a15ac2b7813f128e1f5422181d108a62e62043c95311422ea40138be70f3e149c291895517fe01741ed852d16b100f6011803d0076072449c895d019a0b3c199837b08c60e841c584f512c6254c4b2800b0052063445080271276000c26b84d30e0211bc23e848103260cfc4a78851182a256c322882712a217ec4a3808f0626057c5df82e105be110c1dc873115920fec12a83a307d100f64ae82cf12a62ea40f283d507ae00dc07e403b92c6254c4b2800b004600a40c688a11752009c49c87330dde18dc3508c2f01020fb421d803b03c6003c14b8561127e2ffc0088ac512a214ec0478597035602942b585e1176e21443b1888510f61cec1a1880a8077008c21d843d07da002c0408939185e258c4a9896500520634450802712ba033402a81cb09ea0e2c1d0846309a6120419f88511866256c41389510bf60e52014c95311422ea401386930d36147c3bf853b07b62d62011c02712c6002c4b2893912be227401480cb010e078c5fd800f16f20afc01d813316c2008c3ed87df129a01541b0808d02ae013428c80d08077036401d89390052032c4af8963001625942e685c9127e251c0df8b6d046a13b40568274804725940058963004e00a4043803b01b203744af800f1272032c44e8b610ffe25345af81570046089c11a84ed015a134a011c96512be021c5bc802716c22534026802902ae258c005889d001e1ffc5af81330fb600ec06c80dd17f60afc0f182451272032c0408c2f1276000c0008931126a06fc0d1893f12a22f0c619848109a60b1427784f304c20834102825b036208f41d9823906e205a44a3803d016202ec1f5808b020e008a06ec95f16f22fec15f81e3048a003c49c80cb113a020461781e103da251c2e486ff02d204cc5b087ff06b608e43ef894d16be055c06e803f046a0994360825b12a21c945fe403f97f60afc0f182451272032c2bf809b080a25440458bfd007e1c9408040dd97f6003c0f6894702d208e41ad8081127230bc0df893f1786096c148826b00a1036601d896512be021c5bc802700162fec15f800f03c624e401480cb113a258c2e78507160a15845b087ff0fbe25345af8157009a013c03180dd09a6015406c40dd92ca002c013895f0b9e2c140278b61129a055c49c80cb090202b4619823512a2068c067cbe50461018e4b28b79129a01340ab87df0ac2173c0058bfb03c624e4065889d010230bc27184e909e60bec2bf81c3129e254439288250cce30cc067869f0bbe06fc10e8603127e0fcc0a4404f8ac2173c5bc8bfb057e078c122800f113a020449c8c2f031a07b434f89470cce22140b48951109a08e42bf8725020500ee4b2895f010e2de4007802700162fec0f189390052032c44e8081185e258c23a849b04e60f840998b610ffe24fc4a68b5f1786055c031803b044e033c35d84d3008a023201dc96512be021c5bc802704e62d844a6804d0052055c0058bfb07c224fc5e18963113a003c3ff8b5f02661f6c24d8475057e078c122893901960204617893b000624c449a81e103de07b402789470a2e1bfc0b4808d04721d0412d803b09de099415c84dd013610140d8834905a5018e4b2895f010e2de4013827316c22534026802902ae002c5fd83e1127e2f0c4b1889d001e1ffc5af81330fbe1f6c24d8475057e078c49c80cb010215844858063019e134c06cc361011a03463c980450ed61eca067c15712ca1f6c15f82451272032c617893b000624c449a84ed09c613bc27982310136101412d81b1040a022c1b885a880c71584007804f00c6145c0464087927200a406589650016257c44e8081185e009c4b1895d0396015427a838b10de253c04380ad005e09d406880cf09a62d7c59b87ff0fba1b8c373894d12ae25540ab8ac10492251c0df8ba70ea9033e49c895d12be30bc0658965001602040e5838b10de253c1cc838d072e22740f68947017e2d7c59b87ff075e0c243aa87dd002a05840df895903d2036c4a6809b04521d7c06180dc817f2594005895f113a07b44a386ff03c224e4065808103960e641cd838b072e257402a8c2f019e148c37386a9002a0c9c4aa895902c206fc05f809b018608a2067c95d12ca) (ReplayFast.packedGroup 6 0xe6c261838b09ea0e5c4ae8055113a30bc4b188010ffe1f743ed87df16be25344ac81570d8201344a8802303da02fc028894708ea12a404d816900422c841788083184500864b18019000a25940058043113a004404089390196072c1cc81770ffe2d7c4ae805509ea20043ee894d02ae0e5c3608951004602fc61786350c6609444ad802104f21c6c35e4023958e091c269402192ca002c0028043113a24e4617825112c6004404080cb03960e640bb87ff16be20043ef801907220e6c1c5839712ba015405f805104f2026c45e86b10e0d006600889650016001402180811272032c0e5839902ee0e341c584f5072e257402a8c2f12c600643d387a5127e0bc40b081bf02d2026c04c84110222251c0f6823104262cfc061817f12aa096412b823d0476008417480f6803324e400280cb12ca002c021808103960e2c4ae889d185e258c017847509022144619884b0e1a04c2002c01112c6002c4b28953000e2284002895f003204842b0805d129a00e4011800d0a2613842e585c70826080c09f82cd127e251c026806900cd008e0058019007200144af896512a622842b0805d129a0564008800712c61a0c5ff8695031a254401a802280730f7449c40358ac20b0c16482cf12b2255c3b381b4804724e44b281e3011e0c944af89630242072421f84f7089e1164269809b0142069c174893f17860d1a00cc0050392257c008896512a6001c4b1893912ba0ccc167837b08c6006402f803306fd00664b180050022257c4ae82cf039225944a9800712720ccc1bd84630752251c1cc80470032002c45089371266008c5f3879f0d8e2d7429384a112b22ffc34a8abd0cd604ea011c95f12ca002c4a988a100ce10fc0ac8163129a24fc02e87e70cd21ec428885190a4e1a6c17885bd0b4e074200cc00512be25940058953114200440038963127200645fd81210ac20b34019805d129a056421f80230b96171c2098203127e251c0268068804700144af800b00322fec166801112c604844b289531142158402e894d02b210fc22c844f09ee24e401981e3064a0724003868317fe06344a884d3011e11d424080a110960ba43928256803300140e4895f12ca002c4a988a10022001c4b18939126e24cc4ae8333059e0dec02384630752251c00c8be70f3e1b1c5ae852712aa12844ac8bff0d2a19ac09d80330c0900664af89650016254c4508067087e05640b1894d00ba1f9c33485110a3e1a6c2de85a316910016008896512a6001c4b1800b127230bc04085cf000a04bc01187a70f4a1fec3f987f7127e25540b182cd006a072c0f18b790ac2006201ac955059a254c2e7800b010224e461789651142001c49b89330c6e18d41cc846305e2112c0e8858705fa14642508bd88047258c4a985cf000a04bc0058081127230bc4b288a10022008c0f18bfb001e2de40718561048a2ffc562867112a219b44a681590b1604d42258bc31621008e4b189530b9e0014097800b010224e4617896511420044003895d0396015427a838b07220e8400b818d158e134c24088511866212c386882712a20dac4ad401792a6173c349869b0a3e311433686670cd214ec5ac8951031e2532002c9530b9e002c0408939185e00444b280170f4e1e9449f8955000a078c5bc8561057e006655e8bff0ce2099c4a8894d034e2cf2002c00b002e1e944aa87a7127e258c4a98011003206342e78081127230bc4b288a1000e24dc499863312ba072c02a8b3f09ea0e2c1cc8ae1037205dc12c825712ae253c31c8647176e001401182e905d6134c5af8113018e2ffc56280350275008e3d289550f4e24fc4a985cf010224e461788a1014202640d3895117fe209401c82451889005e008801912a6173c0058081127230bc4b288a1000e258c37780090a0e256400b802303c62fec5828b610ac20afc5ff8ac512a214b4442808f109a214439287210902207455e83730c79008e00b896512a6141c4ac8963002200640c685cf00160204450800712ba072c02a84f5073a0e640bb87d30ffe1f743ef8b5f129a134c026848110a2212c386888512b62b14151877e802f004400c89530b9e002c0408939185e2594450800712c611d400b81e30ac22ffc56289510ada06b40478aef0951005e4b18475127230bc4b2895d0396015427a838b002e1cfa00cc9530b9e002c04089651142001c49c86830d36072c3338669071a0e444a8894d00921e9c239893e8023258c005896512721bbc27d802700460044065804302ca30bc04083ed113a10f421d801903c62fec0078b79052e091449f85cd007600f402a835b06c202340b488ff0a3201144a38591017a1e4c1f2876b0ade0a94095894d026e0324092403d92ca002c4b180270046004402183ed087a10ec00c82970076059449c80cb007a00fc11a84e3063900fe01e89650016258c01380230022010c1f6843d0876006414b803b127e17345e18bfb03c62de4122800f113a020449c8c2f02ca032c17d80ad0afe253c269895109da139c277882517fa08ac12d8677047205a44a3803f008a145c095856f0b2100fe007896503a22d3c3f88146807b25940058963004e008c008804307da10f421d8019052e00ec49f8bc317f6078c5bc8245113a020449c8c2f11fa00f427182650636134c12d848105b62144619891512a2023c188403d8016))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x14640e840199272010c0408c2f01960bec4a78811112a0062010c08102ee173c02a8939185e225413e81950efe05040cb82cb02cd005e49c8043010230bc065838b05f6253c4088895004e005c48b801986760c5200bc0271272010c0408c2f01960e2c17d894f0c92173c408839b00aa22542838197050625641d2829b0e52255c160894d12a201340d1833b07120264116804100f6317c49f401192ca002c002889512a6006400883bf0ac2251c02e894d02a6005c4af81a9004214845d480710826080c0cd804d059201a421f402192a615840ee814c802f254c2b085cf03ba2b12008c9650016001400c893912ba0334008895f059e005c01380210a32149c0a0812d016e0e64011877f076a2b82011c93912ba0334005801112be0b3c4b280210a32149c09680b708c60e2c4a9855b000a006400b80270666011c44a81b902c6253c21f8649176e0eb45f381ba8043259400580050032005c013895d0022257c167895312720334199804709be129c5ff8947129e25440af80e716721c8a00cc953127200dc01980310efe066a00bc95d0022257c167895312720334199804712ca002c0028895002e008428885190a4e04b405b838b08c60064324869b0cd225340ac813f0881008600b895d0022257c1678953127203341998047000a002c4b284df094e251c00c815f01ce2ce200bc95d0022257c1678953127203341998047000a002c4b280290c9200641c5837b06a20d5c4ab814111fe09ec1ed819a802324e44ae80cd0666254c4b2800b000a225461785cf03960e2c1cd83910732004401387a70f4a2cfc49f895515c206e407281f51766253a008c05512a6173c49c8c2f112a004400c8649002d00664a98939129e1c8c0dc89510cce0f32008c953112a24e40cb834117fe253c3918950800b002c4b28939002200140658043185e020400c81e316f2008401187a70f4a24fc4aa8161037e0afc12283e7157a09b413282290afe043404d402392ca002c002804300322de400781e3113a020449c8c2f002218d45fd82bf048a008c0178abd04be1c944938923124204245fe884d0a3e254441387910ed60c3a017c965001600140218019001e258c0118be702ca2de45fd82bf03c622740408939185e0044132826708b215fc2258951086a10bc412894d0cea17bc44687690a7a17fc628857d1879008e00589650032078c002804316f22fec12282bf0042003c44e8081127230bc065801112c618d40118abd04be2f0c3928239021224fc0b4851f0a4206fc4a38b8116da0adc0e14023804225940058005008624e4065826d005e008c03685cd187a089a011c02f12ca002c002804300322de4007889d12c62d843ff894d16be055c0268022805f0ae425c82650032002c5fd802112ca078c0028043010224e461780cb0022258c0f680dd128e11d40e284a90b92026c18581af026500864b2800b000a010c00c8b7903c6020449c8c2f019600442b080210f4e1e9449f895502c206fc15f8abd04ca099c2bf809b032a25440498681104a17fc2fc80fa804300642b089650016001402185cf16f2003c0f1889d010224e4617801112c62fec15f8245004205945f382d5122e0964277826508b215fc2258951086a20943338c3311261a7c489891903fe136a010c96500160014021801916f22fec15f85cf001e078c44e8081127230bc0088963160a2d843ff894d16be055c026802100462af439288f111da21344418b2e804725940058005008600645bc8bfb057e078c0408939185e032c4b184ef04ca098c2bf804512a202342698475048d008600589650032078c002804316f22fec12282bf0ac2173c44e8081127230bc008896303e2088c027869f08ea23c42b68259097212a200cc00b12ca00140218081127230bc065801112c618d4319895d03960e5c1c6839908c605dc00c8165059e2f9c2258435004200bc01181ed128e17240b482f1006a1adc5c98c230a1e0cdc49f871b027e06fc4ad894d04522b6433d85bb0bf2254201ac963000a008c0f6894712ca002c0218011010224e406581cb073205dc00c816517ce118c4ae82cf089610d444e8021005e172440587c5185e05a4178838d072e015411c825f053a1f8419b894d064e06fc46b8229028a0442011c00b12c60044002893901962594021808103960084017839902ee00645f3816509ea0e5c4ae8055004606444a84021800a00640b2801112ca002c02180811272032c0e5839902ee258c5f3846312ba0b3c2258c2f11f200843d287f712aa0bc406382fd17690086002801900162594021891702ca004404089390196072c1cc817712c62f9c231895d059e112c21a838d09ea0154617802112aa2e4c3bf8c550d9e24fc0ca833712b606fc0ff8ad900462542010c0050032002c4b28043122e059400880811272032c0e5839902ee258c5f3846312ba0b3c225838b09ea015444e8c2f11de0bc40b4894703da134c26b846f09020fec1258850803300444b2800b000a010c04089390196072c1cc817712ba258c00c802f00420b041658c430a1e3152017c965008602041cc8177072e24e461780cb0f4e1e9449f82f1037e0bca010c0191272001406589650016010c04081cb09ea258c01081a108ea09d2010c0190022259400580050086020449c80cb03960e640bb8391073a) (ReplayFast.packedGroup 6 0x2db44a385c9004e25841f68035005e1b8c3e28a64806b24e40028001038e2574199896312c211d406589650396130c25183ed01aa00641cb8b6d128e1724617838b013201dc17d894f013610441c684f506a6009c49d893f0c4a058414983d3031620bc35682270a46030c0e98a6516be02ba017c9571272001400081c712ba0ccc4b1896108ea032c4b281cb0986128c06a8c2f0716026403b82fb129e026c1cd839700320d4c49d8003126224d45c9860907a225440d280890306121c4a687a30452016c3f040199272257419980050002071c065896312ca24ec0018931126a1a2c346868f00ea30bc0e583970716130c1c6830705f6026c04c8961129e11d425186070c2a0a6c4a8893f0112060c0c38ac307a604540f683c88003258c002896512a600044af81c90032001c01788a70ac200d431086170c1e18740f18105129e254449f80c508fe138c08d819d14b606342e0894c806b00044af896312a6072400c802f024215844b288a712c200b423a84f9098a0674033818d0b82253421782dc805f259400380051272257419982cf06f60e2c261830706710066000895f12a6001400c8385052e258430e893e8033009c00081c912be254c4b1800512ca24e449d8003126224d44ae8333019a0b3c1bd84f507160e6c183896104820f5423a83d70a4600544aa8737127e1e7c35289570c2a183426e84d312b2253c39f895103aa07dc18f8057004a02145f980ba8003254c4b1800512ca24e461788a50b9e0004003800b001e2de42b080190c42185c30e808103c60544062894704ca00a60b482bd00470bc439287a9184500664a9800b0ac2259400385cf127230bc0028961005a0cf40e784ad095e026403c894f012e0bfc4a6400b92ca001c49c8c2f000a257419981cb0716130c1ac83388003254c2e78939185e258c0028965004e002c0078b790ac2000430b860f0c3a02040f18bfb129e254449f8245057e11fc191829702da09941588b05128e070c0b487250c8100064a98963001615844b28b79001e009c2e788a5000a24e437784fb12c20cf40e7838508ea2c142838b610ffe1f7c4a68b5f009a000400880650036175434b894f031a0c7c010801909a6189c296835b06c22e4c0b488ff07c22dc2010c005127225840e7833d12ca13cc27c80178516128a000c96312a6173c4b288a5004e002c0078961070a1ffc5af8b050fbe2d8423a80051272073c19e8561000224dc271814f095a128c00b801912a2122c24782210a9a034c34b8541031a03cc1bb401992c6254c2e78965114a009c005800f070a1ffc5af84750ac200143068143127e06341f084d3084a023200bc9530b9e259445280050c0e18542ea8951127e19b407a401192a615842e78965114a24e461780050136026403c894f0c0e17544a888850122023c110400b804e254c2e78965114a24e461780050d4218d44ae8333019a072c1c584c306b225840e783ed0e7e11d404d86070c2a128c4a8893f091e0244047829312b6147c29187030baa2224400400592ca24e449d8003126224d400580050022032c0218c2f0102005c0f1806b16f20af400c802100522fec01182450472059412f826d04ca0a4417d857f129e25444088c33038a24bc4948411013602642028229044e022c03b81d30cb2080405d81fd069a1062014c96500160014008801700420064021806b010224e461780cb0f4e1e9449f82f102c206fc136826504ce089c04c8c3105f601ec4a788110cb2056a011c965001600140088017004200640218b7900d60af40f18081127230bc0658bfb048a08e412f826d04ca0bec2bf894f12a220444128c33038a026c049802300da17342e18c7d0451008e00589650022010c0408939000a005c01081e316f22fec122806b057a30bc11c825f04ca032c2bf895105f6253c4088c33038a026414884b90812076c13482e7095100860218b7900d60af40f18081127230bc0658895004e2fec122823900460fb414b893f1786008412d4023808601ac0138bfb0472078c5bc8245057a003c0408939185e18d4319802304ca0ac412d87250d7a147c29081c30265008e021806b004e2fec11c81e316f2091415e8081127230bc065889505f615fc4a7895110222094619885504e61c945b0864304b625344a38157009a0104131401980862de403582bd03c6020449c8c2f0196173c2b0801900462fec122823904be099417d857f0365008e0218081127230bc06587a70f4a0bc4132826705f630840ca401980862de403582bd03c6020449c8c2f019622540138bfb048a08e400c82d5122e0a5c12d893f0043099417d857f129e25444128b148033173c5bc806b057a24e461780cb02662d84321811d129a251c0ab804d008202aa00bc00b12ca00440218081127230bc0658005112a25740e58055072e0e2c1cd839d0732005c010817700461e9c13e8b930b9a00640b282cf04d2071449386ad101609741788bb1018201140b540238042259400580050022257449c80cb008602040e58017185e0e2c17d894f10220e341cb893f02c206fc1138099186219640cf402192ca002c002801112ba24e406580430102072c00b838b185e009c00c827307da093200bc9390086020461780cb07160bec4a78399071a0e6c324801702ee008448b80190f4e1e943fb819505e2))) ((.seq (ReplayFast.packedGroup 6 0x44b28897127230bc00284fb126e258419e81cf0022005c0358b790036032c0cc894f003e25443038609127e05840148339093e206c0108235023608a41138c310222074c025865901b6251c21b87c10b9216b443884ff01ad00a649f816112c224e419e8199129e032c00281cf000212dc114822703a619640ae40219272258419e8005039e032c04c8077013610440cc894f003e2544304893f02c2181c15e800112ca24ec0018931126a0ce424f849d014e11dc17382e9080a022c15480f1040208541388021046e0a3c61880db024e04f4074402184e20af4114822703a619dc32c81fd04220104206804d05120a1a00fc005127225840e7833d076e256c00f809b04ca12b4178849f0e2e295200fc95b000a24e44b081cf067a259404880a70e0e02e424f401b802e0044002893912c2073c19e800112ca225c61789530ac2173c0038019129e181c30a80970baa25444a6854d076e2cf44ad8221095e2bc200cc005127225840e7833d0ee1005e0088005127225840e7833d185e00044b2895d019a01540e583970716130c1cd838d0732026457e873f103605dc03d801701c2006400d893f0c4a0584618822701b6196421b401b8002259444b80051726173430487ab04d225444058b67175d006600b893912c20cf40088005039e25944ae80cd0396130c24f8c2f07161cfc04d838d0002225c345868d0c0e185414d8951127e061c088401792c2257449c8c2f12ca0cf406681cb07161cfc1c68011000a073c4a985cf05fe181c30a894d06f21f7404b851114fd0046002893912c2073c19e800112ca225c617802704e60fb42dc895700162de4204864316c20af43e18947129a01040a9804d0022032c0ed84ab0156128c14a809880230fb40008273004e002c204800f12ca225c49c89530ac20044066801b07b21a5c4368b1b171d00464b2800b16f209cc1f6802716c2253402680010c86251c0a988970b72255c02082bd0266001449c81cf067a30bc0558010801700044b28897004e09cc1f685b912ae24e419e8c2f000a25740668055058e0dec116838b127e1cfc30a824d12a500064b289630002005c005801912be010c03e86d5059e0484574802c8033002c00b8939000a00040e380cb12c62594617800f16f2006404081e3018a08d4132801f16da00a44a3401f927200040658005038e30bc00c800b12ca078c0628175023608d400b89630c2e183c30e894f12a224fc03c81e708fe0584118817102f2044200cc96500162de40078939185e005c0028001038e032c4b18961005a0cf425b84b900322db44a3816905e20af402c896500162de4007800112c6005c01684b7127200140e380cb00322db44a38169057a258419e84b9185e0bc4256809900f601dc0cc894f0136104426184bd095e11d4451893b0dde000c4988935001224fc31281610bba04446188229044e007c0c480db03a6030c33b81f1012a08542f2821101760a34410804d028a0dc4137871f0df22c5c1534019802e25840008939185e0cf40cc894f019600140e3800b12c600b4256809b09f211d413a84b9095e12dc007896511461a3430386150536254449f8111076e02440bf895b0e0e08c438b81ed05e2085a005c0170002258c4b2895d0016257c02182cf0245002e49c895d0666005c0028001038e032c4b18965185e002c0e583970716130c1cc8b6d01360ce40bb8947070603140b4895112b60bc4048871b0e0d005e00089650032005c4af8043070a258200bc019004e24e40028001038e032c4b18965185e003c5bc80170102078c5fd80c5048a0afc11a826500420e0c5b68951128e2d9c2e48169129a08e45b0825b052e11c2010c9390002032c00281c7185e005c00c896503c6031411a802712c6185c307861d129e254449f81e7052e0584067401792ca00645bc800f1146009c49c80050002071c065896312c20cf406a8273070a11d40998b610ffe1f6c3ef894d16be055c026802f0502005c5b68229044e1b044a381d3041a083c0f781e712a205a437f894f0c1217741ad893f01f60f841e9895516c61c5c38f895b00420e2c25682ab094620bc0fd85fc8043258c4b0847512720cf44b28b79185e001400081c7019624ec0018931126a026c04c808b004201dc26e80bb0996131c3d140179272258419e896516f230bc00281c7019608d415b84b7002e026a017c96312c209cc00c89651146009c00783850ffe2d7c23a8939067a30bc0028001038e00bc27184ad094600d449f83e112aa2d8c2128717011a256c269848b03ce2544303894e806b000400c8939185e00bc11a896504e6009c1c28b61129a055c00281c70196258c30a860d129e25440f380ce805f24e419e8005038e032c4b282fb0136253c303861512a224fc2bf809107c2256c383871712a900660138939000a00040e380cb12c6259439986ef12ba0ccc1a98019005e257c02186d5059e25841bd824107aa0f5c1cb838f0a3a148c00689550e6e24fc5b682270f3e255c3eb81b7128e07c42d6402f803224e44ae8333004e001400081c70196258c4b28c2f03960e5c1c58b6d05f6026c4a3894f0b9200bc44e8383018a186c4a8837912b624fc5b3809102c2253438382290fba19ec2dd871b0a2a25541ed8800805f00044b18019127200140e380cb12ca257419981cb072e) (ReplayFast.packedGroup 6 0x24e44b280050002002c004804312a6185c307861d0c42253c4a8893f00620034003800303c61584062811b08e6117c4a689470ad2204a001c965001600240218953001a001c4af80050c3a24fc0b189390062183c4a88617129e1884000893b000624c449a895d06660b3c183880502360e2c2278c310a06117c05b843f07ee037c009835306a20eb4213400d9272001400489650016010c4a9861d127e00c430789510c42257c14b83df07b625741a28955019a0b3c183871b0716256c05b832906090026005895f000a259449c8961067a073c004800d019601f403a86d5059e003c01980310056009449f80b500220f1c2c4895b0f06005c1a8838706ce25642c081390ea6253422b84c516ce0c5c00a40179272003c019800b00220f1c4ad8031127e257c4b2800d00fa0b3c36a8009000a25840e7800112ae21a4051879b0632131423c807f002b253c30489508023002c4af8965001a01f41678005127225840e7800f005601d436a8009004a02d4065833d000224ec0018931126a077a007c00b12be2594006807d059e01d436a8939019600240028961039e00040078011096e1314113843f09a206a400e80a28023003c49c800d0196002400c894f000a25840e7833d0016257c0008339093e127440d809e801f003c005895f12ca003403e82cf1272032c0048961067a048c0e08830801f002c4af8965001a01f416786d51272032c004800512c2073c19e8277000100360048005127225840e7833d0016257c000896512a6001c006805f00c200cc018802b004a24fc05a86150c1a253c4a88317015213144ad843f078e0eb44ae832118b50036004896512a6001c000889b000a24e44b081cf0016257c00c894f0c2a181c2f6893f12a2058c1db895b001a158400f83c70b82255c43482cd129a1e6c2288b3c801b24e4005895f000a254c0048965000e00644a78615127e058c4b0833d039e181c4a888050bda00044ae8047059e003404c811b07160bfc1bd894d06a20504342400d8016257c4ae82cf0012001449c8961039e0cf40008077016a0dec1a8835705ce255c2c3849d098a1e6a004c005127225840e7833d0016257c4b2802704820e141ea83d700de1454291800d002a25744aa893f0e6e1a944ab895906a203e41cb838b09860e7400789530dea1ab400b8053004a00244a78629063e11e418081850186128c59080948013002c4af8961070a25740028939039e0904037833d07aa009c291873712ae0d4407c8397001e254c37a86ad09860e2c1eb893f0c122544004831f08f21aca004c00512c2002c4af83d7127e182449c81cf0482148c007800d004e1654296838512ba01bc5e7833d09f60f544aa86a512b21cdc4ab835101f20e5c4a986f50d5a25441048001019a089c32c857912ca00540018935126224ec00b802504a6014c0e9839d09860e2c28e83c3001224dc31a893d0022256c1278713003602ec059807303d61f3c04e89470b3e05ec0c185d9094611ec2f2401b86ca0caa008c00512c2002c4af83d7127e18244a88001048201bc49c833d070a0f544ae80270a461cdc4ab835101f20e5c0e7800f12a6033437a82270cb2259400a8003126a24c449d8017004a080435681d30736130c1c5808f0916027425180730021005e4b0800b12be09040378939067a0e141ea895d004e148c39b895706a203e41cb8005039e003c4a980cd0dea089c35681d30736130c1c583d7127e259400a80011276000c49889350e7e1994208809b0132182432c89510112060c10084a3002311d4174841903f9003e4b0800b12be09040378939067a0e141ea895d004e148c39b895706a203e41c984c307160f5c49f8965002a0f2c00281cf1276000c49889350c2a18344a7873f12a201e418f8479004a128c078817d02e205bc07780ea801700040028965127230bc00880810016003c0358b7903c60af400b80cb038e03141328022802f00444b2800f03c6002c49c8c2f000200144a985610b9e185c307861d000e18844a78951127e031408d8b3d16f61132007c00b0022020449c8c2f000a25944ae80cd03960e5c1c5838d060e254c0e382fb0136253c305861b12a224fc0b083690451002e0088081127230bc000800512ca18d43198027001601ac0078b7903c62fec15e8239048a005c4a980cb038e031413282b104b62f0c392893f07be1af428f852103861f6200bc01112ca002c0f18b79004e2fec122800100d608e415e800f010224e461780051752158430b860f0c3a253c4a8893f06460a5c13282b10fb2096c39281c28017009c00880810002259444b8939185e00144ae800b019a01540e5839707160e6c1838953038e0bec062894f12b62044305861b1046254449f885316ce1c6c4a689550fba0f6c13485248023))))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem cert :
    (ReplayFast.runProg 6 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
end C6R7LiteralCase0

/- Direct consequences of the no-triangle fork hypotheses at five and
   six crossings. The final theorems specialize their fourth-port tests.
   No private replay modules or assumed exclusions. -/

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩

set_option maxHeartbeats 3000000 in
theorem narrowed (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) ≤ 6)
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (n : Nat) (hn : n ∈ [3,15,23,29,63]) (pn : Carries s q n) : False := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have facts : n < 64 ∧ odd6 n = false ∧ 18 ≤ cube.countP (near [0,12,48,n]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : [0,12,48,n] ⊆ d := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact p0.port (by decide) h
    · exact p12.port (by decide) h
    · exact p48.port (by decide) h
    · exact pn.port facts.1 h
  have u := h.cut [0,12,48,n] sub false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact facts.2.1)
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def Triangle (p : Path) : Prop :=
  ∃ u v z, Port p u ∧ Port p v ∧ Port p z ∧ Near u v ∧ Near u z ∧ Near v z

def square : List Nat := [0,12,48,60]

def outer : List Nat := [7,11,19,31,35,47,55,59,21,22,25,26,37,38,41,42]

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.noThird (h : Sheet p k w d) (nt : ¬Triangle p)
    {a b x : Nat} (ha : a ∈ d) (hb : b ∈ d) (hx : x ∈ d)
    (ab : a ≠ b) (ax : x ≠ a) (bx : x ≠ b)
    (pos : 0 < overlap a b) : overlap a x = 0 ∨ overlap b x = 0 := by
  obtain ⟨u,pu,hu⟩ := h.port a ha
  obtain ⟨v,pv,hv⟩ := h.port b hb
  obtain ⟨z,pz,hz⟩ := h.port x hx
  apply Classical.byContradiction; intro no
  exact nt ⟨u,v,z,pu,pv,pz,liftNear _ _ _ _ hu hv ab pos,
    liftNear _ _ _ _ hu hz ax.symm (by omega),liftNear _ _ _ _ hv hz bx.symm (by omega)⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squareData : ∀ t : Fin 64, t.val ∉ square → near square t.val = false →
    (overlap 0 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 0 t.val = 0 ∨ overlap 48 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 48 t.val = 0) →
    t.val ∈ outer ∨ (odd6 t.val = false ∧ 20 ≤ cube.countP (near [0,12,48,60,t.val])) := by decide

set_option maxHeartbeats 2000000 in
theorem Sheet.squareOuter (h : Sheet p k w d) (hi : k ≤ 6) (nt : ¬Triangle p)
    (sub : square ⊆ d) (x : Nat) (hx : x ∈ d) (nx : x ∉ square) : x ∈ outer := by
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have notAdj : near square x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a,ha,adj⟩ := List.any_eq_true.mp (show near square x = true from by cases t : near square x <;> simp [t] at bad ⊢)
    obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
    exact separate (fun i => (p i).1) (fun i => (p i).2) h.good.2 u z pu pz
      ((adj_pack _ _).mp (by rw [hu,hz]; exact adj))
  have noThird (a b : Nat) (as : a ∈ square) (bs : b ∈ square)
      (ne : a ≠ b) (pos : 0 < overlap a b) :=
    h.noThird nt (sub as) (sub bs) hx ne (fun e => nx (e.symm ▸ as))
      (fun e => nx (e.symm ▸ bs)) pos
  rcases squareData ⟨x,lt⟩ nx notAdj
    (noThird 0 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 0 48 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 48 (by decide) (by decide) (by decide) (by decide)) with fine|⟨mono,large⟩
  · exact fine
  have subs : [0,12,48,60,x] ⊆ d := by
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact sub (by simpa [square,e] using hy)
  have u := h.cut [0,12,48,60,x] subs false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact mono)
  change 20 ≤ cube.countP (near [0,12,48,60,x]) at large
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def fringe (x : Nat) : Bool := [1,2,13,14,49,50,61,62].contains x
def common (x : Nat) : Bool := [4,8,16,32,28,44,52,56].contains x
def farOdd (x : Nat) : Bool := outer.contains x
def wt (f : Nat → Bool) (x : Nat) := if f x then 1 else 0

set_option maxHeartbeats 5000000 in
theorem squareCounts (l : List Nat) (bd : ∀ x ∈ l, x < 64) :
    l.countP fringe + l.countP common + l.countP farOdd = l.countP odd6 ∧
    l.countP fringe + 2*l.countP common =
      l.countP (adjacent 0) + l.countP (adjacent 12) +
      l.countP (adjacent 48) + l.countP (adjacent 60) := by
  have tab : ∀ x : Fin 64,
      wt fringe x.val + wt common x.val + wt farOdd x.val = wt odd6 x.val ∧
      wt fringe x.val + 2*wt common x.val =
        wt (adjacent 0) x.val + wt (adjacent 12) x.val +
        wt (adjacent 48) x.val + wt (adjacent 60) x.val := by decide
  induction l with
  | nil => decide
  | cons x xs ih =>
    have a := ih (by intro y hy; exact bd y (by simp [hy]))
    -- Identify the bounded entry with the head of this list.
    have t := tab ⟨x,bd x (by simp)⟩
    dsimp only at t
    have row (f : Nat → Bool) : (x :: xs).countP f = xs.countP f + wt f x := by
      cases h : f x <;> simp [wt,h]
    simp only [row]
    omega

set_option maxHeartbeats 2000000 in
theorem Sheet.saturation (h : Sheet p k w d) (hi : k ≤ 6) (sub : square ⊆ d) :
    6 ≤ w.countP fringe ∧ w.countP common ≤ 1 ∧ 15 ≤ w.countP farOdd ∧
    (24 ≤ w.countP odd6 → w.countP fringe = 8 ∧ w.countP common = 0 ∧ w.countP farOdd = 16) := by
  have o := h.split odd6
  have c := (h.capacity.2 true).2
  rw [show shade true = odd6 by funext x; simp [shade]] at c
  rw [show cube.countP odd6 = 32 by decide] at o
  unfold cap at c
  have outerSize := h.split farOdd
  rw [show cube.countP farOdd = 16 by decide] at outerSize
  have sums := squareCounts w h.bound
  have a := h.degree 0 (sub (by decide))
  have b := h.degree 12 (sub (by decide))
  have c12 := h.degree 48 (sub (by decide))
  have d12 := h.degree 60 (sub (by decide))
  omega

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

-- The stabilizer of the four even ports has two types of extra port.
-- A translation by a corner and a swap of coordinate pairs, or of the
-- first two coordinates, suffice to send these types to 31 and 21.
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def pairSwap (x : Nat) := [7,11,55,59].contains x
def lowSwap (x : Nat) := [22,26,38,42].contains x
def destination (x : Nat) := if [7,11,19,31,35,47,55,59].contains x then 31 else 21
def trans (x : Nat) := x ^^^ (if pairSwap x then 55 else if lowSwap x then 22 else destination x)
def perm (x : Nat) (i : Fin 6) : Fin 6 :=
  if pairSwap x then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if lowSwap x then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else i
def action (x : Nat) (z : Word 6) := fun i => bits (trans x) (perm x i) != z (perm x i)
def pre (x y : Nat) := trans x ^^^ (if pairSwap x then if y=12 then 48 else if y=48 then 12 else y else y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem data : ∀ x : Fin 64, x.val ∈ outer →
    let n := x.val
    (∀ i, perm n (perm n i) = i) ∧
    (∀ y ∈ square, pre n y ∈ square ∧ ∀ i, action n (bits (pre n y)) i = bits y i) ∧
    destination n ∈ [21,31] ∧ (∀ i, action n (bits n) i = bits (destination n) i) := by decide

def Normal (s : Fin 52 → Bool) :=
  ∃ (q : Fin 52 → Word 6) (y : Nat),
      Good (fun i => (s i,q i)) ∧ ¬Triangle (fun i => (s i,q i)) ∧
      (∀ a ∈ square, Carries s q a) ∧ y ∈ [21,31] ∧ Carries s q y

set_option maxHeartbeats 4000000 in
theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : 5 ≤ jumps (List.ofFn s) ∧ jumps (List.ofFn s) ≤ 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (p60 : Carries s q 60) : Normal s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have all : ∀ a ∈ square, Carries s q a := by
    intro a ha
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have sub : square ⊆ d := by
    intro a ha
    exact (all a ha).port (by simp [square] at ha; omega) h
  obtain ⟨x,hx,out⟩ : ∃ x ∈ d, x ∉ square := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ square by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a,ha,e⟩)
    rw [h.size,show square.length = 4 by rfl] at small
    omega
  have xx := h.squareOuter count.2 nt sub x hx out
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  obtain ⟨invol,kept,dest,toDest⟩ := data ⟨x,lt⟩ xx
  obtain ⟨inj',adj',lift,nt'⟩ := transport s q inj adj (bits (trans x)) (perm x) (perm x) invol invol
  let q' := fun i => action x (q i)
  have take (a b : Nat) (pa : Carries s q a) (toB : ∀ i, action x (bits a) i = bits b i) :
      Carries s q' b := by
    have pb := lift (bits a) pa
    change Port (fun i => (s i,q' i)) (action x (bits a)) at pb
    rw [funext toB] at pb
    exact pb
  refine ⟨q',destination x,⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj'⟩,
      nt' nt,?_,dest,take _ _ px toDest⟩
  intro y hy
  exact take _ _ (all _ (kept y hy).1) (kept y hy).2

end Wedge

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1
theorem exclude5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
theorem exclude6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃


namespace Higher
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := projection p g
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := Wedge.close g eq
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
variable {k : Nat} {p : Path} {w d : List Nat}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)


end Higher

-- Tight
namespace Higher
open Wedge
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from Wedge.pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Higher

-- Slack
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Higher.Slack

-- RootBounds
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Higher.Slack

-- OneLoss
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Higher.Slack

-- Glued
namespace Higher.Glued
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- Phase
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- Residue
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x y z m i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem chooseC (h : Labels f idx p m) (hm : Nat.lt 0 m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : Nat.lt i m) (hj : Nat.lt j m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : Nat.lt i m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Higher.Glued

-- Extend
namespace Higher.Glued
open Wedge
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def ind (n x i : Nat) := n + 128*i + x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Higher.Glued

-- SixEnds
namespace Higher
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sideIff (p : Path) : crossings p % 2 = 1 ↔ (p 0).1 ≠ (p 51).1 := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes ((p ⟨a,by omega⟩).1) (List.ofFn fun j : Fin n => (p ⟨a+j.val+1,by omega⟩).1) % 2 = 1 ↔
      (p ⟨a,by omega⟩).1 ≠ (p 51).1 := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => (p ⟨a+j.succ.val+1,by omega⟩).1) =
          (List.ofFn fun j : Fin n => (p ⟨a+1+j.val+1,by omega⟩).1) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => (p x).1) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  exact aux 51 0 rfl

variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixEnds (h : Sheet p 6 w d) (c : crossings p = 6) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e : (p 51).1 = (p 0).1 := by
    apply Eq.symm
    exact Classical.byContradiction (fun ne => by have := (sideIff p).mpr ne;omega)
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem singleByColor (h : Sheet p 6 w d) (c : crossings p = 6)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne

end Higher

-- SixPorts
namespace Higher
open Wedge
open Wedge
variable {p : Path} {w d r : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sixChoices (r : List Nat) := cube.filter fun x =>
  !r.contains x && r.all fun y => !adjacent x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem exactExtras (h : Sheet p 6 w d) (sub : r ⊆ d) (nd : r.Nodup) (size : r.length=4) :
    ∃ x ∈ sixChoices r, ∃ y ∈ sixChoices r, x ≠ y ∧ d.Perm (x::y::r) := by
  have c := compatible h
  have extra (s : List Nat) (l : s.length < 6) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction;intro no
    have sub' : d ⊆ s := fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
    have := List.Nodup.length_le_of_subset h.distinct sub'
    have := h.size; omega
  have ok (x : Nat) (a : x ∈ d) (b : x ∉ r) : x ∈ sixChoices r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (c.2.2.1 _ a),?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine ⟨by simp [b],fun y hy => ?_⟩
    simp [c.2.2.2.1 x a y (sub hy)]
  obtain ⟨y,hy,ny⟩ := extra r (by omega)
  obtain ⟨x,hx,nx⟩ := extra (y::r) (by simp [size])
  rw [List.mem_cons,not_or] at nx
  refine ⟨x,ok x hx nx.2,y,ok y hy ny,nx.1,?_⟩
  have distinct : (x::y::r).Nodup := by simp [nx.1,nx.2,ny,nd]
  have s : x::y::r ⊆ d := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hx
    rcases List.mem_cons.mp m with rfl|k
    · exact hy
    exact sub k
  have back : d ⊆ x::y::r := by
    intro z hz
    apply Classical.byContradiction;intro bad
    have n : (z::x::y::r).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
    have s' : z::x::y::r ⊆ d := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact hz
      exact s m
    have := List.Nodup.length_le_of_subset n s'
    simp [size,h.size] at this
  exact (List.perm_ext_iff_of_nodup h.distinct distinct).mpr (fun _ => ⟨fun a => back a,fun a => s a⟩)

end Higher

-- SixCap
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def track (b : Bool) := Slack.side b
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def missing (w : List Nat) (b : Bool) (n : Nat) :=
  (((track b).take n).filter fun x => !w.contains x).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def H (x : Nat) := 257+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def T (b : Bool) (x j : Nat) := 320+330*b.toNat+10*x+j
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem trackLen (b : Bool) : (track b).length=32 := by cases b <;> decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem finished (h : Sheet p 6 w d) (b : Bool) : missing w b 32 = 9 := by
  have e : ((track b).filter fun x => !w.contains x).length = (emptyCols w).countP (shade b) := by
    simp only [track,Slack.side,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  unfold missing
  rw [List.take_of_length_le (by rw [trackLen] <;> exact Nat.le_refl _),e]
  exact Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def next (b : Bool) (i x : Nat) := i<32 ∧ (track b)[i]? = some x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (b i x) : Decidable (next b i x) := by unfold next;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem step (w : List Nat) {b i x} (a : next b i x) :
    missing w b (i+1) = missing w b i + if x ∈ w then 0 else 1 := by
  have l : i < (track b).length := by rw [trackLen]; exact a.1
  have e : (track b)[i]=x := by simpa [List.getElem?_eq_getElem l] using a.2
  unfold missing
  rw [List.take_succ_eq_append_getElem l,e,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (H x) = true ↔ x ∉ w)
  count : ∀ b x j, x≤32 → 1≤j → j≤10 → (f (T b x j) = true ↔ j ≤ missing w b x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def aux (w : List Nat) (f : Assignment) (n : Nat) :=
  if n ≤ 256 then f n else if n ≤ 320 then !(w.contains (n-257))
  else decide ((n-321)%10+1 ≤ missing w (decide (650 < n)) ((n-321)%330/10))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem auxCounts (w : List Nat) (f : Assignment) : Counts (aux w f) w := by
  constructor
  · intro x hx
    rw [aux,if_neg (by unfold H;omega),if_pos (by unfold H;omega)]
    simp [H]
  intro b x j hx l u
  unfold aux T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [decide_eq_false (by omega),show (320+330*0+10*x+j-321)%330/10=x by omega,
        show (320+330*0+10*x+j-321)%10+1=j by omega]
  · rw [decide_eq_true (by omega),show (320+330*1+10*x+j-321)%330/10=x by omega,
        show (320+330*1+10*x+j-321)%10+1=j by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capC (h : Sheet p 6 w d) (c : Counts f w) (b : Bool) :
    Glued.Valid f (neg (T b 32 10)) := by
  apply negOk
  rw [ne_eq,c.count _ _ _ (by decide) (by decide) (by decide),finished h b]
  decide

end Higher.Six

-- SixClauses
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment} {b : Bool} {x i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem nextBound (a : next b i x) : x<64 := by
  have mem := List.mem_of_getElem? a.2
  exact List.mem_range.mp (List.mem_filter.mp mem).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem stay (h : Counts f w) (ok : i<32 ∧ 1≤j ∧ j≤10) :
    Glued.Valid f (neg (T b i j) ||| pos (T b (i+1) j)) := by
  by_cases a : f (T b i j)
  · obtain ⟨l,u,v⟩ := ok
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) u v] at a
    rw [h.count _ _ _ (by omega) u v]
    have l' : i < (track b).length := by rw [trackLen];exact l
    have t : next b i ((track b)[i]) := ⟨l,List.getElem?_eq_getElem l'⟩
    rw [step _ t]; omega
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem first (h : Counts f w) (a : next b i x) :
    Glued.Valid f (neg (H x) ||| pos (T b (i+1) 1)) := by
  by_cases e : f (H x)
  · have := a.1
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) (by decide) (by decide),step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
    omega
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inc (h : Counts f w) (a : next b i x) (l : 2≤j) (u : j≤10) :
    Glued.Valid f (neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))) := by
  by_cases e : f (H x)
  · apply right
    have := a.1
    by_cases q : f (T b i (j-1))
    · apply right;apply posOk
      rw [h.count _ _ _ (by omega) (by omega) (by omega)] at q
      rw [h.count _ _ _ (by omega) (by omega) u,step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
      omega
    exact left (negOk q)
  exact left (negOk e)

end Higher.Six

-- SixAssignment
namespace Higher.Six
open Wedge
open Wedge Glued
open scoped Classical
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def E (x : Nat) := 129+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def D (x : Nat) := 193+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def early (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n≤128 then assign p n else if n≤192 then decide (isSixEnd p (n-129)) else decide (n-193 ∈ d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def mid (p : Path) (d w : List Nat) (n : Nat) : Bool :=
  if n ≤ 980 then aux w (early p d) n else phase p (n-980)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def model (p : Path) (d w : List Nat) := extend p (mid p d w) 1108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem small {u} (b : u≤980) :
    model p d w u = aux w (early p d) u := by
  unfold model extend
  rw [if_pos (by omega),mid,if_pos b]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem counters : Counts (model p d w) w := by
  constructor
  · intro x hx
    rw [small (by unfold H;omega)]
    exact (auxCounts _ _).empty _ hx
  intro b i j hi hj l
  have ub : T b i j ≤ 980 := by
    unfold T; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [small ub]
  exact (auxCounts _ _).count _ _ _ hi hj l
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occ (x : Nat) (b : inside x) : model p d w x = assign p x := by
  unfold inside at b
  rw [small (by omega),aux,if_pos (by omega),early,if_pos b.2]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem labels : Labels (model p d w) (ind 1108) p 3 ∧ Labels (model p d w) (ind 1492) p 5 := by
  have a (x) (b : inside x) : mid p d w x = assign p x := by
    unfold inside at b
    rw [mid,if_pos (by omega),aux,if_pos (by omega),early,if_pos b.2]
  exact (extendLabels (n:=1108) (by decide) a).2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endE {x} (b : x<64) : model p d w (E x) = true ↔ isSixEnd p x := by
  unfold E
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_pos (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem portD {x} (b : x<64) : model p d w (D x) = true ↔ x ∈ d := by
  unfold D
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endC (h : Sheet p 6 w d) (c : crossings p = 6) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y) :
    Glued.Valid (model p d w) (neg (E x) ||| neg (E y)) := by
  by_cases a : model p d w (E x)
  · exact right (negOk (fun b => ok.2.2.2 (singleByColor h c ((endE ok.1).mp a)
      ((endE ok.2.1).mp b) ok.2.2.1)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extraC (h : Sheet p 6 w d) {r} (s : r ⊆ d) (n : r.Nodup) (l : r.length=4)
    (a : Nat) (xs : List Nat) (ok : ∀ x ∈ sixChoices r, x≠a → x ∈ xs) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,hx,y,hy,ne,m⟩ := exactExtras h s n l
  have use (v : Nat) (z : v ∈ sixChoices r) (e : v ≠ a) (v0 : v ∈ x::y::r) :
      Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) :=
    anyOk (g:=fun x => pos (D x)) (ok v z e)
      (posOk ((portD (List.mem_range.mp (List.mem_filter.mp z).1)).mpr (m.mem_iff.mpr v0)))
  by_cases b : x = a
  · exact use y hy (by omega) (by simp)
  exact use x hx b (by simp)

end Higher.Six

-- SixGraph
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Good p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lower (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) (a : assign p x) :
    (sheet x = 0 ∧ isSixEnd p (project x)) ∨ ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    exact .inl ⟨by simp [layer],Or.inl rfl⟩
  by_cases r : i=51
  · subst i
    exact .inl ⟨(sixEnds h c).1,Or.inr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h.good e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


open Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upperC (h : Sheet p 6 w d) (x ns) (ok : triple x ns) :
    Valid (model p d w) (neg x ||| lits neg ns) := by
  by_cases a : model p d w x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [occ _ ok.1] at a
    apply upper h.good x ns ok a
    intro y hy
    rw [←occ (d:=d) (w:=w) _ (ok.2.2.2 y hy).1]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lowerC (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) :
    Valid (model p d w) ((neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)) := by
  by_cases a : model p d w x
  · rw [occ _ ok.1] at a
    rcases lower h c x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [if_pos e]
      exact posOk ((endE (by unfold project;omega)).mpr z)
    · apply left;apply right;apply anyOk (g:=pos) hy;apply posOk
      rw [occ _ (ok.2.2.2 y hy).1]
      exact r
  exact left (left (negOk a))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gluedC (h : Sheet p 6 w d) (xs) (ok : cycleOK xs) :
    Valid (model p d w) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest h.good xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←occ (d:=d) (w:=w) x ⟨b.1,b.2.1⟩]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- SixLink
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Higher.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))

end Higher.Glued

-- SixPhase
namespace Higher.Glued
open Wedge
open Wedge
open Higher.Six
variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseSix (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (model p d t0)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]) := by
  let f := model p d t0
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    exact occ v bv
  have ext (v : Nat) (bv : inside v) : f (980+v) = phase p v := by
    unfold inside at bv
    unfold f model extend
    rw [if_pos (by omega),mid,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=980+x) (by simp) (negOk h)
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+x) (by simp) (posOk h)
          · exact anyOk (x:=980+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- SixPair
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def trouble (x s : Nat) := x ∈ Slack.side true ∧ s<2 ∧ Slack.mult [0,12,48] x ≠ 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x s) : Decidable (trouble x s) := by unfold trouble;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def fixC (x s : Nat) :=
  if Slack.mult [0,12,48] x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem repair (x s : Nat) (e : trouble x s) (r : Slack.regular [0,12,48] w x) :
    Valid (model p d w) (fixC x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  unfold Slack.regular Slack.penalty at r
  unfold fixC
  split
  · rename_i z
    apply presentC h x b
    apply Classical.byContradiction;intro m
    simp [m,z] at r
  · rename_i z
    have v := e.2.2
    apply negOk;intro a
    obtain ⟨i,a,_⟩ := (occSlot _ _ b e.2.1).mp a
    have hx := (h.seen x).mpr ⟨i,a⟩
    simp [hx] at r
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairC (sub : [0,12,48] ⊆ d) (x s y a : Nat)
    (ok : trouble x s ∧ trouble y a ∧ x ≠ y) :
    Valid (model p d w) (fixC x s ||| fixC y a) := by
  rcases twoHoles h sub x ok.1.1 y ok.2.1.1 ok.2.2 with r|r
  · exact left (repair h x s ok.1 r)
  exact right (repair h y a ok.2.1 r)

end Higher.Glued

-- Forty
namespace Higher.Forty
open Wedge
open Wedge Higher.Glued Higher.Six Higher.Slack
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
variable {p : Path} {w d : List Nat} (h : Sheet p 6 w d) {s : List Nat}
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pay (x a : Nat) (b : x ∈ side true) (u : a < 2)
    (fail : ¬ Glued.Valid (model p d w) (lit s x a)) :
    cost s x ≤ penalty s w x := by
  have xb : x<64 := List.mem_range.mp (List.mem_filter.mp b).1
  unfold cost penalty
  unfold lit at fail
  by_cases r : w.contains x = true
  · rw [if_pos r]
    split
    · rename_i m
      rw [if_pos m] at fail
      exact False.elim (fail (presentC h _ xb (List.contains_iff_mem.mp r)))
    · exact Nat.le_refl _
  · rw [if_neg r]
    split
    · exact Nat.le_refl _
    · rename_i m
      rw [if_neg m] at fail
      exfalso
      apply fail
      apply negOk
      intro t
      obtain ⟨i,e,_⟩ := (occSlot _ _ xb u).mp t
      exact r (List.contains_iff_mem.mpr ((h.seen x).mpr ⟨i,e⟩))
omit h in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem budget (sub : s ⊆ d) {k : Nat} (e : pool s (side true) + k = 9 + 2*s.length) :
    ((side true).map (penalty s w)).sum ≤ k := by
  have t := cut h _ sub true
  unfold losses at t
  rw [sumLoss] at t
  change pool s (side true) + _ ≤ 9 + 2*s.length at t
  omega
variable {k : Nat} (lim : ((side true).map (penalty s w)).sum ≤ k)
include lim
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem one (x a : Nat) (ok : x ∈ side true ∧ a<2 ∧ k < cost s x) :
    Glued.Valid (model p d w) (lit s x a) := by
  apply Classical.byContradiction;intro n
  have := pay h x a ok.1 ok.2.1 n
  have := point s w _ x ok.1
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem two (x a y b : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost s x + cost s y) :
    Glued.Valid (model p d w) (lit s x a ||| lit s y b) := by
  rcases ok with ⟨X,A,Y,B,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right v))
  have := pair s w _ x y X Y N
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem three (x a y b z c : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧
      x≠y ∧ x≠z ∧ y≠z ∧ k < cost s x + cost s y + cost s z) :
    Glued.Valid (model p d w) (lit s x a ||| (lit s y b ||| lit s z c)) := by
  rcases ok with ⟨X,A,Y,B,Z,C,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right (left v)))
  have t := pay (s:=s) h z c Z C (fun v => n (right (right v)))
  have := tripleLoss s w x y z _ X Y Z N M L
  omega

end Higher.Forty

-- Family
namespace Higher.Family
open Wedge
open Wedge Glued Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Pairs := List (Nat × Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Done (r : List Nat) (ps : Pairs) := ∀ q ∈ ps, Banned 6 (r ++ [q.1,q.2])
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Fits (r : List Nat) (ps : Pairs) (d : List Nat) :=
  ∃ q ∈ ps, d.Perm (r ++ [q.1,q.2])
variable {r d w : List Nat} {ps : Pairs} {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pickC (fit : Fits r ps d) (xs : List Nat)
    (ok : ∀ q ∈ ps, ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨q,hq,e⟩ := fit
  obtain ⟨x,m,b,v⟩ := ok q hq
  exact anyOk (g:=fun x => pos (D x)) m
    (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edgeC (fit : Fits r ps d) (a : Nat) (xs : List Nat)
    (ok : a < 64 ∧ ∀ q ∈ ps, a ∈ r ++ [q.1,q.2] → ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (neg (D a) ||| lits (fun x => pos (D x)) xs) := by
  by_cases u : model p d w (D a)
  · obtain ⟨q,hq,e⟩ := fit
    obtain ⟨x,m,b,v⟩ := ok.2 q hq (e.mem_iff.mp ((portD ok.1).mp u))
    exact right (anyOk (g:=fun x => pos (D x)) m
      (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v))))))
  exact left (negOk u)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gone (h : Sheet p 6 w d) (fit : Fits r ps d) (x : Nat)
    (ok : x<64 ∧ ∀ q ∈ ps, x ∉ r ++ [q.1,q.2]) :
    Glued.Valid (model p d w) (notD x) := by
  obtain ⟨q,hq,e⟩ := fit
  exact absentC h x ok.1 (fun m => ok.2 q hq (e.mem_iff.mp m))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem doneOf (nd : ∀ q ∈ ps, (r ++ [q.1,q.2]).Nodup) (len : r.length=4)
    (f : ∀ {p : Path} {d w}, Sheet p 6 w d → crossings p = 6 → r ⊆ d → Fits r ps d → False) :
    Done r ps := by
  intro q hq p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ++ [q.1,q.2] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have z : d ⊆ r ++ [q.1,q.2] := by
    intro x hx
    apply Classical.byContradiction;intro bad
    have t := (List.nodup_cons.mpr ⟨bad,nd _ hq⟩).length_le_of_subset
      (show x :: (r ++ [q.1,q.2]) ⊆ d from fun y hy => by
        rcases List.mem_cons.mp hy with rfl | m
        · exact hx
        · exact sub m)
    simp [len,h.size] at t
  exact f h e (fun x hx => sub (List.mem_append.mpr (.inl hx)))
    ⟨q,hq,List.perm_ext_iff_of_nodup h.distinct (nd _ hq) |>.mpr (fun _ => ⟨fun m => z m,fun m => sub m⟩)⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 9 < cube.countP (Wedge.near t)) :
    Banned 6 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big

end Higher.Family

namespace DonorSeed
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack
inductive Rule where
  | pin (x s : Nat)
  | up (x : Nat) (ns : List Nat)
  | low (x : Nat) (ns : List Nat)
  | cycle (xs : List Nat)
  | endpt (x y : Nat)
  | dbl (x s : Nat)
  | absent (x : Nat)
  | extra (a : Nat) (xs : List Nat)
  | pair (x s y a : Nat)
  | nth (x y z : Nat)
  | hole (x : Nat)
  | stayc (b : Bool) (i j : Nat)
  | firstc (b : Bool) (i x : Nat)
  | incc (b : Bool) (i j x : Nat)
  | capc (b : Bool)
  | phasec (x y z : Nat) (sign : Bool)
  | choose3 (x : Nat)
  | choose5 (x : Nat)
  | adj3 (x y i j : Nat)
  | adj5 (x y i j : Nat)
  | diff3 (x y z i : Nat)
  | diff5 (x y z i : Nat)
def Rule.good (root : List Nat) : Rule → Prop
  | .pin x s => x ∈ root ∧ s < 2
  | .up x ns => triple x ns
  | .low x ns => six x ns
  | .cycle xs => cycleOK xs
  | .endpt x y => x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y
  | .dbl x s => x<64 ∧ s<2
  | .absent x => x<64 ∧ x ∉ root ∧ x ∉ sixChoices root
  | .extra a xs => ∀ x ∈ sixChoices root, x≠a → x ∈ xs
  | .pair x s y a => trouble x s ∧ trouble y a ∧ x≠y
  | .nth x y z => x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z
  | .hole x => x<64
  | .stayc b i j => i<32 ∧ 1≤j ∧ j≤10
  | .firstc b i x => next b i x
  | .incc b i j x => next b i x ∧ 2≤j ∧ j≤10
  | .capc b => True
  | .phasec x y z sign => turn x y z
  | .choose3 x => inside x
  | .choose5 x => inside x
  | .adj3 x y i j => touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j
  | .adj5 x y i j => touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j
  | .diff3 x y z i => turn x y z ∧ i<3
  | .diff5 x y z i => turn x y z ∧ i<5
instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance
instance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance
instance (x s : Nat) : Decidable (trouble x s) := by unfold trouble; infer_instance
instance (root : List Nat) (r : Rule) : Decidable (r.good root) := by
  cases r <;> unfold Rule.good <;> infer_instance
def Rule.val : Rule → Nat
  | .pin x s => pos (slot x s)
  | .up x ns => neg x ||| lits neg ns
  | .low x ns => (neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)
  | .cycle xs => lits neg xs
  | .endpt x y => neg (E x) ||| neg (E y)
  | .dbl x s => neg (D x) ||| pos (slot x s)
  | .absent x => notD x
  | .extra a xs => lits (fun x => pos (D x)) xs
  | .pair x s y a => fixC x s ||| fixC y a
  | .nth x y z => notD x ||| (notD y ||| notD z)
  | .hole x => (pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)
  | .stayc b i j => neg (T b i j) ||| pos (T b (i+1) j)
  | .firstc b i x => neg (H x) ||| pos (T b (i+1) 1)
  | .incc b i j x => neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))
  | .capc b => neg (T b 32 10)
  | .phasec x y z sign => lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]
  | .choose3 x => neg x ||| lits pos ((List.range 3).map (ind 1108 x))
  | .choose5 x => neg x ||| lits pos ((List.range 5).map (ind 1492 x))
  | .adj3 x y i j => neg (ind 1108 x i) ||| neg (ind 1108 y j)
  | .adj5 x y i j => neg (ind 1492 x i) ||| neg (ind 1492 y j)
  | .diff3 x y z i => neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))
  | .diff5 x y z i => neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))
theorem Rule.sound {p : Path} {d w root : List Nat}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d) (base : [0,12,48] ⊆ root)
    (rootND : root.Nodup) (rootLen : root.length=4)
    (r : Rule) (ok : r.good root) : Replay.Sat (model p d w) r.val := by
  change Higher.Glued.Valid (model p d w) r.val
  cases r with
  | pin x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pinC h x s (sub ok.1) ok.2
  | up x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact upperC h x ns ok
  | low x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact lowerC h c x ns ok
  | cycle xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact gluedC h xs ok
  | endpt x y =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact endC h c x y ok
  | dbl x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact dblC h x s ok
  | absent x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    apply absentC h x ok.1
    intro hx
    obtain ⟨u,hu,v,hv,ne,m⟩ := exactExtras h sub rootND rootLen
    rw [m.mem_iff] at hx
    rcases List.mem_cons.mp hx with rfl|q
    · exact ok.2.2 hu
    rcases List.mem_cons.mp q with rfl|q
    · exact ok.2.2 hv
    exact ok.2.1 q
  | extra a xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact extraC h sub rootND rootLen a xs ok
  | pair x s y a =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pairC h (fun x hx => sub (base hx)) x s y a ok
  | nth x y z =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact noThree h sub rootND rootLen x y z ok
  | hole x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact holeC h x ok
  | stayc b i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact stay counters ok
  | firstc b i x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact first counters ok
  | incc b i j x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact inc counters ok.1 ok.2.1 ok.2.2
  | capc b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact capC h counters b
  | phasec x y z sign =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact phaseSix h.good w d x y z ok sign
  | choose3 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.1 (Nat.zero_lt_succ 2) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (Nat.zero_lt_succ 4) ok
  | adj3 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | adj5 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | diff3 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.1 h.good ok.1 (by decide) ok.2
  | diff5 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.2 h.good ok.1 (by decide) ok.2
end DonorSeed
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
def wordOf (x : Fin 64) : Wedge.Word 6 := fun j => x.val.testBit j.val
theorem packWord (x : Fin 64) : Wedge.pack (wordOf x) = x.val := by
  have h : ∀ x : Fin 64, Wedge.pack (wordOf x) = x.val := by decide +kernel
  exact h x
def ofZ (z : Fin 52 → Bool × Fin 64) : Wedge.Path := fun i => ((z i).1, wordOf (z i).2)
theorem colOfZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    Wedge.col (ofZ z) i = (z i).2.val := packWord _
theorem wordEq (z : Fin 52 → Bool × Fin 64) (i j : Fin 52) :
    ((ofZ z) i).2 = ((ofZ z) j).2 ↔ (z i).2 = (z j).2 := by
  constructor
  · intro h
    apply Fin.ext
    have e := congrArg Wedge.pack h
    exact (colOfZ z i).symm.trans (e.trans (colOfZ z j))
  · intro h
    change wordOf (z i).2 = wordOf (z j).2
    rw [h]
theorem goodOfZ (z : Fin 52 → Bool × Fin 64) (inj : Function.Injective z)
    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) :
    Wedge.Good (ofZ z) := by
  constructor
  · intro i j e
    apply inj
    have es : (ofZ z i).1 = (ofZ z j).1 := congrArg Prod.fst e
    change (z i).1 = (z j).1 at es
    exact Prod.ext es ((wordEq z i j).mp (congrArg Prod.snd e))
  intro i j
  rw [← Wedge.adj_pack, wordEq z i j]
  change (((z i).1=(z j).1 ∧ Wedge.adjacent (Wedge.col (ofZ z) i) (Wedge.col (ofZ z) j)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val
  rw [colOfZ z i,colOfZ z j]
  exact adj i j
def seenZ (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
theorem modelSeenZ (z : Fin 52 → Bool × Fin 64) (d w : List Nat) (n : Nat) (hn : Higher.Glued.inside n) :
    Higher.Six.model (ofZ z) d w n = true ↔ seenZ z n := by
  classical
  rw [Higher.Six.occ n hn, Higher.Glued.assign, decide_eq_true_eq]
  unfold Higher.Glued.Seen seenZ
  simp only [colOfZ, Higher.Glued.layer, ofZ]
  rfl
theorem sheetZ (z : Fin 52 → Bool × Fin 64) (w d : List Nat)
    (h : Function.Injective z ∧
      (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
      (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
      (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
      (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
      (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
      (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
        (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
      ([0,12,48,7] : List Nat) ⊆ d) :
    ∃ w' d' : List Nat, Wedge.Sheet (ofZ z) 6 w' d' ∧
      Higher.crossings (ofZ z)=6 ∧ ([0,12,48,7] : List Nat) ⊆ d' := by
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub⟩
  have g := goodOfZ z inj adj
  obtain ⟨w',d',hs⟩ := Higher.sheetOf g
  have ports : ∀ x, x ∈ d' ↔ x ∈ d := by
    intro x
    rw [hs.ports x, dm x]
    unfold Wedge.Double
    simp only [colOfZ,ofZ]
  have perm : d'.Perm d := (List.perm_ext_iff_of_nodup hs.distinct dn).mpr ports
  have c : Higher.crossings (ofZ z) = 6 := hs.size.symm.trans (perm.length_eq.trans dl)
  refine ⟨w',d',?_,c,fun x hx => (ports x).mpr (sub hx)⟩
  simpa only [c] using hs

-- Exact projection of a proven clause under occupancy facts that falsify all removed literals.
def prune (m cut : Nat) : Nat := m ^^^ (m &&& cut)
theorem pruneSound {f : Nat → Bool} {m cut : Nat}
    (h : Replay.Sat f m)
    (hf : ∀ k, cut.testBit k = true → f (k/2) ≠ (k%2 == 0)) :
    Replay.Sat f (prune m cut) := by
  obtain ⟨i,hi,e⟩ := h
  have a : cut.testBit i = false := by
    cases eq : cut.testBit i
    · rfl
    exact (hf i eq e).elim
  exact ⟨i,by simp [prune,Nat.testBit_xor,Nat.testBit_and,hi,a],e⟩

theorem evensSub : ∀ (xs : List Nat) a, a ∈ evens xs → a ∈ xs
  | [], a, h => by simp [evens] at h
  | [x], a, h => by simpa [evens] using h
  | x::y::t, a, h => by
    simp only [evens,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · exact .inl rfl
    · exact .inr (.inr (evensSub t a h))
theorem mkClaims {f : Nat → Bool} (depth : Nat) (xs : List Nat) (nonempty : xs ≠ [])
    (h : ∀ a ∈ xs, Replay.Sat f (Replay.readBits 16 a)) :
    Replay.Claims f (mkStore depth xs) := by
  induction depth generalizing xs with
  | zero =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a t => exact h a (by simp)
  | succ depth ih =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a xs =>
      cases xs with
      | nil => exact h a (by simp)
      | cons b t =>
        change Replay.Claims f (mkStore depth (evens (a::b::t))) ∧ Replay.Claims f (mkStore depth (evens (b::t)))
        constructor
        · apply ih
          · simp [evens]
          · intro v hv; exact h v (evensSub _ v hv)
        · apply ih
          · cases t <;> simp [evens]
          · intro v hv; exact h v (List.mem_cons_of_mem a (evensSub _ v hv))
end C6Projection
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
abbrev Row := DonorSeed.Rule × Nat
def root : List Nat := [0,12,48,7]
def checkRows (cut : Nat) (rows : List Row) : Bool :=
  rows.all fun t => decide (t.1.good root) && (prune t.1.val cut == Replay.readBits 16 t.2)
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 16 u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp checked t ht
  obtain ⟨good,eq⟩ := Bool.and_eq_true_iff.mp a
  rw [←beq_iff_eq.mp eq]
  exact pruneSound (DonorSeed.Rule.sound h c sub (by decide) (by decide) rfl t.1 (of_decide_eq_true good)) hf
end C6Projection

namespace C6R7Projected
namespace Case0
open C6R7LiteralCase0
def cut : Nat := 0x8000000000100000140000000002000000000000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.up 1 [2, 3, 65]), 0x10601c02803),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.cycle [1, 2, 65, 66]), 0x10a20c02803),
((.up 2 [1, 6, 18]), 0x4a03402803),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.up 3 [1, 7, 11]), 0x2e03c03803),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 12]), 0x3204404807),
((.up 4 [3, 8, 20]), 0x5204404807),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 12]), 0x3204404805),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [2, 8, 36]), 0x9204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 2, 38]), 0x9a04406805),
((.up 6 [8, 14, 22]), 0x5a0740880d),
((.up 6 [8, 14, 38]), 0x9a0740880d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.low 6 [5, 2, 14, 22, 38, 70]), 0x2182302602c03803405004),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.endpt 5 0), 0x86903),
((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 15, 39]), 0x9e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [4, 40, 72]), 0x12214408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.up 8 [24, 40, 72]), 0x12214418811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 9 [13, 1, 25]), 0x6606c09803),
((.up 10 [12, 14, 42]), 0x740c815),
((.up 10 [12, 2, 26]), 0x6a0640a805),
((.up 10 [12, 2, 42]), 0x640a805),
((.up 10 [12, 26, 42]), 0xd40c815),
((.up 10 [12, 42, 74]), 0x2540c815),
((.up 10 [14, 26, 42]), 0xd40e815),
((.up 10 [14, 42, 74]), 0x2540e815)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 10 [2, 26, 42]), 0xd40a805),
((.up 10 [26, 42, 74]), 0x2541a815),
((.up 11 [12, 15, 27]), 0x6e07c0c817),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.up 11 [12, 3, 75]), 0x12e0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.up 11 [12, 43, 75]), 0x12e15c0c817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.endpt 10 0), 0x8b903),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x4602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x4602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x4602c0380320580a008),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x4602c0380400640b014),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x4602c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x4601c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.cycle [12, 28, 44, 60]), 0xf21641c819),
((.endpt 11 1), 0x8c905),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [15, 45, 77]), 0x13616c0f81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.up 14 [13, 10, 6]), 0x3a06c0a80d),
((.up 14 [13, 6, 30]), 0x7a0740d80d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 15 [13, 11, 7]), 0x3e06c0b80f),
((.up 15 [13, 11, 31]), 0x7e07c0d817),
((.up 15 [13, 7, 31]), 0x7e07c0d80f),
((.up 16 [15, 12, 8]), 0x4207c0c811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 17 [19, 1, 49]), 0xc609c11803),
((.up 17 [25, 1, 49]), 0xc60cc11803),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x2482903202c05009411004),
((.cycle [18, 20, 26, 28]), 0x720d414825),
((.cycle [18, 22, 26, 30]), 0x7a0d416825),
((.endpt 17 0), 0x92903),
((.endpt 17 5), 0x9290d),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 51]), 0xce0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 83]), 0x14e0dc14827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 19 [23, 27, 3]), 0x6e0bc13807),
((.up 19 [23, 27, 51]), 0xce0dc17827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.up 19 [23, 3, 51]), 0xce0bc13807),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x24c2983303605c09c11006),
((.endpt 18 0), 0x93903),
((.up 20 [28, 52, 84]), 0x1521a41c829),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 53]), 0xd60bc1682b),
((.low 21 [22, 17, 29, 5, 53, 85]), 0x2542a83503a0580ac1100a),
((.endpt 20 0), 0x95903),
((.up 22 [21, 30, 86]), 0x15a0f41682b),
((.up 22 [21, 6, 54]), 0xda0b41580d),
((.up 22 [18, 30, 6]), 0x7a0b41280d),
((.up 22 [18, 30, 54]), 0xda0f416825),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 6, 54, 86]), 0x2582b03603005a0a81200c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.endpt 21 1), 0x96905),
((.endpt 21 11), 0x96919),
((.endpt 21 19), 0x96929),
((.up 23 [24, 21, 19]), 0x620bc15827),
((.up 23 [21, 19, 31]), 0x7e0bc15827),
((.up 23 [21, 31, 55]), 0xde0fc1782b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 23 [21, 7, 55]), 0xde0bc1580f),
((.up 23 [19, 31, 7]), 0x7e0bc1380f),
((.up 23 [19, 31, 55]), 0xde0fc17827),
((.up 23 [31, 55, 87]), 0x15e1bc1f82f),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.low 23 [24, 21, 19, 7, 55, 87]), 0x25c2b83703005e0a81300e),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xe20c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [22, 8, 56]), 0xe20c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.up 25 [26, 29, 89]), 0x1660ec1a833),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 28, 18, 10, 58, 90]), 0x2682d03a03806a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.endpt 25 11), 0x9a919),
((.endpt 25 19), 0x9a929),
((.up 27 [25, 31, 19]), 0x7e0dc19827),
((.up 27 [25, 31, 11]), 0x7e0dc19817),
((.up 27 [25, 11, 59]), 0xee0dc19817),
((.up 27 [31, 19, 11]), 0x7e0dc13817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 27 [31, 19, 59]), 0xee0fc1b827),
((.up 27 [31, 11, 59]), 0xee0fc1b817),
((.up 27 [31, 11, 91]), 0x16e0fc1b817),
((.up 27 [19, 11, 59]), 0xee0dc13817),
((.up 27 [19, 11, 91]), 0x16e0dc13817),
((.up 27 [11, 59, 91]), 0x16e1dc1b817),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 19, 11, 59, 91]), 0x26c2d83b03806e0c813016),
((.cycle [27, 28, 31, 32]), 0x820fc1c837),
((.cycle [27, 28, 59, 60]), 0xf21dc1c837),
((.endpt 26 19), 0x9b929),
((.endpt 26 22), 0x9b92f),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 26, 92]), 0x1720e41b835),
((.up 28 [27, 32, 20]), 0x820e41b829),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 20, 60]), 0xf20e41b829),
((.up 28 [27, 20, 92]), 0x1720e41b829),
((.up 28 [27, 12, 60]), 0xf20e41b819),
((.up 28 [27, 12, 92]), 0x1720e41b819),
((.up 28 [27, 60, 92]), 0x1721e41c837),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 12]), 0x720d414819),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 12]), 0x820e414819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 20, 92]), 0x1721041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 12, 92]), 0x1721041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 28 [20, 60, 92]), 0x1721e41c829),
((.up 28 [12, 60, 92]), 0x1721e41c819),
((.cycle [28, 32, 92, 96]), 0x1822e420839),
((.up 29 [30, 31, 13]), 0x7e0f41d81b),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [31, 25, 13]), 0x7e0ec1981b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 29 [25, 21, 13]), 0x760cc1581b),
((.up 29 [25, 13, 61]), 0xf60ec1981b),
((.up 30 [29, 32, 22]), 0x820f41d82d),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 14]), 0x820f41681d),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 22, 94]), 0x17a0f41a82d),
((.up 30 [26, 14, 62]), 0xfa0f41a81d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.low 30 [29, 26, 22, 14, 62, 94]), 0x2782f03e03d0740d01601c),
((.cycle [30, 32, 94, 96]), 0x1822f42083d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.endpt 29 0), 0x9e903),
((.up 31 [32, 29, 27]), 0x820fc1d837),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 15]), 0x820fc1b81f),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 95]), 0x17e1041f82f),
((.low 31 [29, 27, 23, 15, 63, 95]), 0x4f85f03f0740d81701e),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.endpt 30 0), 0x9f903),
((.endpt 30 12), 0x9f91b),
((.up 32 [31, 30, 28]), 0x820fc1e839),
((.up 32 [31, 30, 96]), 0x1821041f83d),
((.up 32 [31, 28, 96]), 0x1821041f839),
((.up 32 [31, 16, 96]), 0x1821041f821),
((.up 32 [30, 28, 24]), 0x820f41c831),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.up 32 [30, 24, 96]), 0x1821041e831),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x500600410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x5006004107c0e018020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0x5006004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x5006004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x5006004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x5002083e0780e018020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.up 34 [36, 38, 42]), 0x13424845),
((.up 34 [36, 42, 50]), 0x19424845),
((.up 34 [36, 42, 2]), 0x12422805),
((.up 34 [38, 42, 50]), 0x19426845)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 34 [38, 42, 2]), 0x13422805),
((.cycle [34, 36, 98, 100]), 0x19231424845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.low 35 [36, 33, 43, 51, 3, 99]), 0x28c3183305609011c21006),
((.low 35 [36, 33, 39, 51, 3, 99]), 0x28c3183304e09011c21006),
((.endpt 34 0), 0xa3903),
((.up 36 [35, 52, 100]), 0x1921a424847),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 1), 0xa4905),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 21), 0xa492d),
((.endpt 35 22), 0xa492f),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.endpt 36 0), 0xa5903),
((.up 38 [37, 34, 54]), 0xda13425845),
((.up 38 [37, 46, 54]), 0xda1742684b),
((.up 38 [37, 54, 6]), 0xda1342580d),
((.up 38 [46, 54, 6]), 0xda1742680d),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.low 38 [37, 40, 34, 46, 54, 6]), 0x2981b02e05009a1282200c),
((.endpt 37 7), 0xa6911),
((.endpt 37 11), 0xa6919),
((.endpt 37 25), 0xa6935),
((.endpt 37 31), 0xa6941),
((.endpt 37 35), 0xa6949),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [37, 55, 7]), 0xde13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 7]), 0xbe13c2380f),
((.up 39 [35, 55, 7]), 0xde13c2380f),
((.up 39 [47, 55, 7]), 0xde17c2780f),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.endpt 38 7), 0xa7911),
((.endpt 38 11), 0xa7919),
((.endpt 38 19), 0xa7929),
((.endpt 38 22), 0xa792f),
((.endpt 38 31), 0xa7941),
((.endpt 38 35), 0xa7949),
((.endpt 38 37), 0xa794d),
((.up 40 [39, 38, 8]), 0xa213c26811),
((.up 40 [39, 36, 8]), 0xa213c24811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [39, 56, 8]), 0xe214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0xe214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.up 41 [42, 43, 45]), 0x16c2b853),
((.up 41 [42, 43, 57]), 0x1cc2b853),
((.low 41 [43, 45, 33, 57, 9, 105]), 0x2a43483905a0ac14c21012),
((.endpt 40 12), 0xa991b),
((.up 42 [41, 46, 58]), 0x1d42e853),
((.up 42 [41, 34, 58]), 0x1d429845),
((.up 42 [41, 34, 10]), 0x14c22815),
((.up 42 [41, 58, 10]), 0x1d429815),
((.up 42 [41, 58, 106]), 0x3543a853),
((.up 42 [46, 34, 58]), 0x1d42e845),
((.up 42 [46, 34, 10]), 0x17422815),
((.up 42 [46, 58, 10]), 0x1d42e815),
((.up 42 [34, 58, 10]), 0x1d422815),
((.up 42 [34, 10, 106]), 0x35422815),
((.up 42 [58, 10, 106]), 0x3543a815),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x5506a0740b816022014),
((.low 42 [41, 44, 34, 58, 10, 106]), 0x5506a0740b014822014),
((.low 42 [41, 44, 46, 58, 10, 106]), 0x5506a0740b816029014),
((.low 42 [41, 44, 46, 34, 10, 106]), 0x5506a05c0b014822014),
((.low 42 [41, 44, 46, 34, 58, 106]), 0x5506a0740b816029044),
((.low 42 [41, 44, 46, 34, 58, 10]), 0x5503a05c0b014822014),
((.cycle [42, 44, 46, 48]), 0x1842e859),
((.endpt 41 1), 0xaa905),
((.endpt 41 11), 0xaa919)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.endpt 41 35), 0xaa949),
((.endpt 41 37), 0xaa94d),
((.endpt 41 38), 0xaa94f),
((.up 43 [47, 35, 11]), 0xbe15c23817),
((.up 43 [47, 35, 107]), 0x1ae17c2b847),
((.up 43 [47, 59, 11]), 0xee17c2b817),
((.up 43 [35, 59, 11]), 0xee15c23817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 35, 59, 11, 107]), 0x2ac3583b0580ae14823016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x2ac3583b05e0b015c29046),
((.cycle [43, 44, 59, 60]), 0xf21dc2c857),
((.endpt 42 11), 0xab919),
((.endpt 42 22), 0xab92f),
((.up 44 [43, 42, 48]), 0x1842c857),
((.up 44 [43, 42, 36]), 0x1642b849),
((.up 44 [43, 42, 60]), 0x1e42c857),
((.up 44 [43, 42, 12]), 0x1642b819),
((.up 44 [43, 42, 108]), 0x3642c857),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [43, 36, 12]), 0xb215c24819),
((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [42, 48, 36]), 0x1842c849),
((.up 44 [42, 48, 60]), 0x1e430859),
((.up 44 [42, 48, 12]), 0x1842c819),
((.up 44 [42, 48, 108]), 0x36430859),
((.up 44 [42, 36, 60]), 0x1e42c849),
((.up 44 [42, 36, 12]), 0x16424819),
((.up 44 [42, 36, 108]), 0x3642c849),
((.up 44 [42, 60, 12]), 0x1e42c819),
((.up 44 [42, 60, 108]), 0x3643c859)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 44 [42, 12, 108]), 0x3642c819),
((.up 44 [48, 36, 12]), 0xc216424819),
((.up 44 [48, 12, 108]), 0x1b21842c819),
((.cycle [44, 60, 108, 124]), 0x1f23643c859),
((.up 45 [47, 61, 13]), 0xf617c2d81b),
((.up 46 [45, 48, 42]), 0x1842e85b),
((.up 46 [45, 42, 38]), 0x1742d84d),
((.up 46 [45, 42, 62]), 0x1f42e85b),
((.up 46 [48, 42, 38]), 0x1842e84d),
((.up 46 [48, 42, 62]), 0x1f43085d),
((.up 46 [48, 42, 14]), 0x1842e81d),
((.up 46 [48, 42, 110]), 0x3743085d),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [42, 38, 62]), 0x1f42e84d),
((.up 46 [42, 38, 14]), 0x1742681d),
((.up 46 [42, 38, 110]), 0x3742e84d),
((.up 46 [42, 62, 110]), 0x3743e85d),
((.up 47 [48, 45, 43]), 0xc217c2d857),
((.up 47 [48, 45, 39]), 0xc217c2d84f),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 15]), 0xc217c2b81f),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 15]), 0xc217c2781f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [45, 43, 39]), 0xbe16c2b84f),
((.up 47 [43, 39, 111]), 0x1be17c2b84f),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.up 48 [47, 46, 112]), 0x1c21842f85d),
((.up 48 [46, 16, 112]), 0x1c21842e821),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x580700610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x580700610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x580700610bc17028020)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.low 48 [47, 46, 44, 64, 16, 112]), 0x580700610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x580700610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x5803085e0b816028020),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 26), 0xb0937),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 41), 0xb0955),
((.endpt 47 42), 0xb0957),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 5), 0xb190d),
((.endpt 48 12), 0xb191b),
((.endpt 48 29), 0xb193d),
((.endpt 48 30), 0xb193f),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 52, 54]), 0xda1a432863),
((.up 50 [49, 52, 34]), 0xd219431845),
((.up 50 [49, 54, 18]), 0xda19431825),
((.up 51 [52, 49, 55]), 0xde1a433863),
((.up 51 [52, 49, 35]), 0xd219c31847),
((.up 51 [49, 55, 59]), 0xee1bc33863),
((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 59, 35]), 0xee19c31847)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 51 [49, 59, 19]), 0xee19c31827),
((.up 52 [51, 56, 60]), 0xf21c434867),
((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 60, 20]), 0xf21a433829),
((.up 52 [50, 56, 60]), 0xf21c434865),
((.up 52 [50, 56, 36]), 0xe21a432849),
((.up 52 [50, 56, 20]), 0xe21a432829),
((.up 52 [50, 60, 36]), 0xf21a432849),
((.up 52 [50, 60, 20]), 0xf21a432829),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.low 52 [51, 50, 60, 36, 20, 116]), 0x2d03a03c0690cc19024028),
((.low 52 [51, 50, 56, 60, 20, 116]), 0x2d03a03c0700d219832028),
((.cycle [52, 56, 116, 120]), 0x1e23a438869),
((.cycle [52, 60, 116, 124]), 0x1f23a43c869),
((.endpt 51 0), 0xb4903),
((.endpt 51 12), 0xb491b),
((.endpt 51 48), 0xb4963),
((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [55, 49, 21]), 0xde1ac3182b),
((.up 53 [49, 61, 21]), 0xf61ac3182b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 53 [49, 37, 21]), 0xd618c2582b),
((.low 53 [54, 55, 61, 37, 21, 117]), 0x2d43a83d06e0d81ac2502a),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 56, 22]), 0xe21b43582d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [53, 38, 22]), 0xda1ac2682d),
((.up 54 [56, 50, 62]), 0xfa1c436865),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 50, 22]), 0xe21b43282d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.low 54 [53, 50, 62, 38, 22, 118]), 0x2d83b03e06d0d41902602c),
((.endpt 53 0), 0xb6903),
((.up 55 [56, 53, 39]), 0xe21bc3584f),
((.up 55 [56, 51, 39]), 0xe21bc3384f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.up 56 [55, 54, 52]), 0xe21bc36869),
((.up 56 [55, 52, 120]), 0x1e21c437869),
((.up 56 [54, 52, 120]), 0x1e21c436869),
((.up 56 [52, 40, 120]), 0x1e21c434851),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x5c0780710d81a028030)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.low 56 [55, 52, 64, 40, 24, 120]), 0x5c0780710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x5c0780710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.low 56 [55, 54, 52, 64, 24, 120]), 0x5c0780710dc1b034030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x5c0780710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x5c03886e0d81a028030),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f),
((.endpt 55 41), 0xb8955),
((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.endpt 55 52), 0xb896b),
((.up 57 [59, 61, 49]), 0xf61dc39863),
((.up 57 [59, 49, 25]), 0xee1cc31833),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 58 [57, 60, 42]), 0x1e43a873),
((.up 58 [57, 62, 42]), 0x1f43a873),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [57, 42, 26]), 0x1d439835),
((.up 58 [60, 62, 42]), 0x1f43c875),
((.up 58 [60, 50, 42]), 0x1e43a865),
((.up 58 [60, 42, 26]), 0x1e43a835),
((.up 58 [60, 42, 122]), 0x3d43c875),
((.up 58 [62, 50, 42]), 0x1f43a865),
((.up 58 [62, 42, 26]), 0x1f43a835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 58 [62, 42, 122]), 0x3d43e875),
((.cycle [58, 60, 122, 124]), 0x1f23d43c875),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 57, 27]), 0xf21dc39837),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 43, 27]), 0xee1cc2b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.low 59 [57, 63, 51, 43, 27, 123]), 0x5d87b0770e41982b036),
((.endpt 58 17), 0xbb925),
((.up 60 [58, 52, 124]), 0x1f21e43a869),
((.up 60 [52, 28, 124]), 0x1f21e434839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x5e07c0790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x5e07c0790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e07c0790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x5e07c0790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x5e07c0790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x5e03c8760e81a02c038),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 19), 0xbc929),
((.endpt 59 21), 0xbc92d),
((.endpt 59 22), 0xbc92f),
((.endpt 59 25), 0xbc935),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 37), 0xbc94d),
((.endpt 59 38), 0xbc94f),
((.endpt 59 41), 0xbc955)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 57, 45]), 0xfa1ec3985b),
((.up 61 [62, 57, 125]), 0x1f61f43d873),
((.up 61 [62, 53, 45]), 0xfa1ec3585b),
((.up 61 [62, 45, 125]), 0x1f61f43d85b),
((.up 61 [62, 29, 125]), 0x1f61f43d83b),
((.up 62 [54, 30, 126]), 0x1fa1f43683d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x5f07e07d0e81b02e03c),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x2f83f03e87a0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x5f07e07d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x5f07e07d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x5f07e07d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x5f07e07d0f41d03605c),
((.endpt 61 2), 0xbe907),
((.endpt 61 7), 0xbe911),
((.endpt 61 11), 0xbe919),
((.endpt 61 19), 0xbe929),
((.endpt 61 21), 0xbe92d),
((.endpt 61 22), 0xbe92f),
((.endpt 61 25), 0xbe935),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d),
((.endpt 61 38), 0xbe94f),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 68 [72, 84, 100]), 0x1922a448889)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 70 [72, 78, 86]), 0x15a2744888d),
((.up 70 [72, 78, 102]), 0x19a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.low 71 [69, 67, 79, 87, 103, 7]), 0x3385709e11e2284300e),
((.up 72 [71, 70, 8]), 0x12223c46811),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.up 72 [71, 80, 8]), 0x14224447811),
((.up 72 [71, 88, 8]), 0x16224447811),
((.up 72 [71, 104, 8]), 0x1a224447811),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [70, 80, 8]), 0x14224446811),
((.up 72 [70, 88, 8]), 0x16224446811),
((.up 72 [70, 104, 8]), 0x1a224446811),
((.up 72 [68, 80, 8]), 0x14224444811),
((.up 72 [68, 88, 8]), 0x16224444811),
((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 72 [80, 88, 8]), 0x16228448811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.up 72 [88, 104, 8]), 0x1a22c448811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x340580a012223846088),
((.low 74 [73, 76, 66, 90, 106, 10]), 0x6a0b412a24842014),
((.low 74 [73, 76, 78, 66, 106, 10]), 0x6a09c12a24842014),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [79, 107, 11]), 0x1ae27c4b817),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [76, 73, 67, 91, 107, 11]), 0x6b0b612e24843016),
((.low 75 [76, 73, 79, 67, 107, 11]), 0x6b09e12e24843016),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x5b09e12e24843016)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 94]), 0x17a2744d88d),
((.up 78 [77, 70, 110]), 0x1ba2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [72, 96, 112]), 0x1c230450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.low 82 [81, 84, 86, 66, 114, 18]), 0x390560a814a28842024),
((.cycle [82, 84, 90, 92]), 0x1722d4548a5),
((.cycle [82, 86, 90, 94]), 0x17a2d4568a5),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 83 [84, 91, 19]), 0x16e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [83, 82, 20]), 0x15229c52829),
((.up 84 [88, 116, 20]), 0x1d22c454829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.cycle [84, 92, 116, 124]), 0x1f23a45c8a9),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.up 86 [85, 82, 94]), 0x17a2b4558a5),
((.up 86 [85, 82, 118]), 0x1da2b4558a5),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.up 86 [88, 118, 22]), 0x1da2c45682d),
((.up 86 [82, 94, 22]), 0x17a2b45282d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 94, 118, 22]), 0x3b05e0b015a2a85202c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 83, 119]), 0x1de2bc558a7),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.up 88 [87, 86, 72]), 0x1622bc56891),
((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [87, 72, 120]), 0x1e22c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 88 [96, 72, 120]), 0x1e230458891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.low 89 [91, 93, 81, 73, 121, 25]), 0x3c85d0b616628849032),
((.low 89 [90, 93, 81, 73, 121, 25]), 0x3c85d0b416628849032),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3),
((.up 90 [89, 94, 122]), 0x1ea2f45a8b3),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.cycle [90, 92, 122, 124]), 0x1f23d45c8b5),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [92, 123, 27]), 0x1ee2e45b837),
((.up 91 [89, 95, 83]), 0x17e2dc598a7),
((.up 91 [89, 83, 75]), 0x16e2cc53897),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.low 91 [89, 95, 83, 75, 123, 27]), 0x3d85f0b71642984b036),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7),
((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 90, 124]), 0x1f22e45b8b5),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 124]), 0x1f23045c8b7),
((.up 92 [91, 96, 28]), 0x1822e45b839),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 96, 28]), 0x1822e45a839),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 84, 28]), 0x1822e454839),
((.up 92 [96, 124, 28]), 0x1f23045c839),
((.up 92 [84, 124, 28]), 0x1f22e454839),
((.low 92 [91, 96, 84, 76, 124, 28]), 0x7c0c01722d854038),
((.low 92 [91, 90, 84, 76, 124, 28]), 0x7c0b916c2d054038),
((.low 92 [91, 90, 96, 76, 124, 28]), 0x7c0c01722d85a038),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b),
((.up 93 [89, 85, 77]), 0x1762cc5589b),
((.up 93 [89, 77, 125]), 0x1f62ec5989b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 96, 30]), 0x1822f45d83d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 94 [93, 86, 126]), 0x1fa2f45d8ad),
((.up 94 [93, 126, 30]), 0x1fa2f45d83d),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 78]), 0x1822f45689d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.up 94 [86, 126, 30]), 0x1fa2f45683d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.cycle [94, 96, 126, 128]), 0x2023f4608bd),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [93, 127, 31]), 0x1fe2fc5d83f),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 95 [87, 79, 127]), 0x1fe2fc5789f),
((.up 95 [87, 127, 31]), 0x1fe2fc5783f),
((.up 95 [79, 127, 31]), 0x1fe2fc4f83f),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 96 [95, 94, 32]), 0x1822fc5e841),
((.up 96 [95, 80, 32]), 0x1822fc50841),
((.up 96 [94, 92, 32]), 0x1822f45c841),
((.up 96 [94, 88, 32]), 0x1822f458841),
((.up 96 [94, 80, 32]), 0x1822f450841),
((.up 96 [92, 88, 32]), 0x1822e458841),
((.up 96 [92, 80, 32]), 0x1822e450841),
((.up 96 [92, 128, 32]), 0x2023045c841),
((.up 96 [88, 128, 32]), 0x20230458841),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x400608bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x400608be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x400608be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.low 96 [95, 94, 92, 88, 128, 32]), 0x400608be1782e058040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x3045f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x400608be1782e0580a0),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.up 100 [104, 108, 36]), 0x1b234464849),
((.up 100 [104, 116, 36]), 0x1d234464849),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [108, 68, 36]), 0x1b232444849),
((.low 100 [99, 104, 108, 116, 68, 36]), 0x3a06c0d019231844048),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.cycle [100, 104, 108, 112]), 0x1c2364688c9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.cycle [100, 108, 116, 124]), 0x1f23a46c8c9),
((.up 101 [102, 103, 109]), 0x1b633c668cb),
((.low 102 [104, 98, 110, 118, 70, 38]), 0x3b06e0d019a3104604c),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.cycle [102, 110, 118, 126]), 0x1fa3b46e8cd),
((.up 103 [104, 119, 39]), 0x1de3446784f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x3b86f0d019e3184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 100, 72]), 0x1a233c64891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891),
((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x1e238468891),
((.up 105 [106, 107, 109]), 0x1b635c6a8d3),
((.up 106 [108, 110, 42]), 0x3746c8d5),
((.up 106 [108, 122, 42]), 0x3d46c8d5),
((.up 106 [110, 122, 42]), 0x3d46e8d5),
((.cycle [106, 108, 110, 112]), 0x1c23746c8d5),
((.cycle [106, 108, 122, 124]), 0x1f23d46c8d5),
((.up 107 [108, 123, 75]), 0x1ee3646b897)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 107 [108, 75, 43]), 0x1b235c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 108, 111, 112]), 0x1c237c6c8d7),
((.cycle [107, 108, 123, 124]), 0x1f23dc6c8d7),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 124]), 0x1f23646b8d5),
((.up 108 [107, 112, 100]), 0x1c23646b8c9),
((.up 108 [107, 112, 124]), 0x1f23846c8d7),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [107, 124, 44]), 0x1f23646b859),
((.up 108 [106, 112, 100]), 0x1c23646a8c9),
((.up 108 [106, 112, 124]), 0x1f23846c8d5),
((.up 108 [106, 100, 124]), 0x1f23646a8c9),
((.up 108 [112, 100, 124]), 0x1f23846c8c9),
((.up 108 [112, 100, 44]), 0x1c236464859),
((.up 108 [112, 124, 44]), 0x1f23846c859),
((.up 108 [100, 124, 44]), 0x1f236464859),
((.low 108 [106, 112, 100, 124, 76, 44]), 0x7c0e01b235064058),
((.low 108 [107, 106, 112, 124, 76, 44]), 0x7c0e01b23586a058),
((.low 108 [107, 106, 112, 100, 76, 44]), 0x700d91ac35064058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 101, 77]), 0x1ba36c6589b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 102]), 0x1c23746d8cd),
((.up 110 [109, 112, 126]), 0x1fa3846e8db)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 110 [109, 106, 102]), 0x1ba36c6a8cd),
((.up 110 [109, 106, 126]), 0x1fa3746d8d5),
((.up 110 [109, 102, 126]), 0x1fa3746d8cd),
((.up 110 [112, 106, 126]), 0x1fa3846e8d5),
((.up 110 [112, 106, 78]), 0x1c23746a89d),
((.up 110 [112, 102, 126]), 0x1fa3846e8cd),
((.up 110 [112, 102, 78]), 0x1c23746689d),
((.up 110 [112, 102, 46]), 0x1c23746685d),
((.up 110 [112, 126, 78]), 0x1fa3846e89d),
((.up 110 [112, 126, 46]), 0x1fa3846e85d),
((.up 110 [106, 126, 78]), 0x1fa3746a89d),
((.up 110 [102, 126, 78]), 0x1fa3746689d),
((.low 110 [112, 106, 102, 126, 78, 46]), 0x3f0700dd1a83304e05c),
((.low 110 [109, 106, 102, 126, 78, 46]), 0x3f06e8da1a83304e05c),
((.low 110 [109, 112, 106, 126, 78, 46]), 0x3f0700dd1b43504e05c),
((.low 110 [109, 112, 106, 102, 78, 46]), 0x3806e8da1a83304e05c),
((.low 110 [109, 112, 106, 102, 126, 46]), 0x3f0700dd1b43506605c),
((.up 111 [112, 109, 127]), 0x1fe3846f8db),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 127, 79]), 0x1fe3846f89f),
((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.up 112 [111, 110, 108]), 0x1c237c6e8d9),
((.up 112 [111, 110, 48]), 0x1c237c6e861)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 112 [111, 108, 80]), 0x1c237c6c8a1),
((.up 112 [111, 108, 48]), 0x1c237c6c861),
((.up 112 [110, 108, 104]), 0x1c23746c8d1),
((.up 112 [110, 108, 48]), 0x1c23746c861),
((.up 112 [110, 104, 48]), 0x1c237468861),
((.up 112 [108, 104, 128]), 0x2023846c8d1),
((.up 112 [108, 104, 48]), 0x1c236468861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 115 [113, 119, 83]), 0x1de39c718a7),
((.up 116 [120, 124, 100]), 0x1f23c4748c9),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.up 116 [120, 124, 52]), 0x1f23c474869),
((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 100, 52]), 0x1f23a464869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748e61c832054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0x3e0780e91cc39054068),
((.low 116 [115, 114, 120, 124, 100, 52]), 0x3e0780e91cc39064068),
((.up 117 [118, 113, 85]), 0x1da3ac718ab),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [120, 86, 54]), 0x1e23b45686d),
((.up 118 [126, 102, 86]), 0x1fa3b4668ad),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 102, 86, 54]), 0x3c0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.low 118 [117, 120, 114, 126, 102, 54]), 0x3f0780ed1d43906606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.up 119 [127, 87, 55]), 0x1fe3bc5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.low 119 [120, 117, 115, 103, 87, 55]), 0x3c0778ea1cc3385706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 118, 56]), 0x1e23bc76871),
((.up 120 [119, 116, 56]), 0x1e23bc74871),
((.up 120 [119, 104, 56]), 0x1e23bc68871),
((.up 120 [118, 116, 56]), 0x1e23b474871),
((.up 120 [118, 104, 56]), 0x1e23b468871),
((.up 120 [116, 104, 56]), 0x1e23a468871),
((.up 120 [128, 104, 56]), 0x2023c468871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x400788ee1d83a068070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 121 [122, 113, 89]), 0x1ea3cc718b3),
((.up 122 [124, 126, 106]), 0x1fa3e47a8d5),
((.up 122 [124, 126, 90]), 0x1fa3e47a8b5),
((.up 122 [124, 126, 58]), 0x1fa3e47a875),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [124, 90, 58]), 0x1f23d45a875),
((.up 122 [126, 106, 90]), 0x1fa3d46a8b5),
((.up 122 [126, 90, 58]), 0x1fa3d45a875),
((.low 122 [121, 126, 114, 106, 90, 58]), 0x3f07a8f21c83505a074),
((.low 122 [121, 124, 114, 106, 90, 58]), 0x3e07a8f21c83505a074),
((.low 122 [121, 124, 126, 114, 106, 58]), 0x3f07c0f51e43906a074),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x1fe3e47b8b7),
((.up 123 [124, 127, 59]), 0x1fe3e47b877),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.up 123 [127, 91, 59]), 0x1fe3dc5b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 123 [124, 121, 115, 107, 91, 59]), 0x3e07b8f21cc3585b076),
((.up 124 [123, 116, 108]), 0x1f23dc748d9),
((.up 124 [123, 116, 92]), 0x1f23dc748b9),
((.up 124 [123, 108, 60]), 0x1f23dc6c879),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [122, 108, 92]), 0x1f23d46c8b9),
((.up 124 [122, 108, 60]), 0x1f23d46c879)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.up 124 [128, 108, 60]), 0x2023e46c879),
((.up 124 [116, 108, 92]), 0x1f23a46c8b9),
((.up 124 [116, 108, 60]), 0x1f23a46c879),
((.up 124 [116, 92, 60]), 0x1f23a45c879),
((.up 124 [108, 92, 60]), 0x1f23645c879),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 60]), 0x4007c8f61e83a06c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 127, 61]), 0x1fe3f47d87b),
((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.cycle [125, 126, 127, 128]), 0x2023fc7e8fb),
((.up 126 [125, 122, 62]), 0x1fa3ec7a87d),
((.up 126 [125, 118, 94]), 0x1fa3ec768bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [122, 110, 94]), 0x1fa3d46e8bd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.up 126 [110, 94, 62]), 0x1fa3745e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.up 127 [125, 123, 111]), 0x1fe3ec7b8df),
((.up 127 [125, 123, 95]), 0x1fe3ec7b8bf),
((.up 127 [125, 119, 111]), 0x1fe3ec778df),
((.up 127 [125, 119, 95]), 0x1fe3ec778bf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.up 127 [125, 111, 95]), 0x1fe3ec6f8bf),
((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.low 127 [125, 123, 119, 111, 95, 63]), 0x7f8fa1ec3b86f0be),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x800ff1ec3b86f0be),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x800ff1f43b86f0be),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x800ff1f43d86f0be),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x800ff1f43d8770be),
((.up 128 [127, 126, 124]), 0x2023fc7e8f9),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 120]), 0x2023fc7c8f1),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 96]), 0x2023fc7c8c1),
((.up 128 [127, 120, 112]), 0x2023fc788e1),
((.up 128 [127, 120, 96]), 0x2023fc788c1),
((.up 128 [127, 112, 96]), 0x2023fc708c1),
((.up 128 [126, 124, 120]), 0x2023f47c8f1),
((.up 128 [126, 124, 96]), 0x2023f47c8c1),
((.up 128 [126, 120, 112]), 0x2023f4788e1),
((.up 128 [126, 120, 96]), 0x2023f4788c1),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [124, 120, 96]), 0x2023e4788c1),
((.up 128 [124, 112, 96]), 0x2023e4708c1),
((.up 128 [120, 112, 96]), 0x2023c4708c1),
((.nth 9 31 47), 0x708c112a18420815),
((.nth 10 20 31), 0x608ab12e10415817),
((.nth 10 35 59), 0x7c8c912e1e424817),
((.nth 17 19 59), 0x7c8a914a1e414825)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.nth 18 20 31), 0x608ab14e10415827),
((.nth 18 31 47), 0x708c114e18420827),
((.nth 18 41 55), 0xf11aa29c38827),
((.nth 19 29 59), 0x7c8bd1521e41e829),
((.nth 19 30 59), 0x7c8bf1521e41f829),
((.nth 19 31 35), 0x648c115212420829),
((.nth 19 31 37), 0x668c115213420829),
((.nth 19 31 41), 0xd51822a420829),
((.nth 19 31 47), 0x708c115218420829),
((.nth 19 31 57), 0x7a8c11521d420829),
((.nth 19 31 59), 0x7c8c11521e420829),
((.nth 19 35 55), 0x788c91521c424829),
((.nth 19 59 61), 0x7e8f91521f43c829),
((.nth 20 24 31), 0x608b31561041982b),
((.nth 20 31 55), 0x788c11561c42082b),
((.nth 20 31 60), 0x7d8c11561ec2082b),
((.nth 20 35 59), 0x7c8c91561e42482b),
((.nth 21 31 47), 0x708c115a1842082d),
((.nth 29 47 59), 0x7c8e117a1e43083d),
((.nth 31 35 37), 0x668c918213424841),
((.nth 31 35 41), 0xd519230424841),
((.nth 31 35 45), 0x6e8c918217424841),
((.nth 31 35 47), 0x708c918218424841),
((.nth 31 35 55), 0x788c91821c424841),
((.nth 31 35 59), 0x7c8c91821e424841),
((.nth 31 35 61), 0x7e8c91821f424841),
((.nth 31 37 47), 0x708cd18218426841),
((.nth 31 41 47), 0xe11aa30430841),
((.nth 31 41 55), 0xf11aa30438841),
((.nth 31 42 47), 0x708d71821842b841),
((.nth 31 42 55), 0x788d71821c42b841),
((.nth 31 45 59), 0x7c8dd1821e42e841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.nth 31 46 47), 0x708df1821842f841),
((.nth 31 47 51), 0x748e11821a430841),
((.nth 31 47 53), 0x768e11821b430841),
((.nth 31 47 54), 0x778e11821bc30841),
((.nth 31 47 58), 0x7b8e11821dc30841),
((.nth 31 47 59), 0x7c8e11821e430841),
((.nth 31 47 61), 0x7e8e11821f430841),
((.nth 31 53 59), 0x7c8ed1821e436841),
((.nth 31 54 59), 0x7c8ef1821e437841),
((.nth 31 55 57), 0x7a8f11821d438841),
((.nth 31 55 58), 0x7b8f11821dc38841),
((.nth 31 55 59), 0x7c8f11821e438841),
((.nth 31 55 60), 0x7d8f11821ec38841),
((.nth 31 59 60), 0x7d8f91821ec3c841),
((.nth 31 59 61), 0x7e8f91821f43c841),
((.nth 35 41 59), 0xf91aa3243c849),
((.nth 35 42 55), 0x788d71921c42b849),
((.nth 35 47 55), 0x788e11921c430849),
((.nth 35 47 59), 0x7c8e11921e430849),
((.nth 35 55 59), 0x7c8f11921e438849),
((.nth 37 55 59), 0x7c8f119a1e43884d),
((.nth 47 53 59), 0x7c8ed1c21e436861),
((.nth 47 59 61), 0x7e8f91c21f43c861),
((.nth 55 59 61), 0x7e8f91e21f43c871),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x18),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 25 0), 0x1682b01a02c),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0xfe),
((.pair 35 0 42 0), 0x1ac3202b048),
((.pair 35 0 59 0), 0x1f03203c048),
((.pair 37 0 55 0), 0x1e03303804c),
((.hole 3), 0x82044008),
((.firstc false 1 3), 0x155209),
((.stayc false 2 1), 0x15f2ab),
((.stayc false 3 1), 0x1692bf),
((.stayc false 4 1), 0x1732d3),
((.stayc false 5 1), 0x17d2e7),
((.stayc false 6 1), 0x1872fb),
((.hole 15), 0x88050020),
((.incc false 7 2 15), 0xc9187a21),
((.stayc false 8 2), 0x19c325)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.stayc false 9 2), 0x1a6339),
((.stayc false 10 2), 0x1b034d),
((.hole 23), 0x8c058030),
((.incc false 11 3 23), 0xdd9b0a31),
((.stayc false 12 3), 0x1c5377),
((.hole 27), 0x8e05c038),
((.incc false 13 4 27), 0xe81c5a39),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 15 4), 0x1e43b5),
((.hole 33), 0x91062044),
((.incc false 16 5 33), 0xf79e4a45),
((.hole 34), 0x91863046),
((.stayc false 17 5), 0x1f93df),
((.incc false 17 6 34), 0xfd1efa47),
((.hole 36), 0x9286504a),
((.incc false 18 6 36), 0x1021f9a4b),
((.incc false 18 7 36), 0x1029faa4b),
((.hole 39), 0x94068050),
((.incc false 19 7 39), 0x107a04a51),
((.incc false 19 8 39), 0x108205a51),
((.hole 40), 0x94869052),
((.incc false 20 8 40), 0x10d20fa53),
((.incc false 20 9 40), 0x10da10a53),
((.hole 43), 0x9606c058),
((.stayc false 21 9), 0x225437),
((.incc false 21 9 43), 0x112a1aa59),
((.stayc false 22 9), 0x22f44b),
((.stayc false 23 9), 0x23945f),
((.stayc false 24 9), 0x243473),
((.stayc false 25 9), 0x24d487),
((.stayc false 26 9), 0x25749b),
((.stayc false 27 9), 0x2614af)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.stayc false 28 9), 0x26b4c3),
((.stayc false 29 9), 0x2754d7),
((.stayc false 30 9), 0x27f4eb),
((.hole 63), 0x140100),
((.incc false 31 10 63), 0x14527fa81),
((.capc false), 0x515),
((.hole 1), 0x81042004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x81843006),
((.stayc true 1 1), 0x29f52b),
((.firstc true 1 2), 0x29f207),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x8284500a),
((.incc true 2 2 4), 0x15529fa0b),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 2), 0x2b4555),
((.stayc true 3 3), 0x2b5557),
((.hole 8), 0x84849012),
((.incc true 4 3 8), 0x15fab4a13),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 3), 0x2c957f),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 4 13), 0x16a2c9a1d),
((.incc true 6 5 13), 0x16aacaa1d),
((.stayc true 7 4), 0x2de5a9),
((.stayc true 7 5), 0x2df5ab),
((.hole 16), 0x88851022),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.stayc true 9 5), 0x2f35d3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.stayc true 9 6), 0x2f45d5),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.hole 28), 0x8e85d03a),
((.incc true 14 6 28), 0x19331ba3b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677),
((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b),
((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 6), 0x3766d9),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 6), 0x3806ed),
((.stayc true 23 7), 0x3816ef)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.hole 49), 0x99072064),
((.incc true 24 7 49), 0x1c5b80a65),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x9a87506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x1d1397a6b),
((.stayc true 27 9), 0x3ab743),
((.stayc true 27 10), 0x3ac745),
((.hole 56), 0x9c879072),
((.stayc true 28 10), 0x3b6759),
((.incc true 28 10 56), 0x1db3aba73),
((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781),
((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9)))) ++ (((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ++ ((rows15 ++ (rows16 ++ rows17)) ++ (rows18 ++ (rows19 ++ rows20))))) ++ ((((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25))) ++ ((rows26 ++ rows27) ++ (rows28 ++ (rows29 ++ rows30)))) ++ (((rows31 ++ rows32) ++ (rows33 ++ (rows34 ++ rows35))) ++ ((rows36 ++ (rows37 ++ rows38)) ++ (rows39 ++ (rows40 ++ rows41))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9)))) ++ (((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ++ ((rows15 ++ (rows16 ++ rows17)) ++ (rows18 ++ (rows19 ++ rows20))))) ((((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25))) ++ ((rows26 ++ rows27) ++ (rows28 ++ (rows29 ++ rows30)))) ++ (((rows31 ++ rows32) ++ (rows33 ++ (rows34 ++ rows35))) ++ ((rows36 ++ (rows37 ++ rows38)) ++ (rows39 ++ (rows40 ++ rows41))))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9)))) (((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ++ ((rows15 ++ (rows16 ++ rows17)) ++ (rows18 ++ (rows19 ++ rows20)))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9))) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ (rows3 ++ rows4)) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 (rows3 ++ rows4) rows2OK (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK))) (C6Projection.checkJoin cut (rows5 ++ rows6) (rows7 ++ (rows8 ++ rows9)) (C6Projection.checkJoin cut rows5 rows6 rows5OK rows6OK) (C6Projection.checkJoin cut rows7 (rows8 ++ rows9) rows7OK (C6Projection.checkJoin cut rows8 rows9 rows8OK rows9OK)))) (C6Projection.checkJoin cut ((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ((rows15 ++ (rows16 ++ rows17)) ++ (rows18 ++ (rows19 ++ rows20))) (C6Projection.checkJoin cut (rows10 ++ rows11) (rows12 ++ (rows13 ++ rows14)) (C6Projection.checkJoin cut rows10 rows11 rows10OK rows11OK) (C6Projection.checkJoin cut rows12 (rows13 ++ rows14) rows12OK (C6Projection.checkJoin cut rows13 rows14 rows13OK rows14OK))) (C6Projection.checkJoin cut (rows15 ++ (rows16 ++ rows17)) (rows18 ++ (rows19 ++ rows20)) (C6Projection.checkJoin cut rows15 (rows16 ++ rows17) rows15OK (C6Projection.checkJoin cut rows16 rows17 rows16OK rows17OK)) (C6Projection.checkJoin cut rows18 (rows19 ++ rows20) rows18OK (C6Projection.checkJoin cut rows19 rows20 rows19OK rows20OK))))) (C6Projection.checkJoin cut (((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25))) ++ ((rows26 ++ rows27) ++ (rows28 ++ (rows29 ++ rows30)))) (((rows31 ++ rows32) ++ (rows33 ++ (rows34 ++ rows35))) ++ ((rows36 ++ (rows37 ++ rows38)) ++ (rows39 ++ (rows40 ++ rows41)))) (C6Projection.checkJoin cut ((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25))) ((rows26 ++ rows27) ++ (rows28 ++ (rows29 ++ rows30))) (C6Projection.checkJoin cut (rows21 ++ rows22) (rows23 ++ (rows24 ++ rows25)) (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK) (C6Projection.checkJoin cut rows23 (rows24 ++ rows25) rows23OK (C6Projection.checkJoin cut rows24 rows25 rows24OK rows25OK))) (C6Projection.checkJoin cut (rows26 ++ rows27) (rows28 ++ (rows29 ++ rows30)) (C6Projection.checkJoin cut rows26 rows27 rows26OK rows27OK) (C6Projection.checkJoin cut rows28 (rows29 ++ rows30) rows28OK (C6Projection.checkJoin cut rows29 rows30 rows29OK rows30OK)))) (C6Projection.checkJoin cut ((rows31 ++ rows32) ++ (rows33 ++ (rows34 ++ rows35))) ((rows36 ++ (rows37 ++ rows38)) ++ (rows39 ++ (rows40 ++ rows41))) (C6Projection.checkJoin cut (rows31 ++ rows32) (rows33 ++ (rows34 ++ rows35)) (C6Projection.checkJoin cut rows31 rows32 rows31OK rows32OK) (C6Projection.checkJoin cut rows33 (rows34 ++ rows35) rows33OK (C6Projection.checkJoin cut rows34 rows35 rows34OK rows35OK))) (C6Projection.checkJoin cut (rows36 ++ (rows37 ++ rows38)) (rows39 ++ (rows40 ++ rows41)) (C6Projection.checkJoin cut rows36 (rows37 ++ rows38) rows36OK (C6Projection.checkJoin cut rows37 rows38 rows37OK rows38OK)) (C6Projection.checkJoin cut rows39 (rows40 ++ rows41) rows39OK (C6Projection.checkJoin cut rows40 rows41 rows40OK rows41OK))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rowsWords : rows.map Prod.snd = rootWords := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  rw [rowsWords] at r
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 11 rootWords (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 6 16 good prog cert
  simp at hi
end Case0

end C6R7Projected
open C6R7Projected
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h76 h63 h64 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = false := Bool.eq_false_iff.mpr (fun e => h76 ((C6Projection.modelSeenZ z d' w' 76 (by decide)).mp e))
  have m63 : Higher.Six.model (C6Projection.ofZ z) d' w' 63 = false := Bool.eq_false_iff.mpr (fun e => h63 ((C6Projection.modelSeenZ z d' w' 63 (by decide)).mp e))
  have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = false := Bool.eq_false_iff.mpr (fun e => h64 ((C6Projection.modelSeenZ z d' w' 64 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0x8000000000100000140000000002000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x8000000000100000140000000002000000000000000000000 : Nat) = (2^85) ||| ((2^152) ||| ((2^126) ||| ((2^128) ||| ((2^195))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [m42,m76,m63,m64,m97]
