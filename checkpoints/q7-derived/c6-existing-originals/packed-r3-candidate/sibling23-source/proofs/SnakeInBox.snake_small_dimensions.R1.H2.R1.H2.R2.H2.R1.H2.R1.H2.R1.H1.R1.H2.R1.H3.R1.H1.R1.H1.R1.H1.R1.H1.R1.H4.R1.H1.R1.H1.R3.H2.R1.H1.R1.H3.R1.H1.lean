import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1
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
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x2041081101201401802003,0x2a03402803,0x8a03402803,0x4a05402803,0x8a05402803,0x4e05c03803,0x8e05c03803,0x20c2182302602c03804007,0x9204404807,0x5204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x9a0740880d,0x9a0b40880d,0x1222340880d,0x5e04407807,0x9e0bc0880f,0x21c2382702e03c03c05006,0x12223c0880f,0x87903,0x1220840880f,0x1220c40880f,0x12204406809,0x1220840880d,0x1220c40880d,0x12208408809,0x1220c408809,0x1220c410811,0x12214410811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x6a0740c815,0x6a0640a805,0x12a0d40c815,0x4504a03403805409004,0x8a903,0x6e07c0c817,0xae07c0c817,0x6e0640b807,0xae0640b807,0xae0dc0c817,0x12e0dc0c817,0x12e15c0c817,0xae0dc0b807,0x12e15c1b817,0x22c2582b03603c05c09006,0x720dc0c817,0x8b903,0x1320840c815,0x2302602c0380400640a008,0x2302602c0380400640b008,0x2302602c0380320580a008,0x2302602c0200320580a008,0x2302601c0200320580a008,0x2301601c0200320580a008,0x8c907,0x13607c0e81b,0x13616c0e81b,0x13616c1d81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x3a06c0a80d,0x7a0740d815,0xba0740d815,0xba0f40e81b,0x2382702e03c0400740a00c,0x3e06c0b80f,0x7e07c0d817,0xbe07c0d817,0xbe0fc0f81b,0x23c2782f03e04007c0b00e,0x4207c0c811,0x820840f811,0xc20840f811,0x420740c811,0x820840e811,0xc20840e811,0x820840c811,0xc20840c811,0xc210410811,0x6a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0xca0d416825,0x14a0d416825,0x2482903203405809411004,0x2482903202c05009411004,0x92903,0x6e0bc14827,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0x14e0dc14827,0xce0a413807,0x6e0bc13807,0x14e0dc17827,0xce0dc13807,0x620a413825,0x1520c414825,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a01c03005209812008,0x2501a01c03005209812008,0x94911,0x94919,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b41500c,0x2582b03603c0600b415024,0x96929,0xde0fc1782b,0xde0fc1780f,0x25c2b83703e0600bc1300e,0x97919,0x97929,0x620bc16811,0x620bc14811,0x820c417811,0xc417811,0x620b414811,0x820c416811,0xc416811,0x820c414811,0xc414811,0x10418811,0x760dc1a833,0xe60dc1a833,0x2642c83903a06c0cc11012,0x720dc1a833,0x7a0d419815,0xea0f41a833,0xea0d419825,0x7a0d412815,0xea0f41a825,0xea0f41a815,0x16a1d41e835,0xea0d412815,0x16a0d412815,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0x820f41c835,0xf21d41c835,0x9a929,0x9a92d,0x16e0fc1c837,0x7e0dc19827,0xee0dc19827,0x7e0dc13817,0xee0fc1b827,0x16e0fc1b817,0x16e1dc1f837,0x16e1dc1b827,0x26c2d83b03e0700dc13016,0x26c2d83b03e0700dc19016,0xfe1dc1f837,0x9b919,0x9b929,0x820e41b835,0x720dc1a829,0x720dc1a819,0xf20e41b835,0x820e41b819,0xf21041c837,0x720dc14819,0xf20e41b829,0xf20e41b819,0x1720e41b819,0x1721e41c837,0x820e41a829,0x820e41a819,0xf21041c835,0xf20e41a829,0xf20e41a819,0x820e414819,0xf21041c829,0xf21041c819,0x1721041c819,0x1721e420839,0xf20e414819,0x1721e41c819,0x2702e03c0400720d81a028,0x7a0ec1581b,0xf60f41d81b,0xf60fc1d81b,0xf60ec1581b,0x820f41d835,0xfa1041e83b,0x7a0ec1a82d,0xfa0f41d835,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a1f41e835,0x1822f42083d,0x820fc1d837,0x820fc1b82f,0xfe1041f837,0x17e1041f837,0xfe1041f82f,0xfe1041f81f,0x17e1fc2083f,0xfe0fc1b82f,0x17e1fc1f837,0xfe0fc1781f,0x1822fc2083f,0x820fc1e839,0x1821041f83d,0x1821041f839,0x1821041e839,0x500600410780e018020,0x5006004107c0e018020,0x5006004107c0f018020,0x5006004107c0f01c020,0x5006004107c0f01c030,0x2803002083e0780e018020,0x5002083e0780e018020,0xa0919,0xa0929,0xa092d,0xa0935,0xa0937,0xca13424845,0x9a12422805,0x5106206409811421004,0xa2903,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce12423807,0x28c3183305609c11c21006,0xa3903,0x1921a424847,0x290320340580a012422008,0x290320340580a012423008,0x2903202c05009211822008,0x2901a02c05009211822008,0xf21a42c849,0xa4919,0xa4929,0xd613c2684b,0xda17426845,0xba1342280d,0xda1342280d,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983302e05009a1282200c,0xa6929,0xbe13c25847,0xde17c27847,0xbe13c2380f,0x19e17c27847,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3383705e0a013c25046,0xa213c24811,0xc214427811,0xa213424811,0xc214426811,0x14426811,0xc214424811,0x14424811,0x18428811,0xe616c2b853,0x548690720b414c21012,0x5486905a0ac14c21012,0xa9903,0x1ae1dc2c857,0xae14c23817,0xbe15c23817,0x1ae17c2b847,0xee15c23817,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0x2ac3583b05e0b015c29046,0xc217c2c857,0x1be35c2f857,0xab919,0xab929,0xab92d,0xab937,0xab941,0xab949,0xab94f,0xc21642b849,0xf21842c857,0xc21642b819,0xf21642b849,0xb215c24819,0xf21642b819,0xf21842c849,0xc216424819,0xf21842c819,0x1b21e430859,0x1b21842c819,0xf216424819,0xbe1742d81b,0xb614c2581b,0xf616c2981b,0xf616c2581b,0xc21742d84d,0xfa1842e85b,0xfa1842e84d,0xc21742681d,0x1ba1842e84d,0x1ba1f43085d,0x1ba1f42e84d,0x5706e07c0ba1682601c,0xae903,0xc217c2d84f,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xfe17c2b84f,0x1be17c2b84f,0x1be1fc2f857,0x1c237c3085f,0x1c21842e859,0x1c21842e821,0x580700610b816028020,0x580700610bc16028020,0x580700610bc17028020,0x580700610bc1702c020,0x2c03803085e0b816028020,0x580700610bc1702c050,0x5803085e0b816028020,0xb0911,0xb0919,0xb091d,0xb091f,0xb0929,0xb092d,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0957,0x1c619c32863,0x1c61ac33863,0x1c61cc33863,0x1c61cc35863,0x2c41c8350660c818c21022,0xb1903,0xb191b,0xb1953,0xda19431845,0xda19431825,0xea19431845,0xca18c22825,0xde19c31847,0xde19c31827,0xee19c31847,0x1a433849,0x1a432849,0xf21a432849,0x1e434849,0x1e434829,0x3a43c869,0x1a424829,0x3a434849,0x3a434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x74869,0xf61bc35863,0xf61ac3184b,0x2d43a83d06e0d81ac2502a,0x1b43584d,0xfa1b43584d,0x1b43284d,0x1f43684d,0x1f43682d,0x3b43e86d,0x1b42682d,0xfa1b42682d,0x1da1f43684d,0x7686d,0x1fc3786b,0x1bc3582f,0x1fc3784f,0x1fc3782f,0x3bc3f86f,0x1bc2782f,0x3bc3782f,0xfe1bc3584f,0xfe1bc3384f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x7786f,0x37869,0x36869,0x34851,0x34831,0xb806e0d81a028030,0xb8907,0xb8911,0xb8919,0xb8929,0xb8941,0xb8949,0xb894d,0xb8961,0xf61d439863,0xf61cc31853,0xf61cc31833,0x2e43c83d0760e81cc29032,0xf21dc3a873,0xfa1e43a873,0xf21d439835,0xfa1d439835,0xfa1e43a865,0xfa1e43a835,0x1ea1f43c875,0xf21d432835,0x1ea1e43a835,0xfa1d432835,0x1ea1f43a835,0x5d07a07c0ea1c832034,0x5d07a0780ea1c832034,0xba939,0xba963,0xfe1e43b873,0xf21dc39857,0xfe1e43b867,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc33857,0xf21dc33837,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xfe1dc39837,0xfe1dc33837,0xfe1dc2b837,0x1ee1fc3b837,0x1ee1dc2b837,0x2ec3d83f0770e41982b036,0xbb91b,0xbb975,0xf21dc3a839,0x1f21e434859,0x5e07c0790e81a02c038,0x5e07c0790ec1a02c038,0x5e07c0790ec1d02c038,0x5e07c0790ec1d034038,0x5e07c0790ec1d034058,0x5e03c8760e81a02c038,0xbc911,0xbc919,0xbc91f,0xbc929,0xbc92d,0xbc935,0xbc937,0xbc941,0xbc949,0xbc94d,0xbc957,0xbc961,0xbc96b,0xbc971,0xbc973,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3d83b,0x2f43e83f07b0e41a82d03a,0xbd933,0xbd953,0xfa1ec3a86d,0xfa1ec3a83d,0xfa1ec3683d,0xfa1d43685d,0xfa1d42e83d,0x5f07e07d0e81b02e03c,0x5f07e07d0f41b02e03c,0x5f07e07d0f41d02e03c,0x5f07e07d0f41d03603c,0x5f07e07d0f41d03605c,0xbe919,0xbe929,0xbe92d,0xbe935,0xbe937,0xbe941,0xbe949,0xbe94d,0xbe961,0xbe971,0xbe979,0xfe1ec3b83f,0xfe1dc2f83f,0x5f87f07f0ec1b82f03e,0x5f87f07f0f41b82f03e,0x5f87f07f0f41d82f03e,0x5f87f07f0f41d83703e,0x5f87f07f0f41d83705e,0xbf919,0xbf929,0xbf941,0xbf961,0xbf971,0xbf979,0xbf97d,0x21441803,0x21c41803,0x12a23442883,0x15226448889,0x19226448889,0x1922a448889,0x3205409811221842008,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x1aa2744c895,0x1aa2d44c895,0x1aa2644a815,0x1aa2d44e895,0x1aa2d44a815,0x3505a09c12a24842014,0x2d04e09812a24842014,0x1b23544c895,0x1ea3545a895,0x16e27c4c897,0x1ae27c4c897,0x1ae2dc4c897,0x16e2644b817,0x1ae2644b817,0x1ae2dc4f897,0x1ae2dc4b817,0x3585b09e12e24843016,0x3584f09812e24843016,0x2d84f09812e24843016,0x1722dc4c897,0x1ee35c5b897,0x1722644b895,0x13225c4a819,0x13225c44819,0x1722644b819,0x1422644a819,0x1722644a889,0x13225444819,0x1722644a819,0x1b22844c819,0x1b226444819,0x1b22e44c819,0x3605c0a013225044018,0x3605c0a013225844018,0x3605c09912c25044018,0x3605c0a01322584a018,0x3605009912c25044018,0x2e05009912c25044018,0x3605c0a01322584a088,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x1422744d895,0x13a26c4a88d,0x17a2744d895,0x1ba2744d895,0x1ba2f44e89b,0x14227c4d897,0x13e26c4b88f,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x14227c4c891,0x1822844f891,0x1c22844f891,0x1422744c891,0x1822844e891,0x1c22844e891,0x1822844c891,0x1c22844c891,0x1c230450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x1722d4548a5,0x16e2bc548a7,0x15e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x1d22e454829,0x1d22a444829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a05c0a914c29044028,0x3a0580a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x1762bc568ab,0x1762bc5582b,0x17a2b4558a5,0x17a2b45588d,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x2f0580ad1542904602c,0x1de2fc578a7,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b8580af1542984702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1822fc588af,0x1622bc54891,0x1822c457891,0x2c457891,0x1622b454891,0x1822c456891,0x2c456891,0x1822c454891,0x2c454891,0x30458891,0x1762dc5a8b3,0x3c85d0b616628849032,0x3c85d0b416628849032,0x1722dc5a8b3,0x17a2ec5a8b3,0x1ea2e45a8a5,0x1ea2e45a835,0x17a2d452895,0x1ea2f45a8a5,0x17a2d452835,0x1ea2f45a835,0x3d05e0b816a2904a034,0x3d05c0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x1ee2e45b8a7,0x1722dc53837,0x1722dc4b837,0x1ee2e45b837,0x16e2cc53897,0x1ee2dc598a7,0x16e2cc4b837,0x1ee2dc59837,0x1ee2fc5b8a7,0x17e2dc53837,0x1ee2fc5b897,0x17e2dc4b837,0x1ee2fc5b837,0x1ee2dc53897,0x16e29c4b837,0x1ee2dc53837,0x1ee2dc4b837,0x3d85f0b71642984b036,0x3d85f0b816e2984b036,0x3d85f0b816e2c84b036,0x2f85c0b71642984b036,0x1822fc5c8b7,0x1822e45b8b5,0x1722dc5a8a9,0x1722dc5a899,0x1f22e45b8b5,0x1822e45b8a9,0x1822e45b899,0x1f23045c8b7,0x1822e45b839,0x1722dc54899,0x1f22e45b8a9,0x1f22e45b899,0x1722dc4c839,0x1f22e45b839,0x1822e45a8a9,0x1822e45a899,0x1f23045c8b5,0x1722d454899,0x1f22e45a8a9,0x1822e454899,0x1f23045c8a9,0x1f23045c899,0x1f22e454899,0x3e0600b91682a04c038,0x3e05c8b61682a04c038,0x17e2f45d89b,0x17a2ec5989b,0x17a2ec5589b,0x1f62f45d89b,0x1f62fc5d89b,0x1f62ec5589b,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1822f45d83d,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa3045e83d,0x1fa2f45a8ad,0x1fa2f45a83d,0x1fa2f45689d,0x3f05e8ba1682b04e03c,0x3f0600bd1742b04e03c,0x3f0600bd1742d04e03c,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5d83f,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5b83f,0x1822fc5789f,0x1fe3045f8af,0x1822fc5783f,0x1fe3045f89f,0x1822fc4f83f,0x1fe3045f83f,0x17e2ec5b8af,0x1fe2fc5d8b7,0x1fe2fc5d8af,0x1fe2fc5b8af,0x1fe2fc5b83f,0x3f85f8ba16c2b84f03e,0x1822f45c841,0x2023045c841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1d236464849,0x1d232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b86f0cf1943184704e,0x3b86f0d019e3184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x3b86f0d019e3286308e,0x1a233c66891,0x1c234467891,0x34467891,0x1a233464891,0x1c234466891,0x34466891,0x1c234464891,0x34464891,0x38468891,0x1b635c6a8d3,0x1ea3746c8d5,0x1ba3646a895,0x1ea3646a895,0x1ea3746a895,0x7a0dc1aa34862094,0x7a0d81aa34862094,0x6e0d81aa34862094,0x7a0dc1b0354690c4,0x1c23746c8d5,0x1f23d46c8d5,0x1fa3d46e8d5,0x1be3646b897,0x1ee3646b857,0x1ee37c6b897,0x1be35c4b857,0x1ee35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x3d86f0d81ae34863096,0x1fe3dc6f8d7,0x1c23646b8d5,0x1b235c6a8c9,0x1f23646b8d5,0x1b235c6a899,0x1f23646b8c9,0x1c23646a8c9,0x1f23846c8d5,0x1c23646a899,0x1c23646a859,0x1f23646a8c9,0x1b235464899,0x1f23646a899,0x1f23646a859,0x1b23544c859,0x1c236464899,0x1f23846c899,0x3e0700d91ac3204c058,0x1be3746d89b,0x1f63746d89b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8d5,0x1ba36c6a8cd,0x1fa3746d8d5,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1c23746a85d,0x1fa3746a8cd,0x1ba3546689d,0x1ba3546685d,0x1fa3746a89d,0x1fa3746a85d,0x1fa3746685d,0x3f0700dd1b43304e05c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1c237c4f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1be36c6b85f,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1be35c6789f,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x3f8700df1b43384f05e,0x3f8700df1b43584f05e,0x3806f8da1ac3384f05e,0x2023846f8dd,0x1c237c6e8a1,0x1c237c6e861,0x1c237c6c8a1,0x1c237c6c861,0x1c237c68861,0x1c237468861,0x2023846e8a1,0x2023846e861,0x1c237450861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x3e4748c9,0x3e4748a9,0x3e474869,0x3a4648a9,0x3a454869,0x1f23a4648a9,0x1f23a454869,0x3e0748e61c832054068,0x3f4768cd,0x3f4768ad,0x3f47686d,0x3b4668ad,0x3b46686d,0x3f0768ea1c83305606c,0x3fc778cf,0x3fc778af,0x3fc7786f,0x3bc678af,0x3bc6786f,0x3bc5786f,0x4047f8ef,0x778ed,0x404778e9,0x778e9,0x808ef,0x778d1,0x768e9,0x808ed,0x808e9,0x748d1,0x748b1,0x808d1,0x800ee1d83a0680b0,0x1fa3e47a8d5,0x1fa3e47a8b5,0x1f23d46a8b5,0x1f23d46a875,0x1fa3d46a8b5,0x1fa3d46a875,0x1ea3545a875,0x3f07c0f51e43905a074,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1f23dc6b877,0x1f23dc5b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1fe3dc5b877,0x1ee35c5b877,0x3f87b8f21cc3585b076,0x3e07b8f21cc3585b076,0x3f87c0f71e43985b076,0x2023e47b8f5,0x1f23dc7a8e9,0x1f23dc7a8b9,0x1f23dc7a879,0x2023e47b879,0x1f23dc74879,0x1f23dc5c879,0x2023e47a8e9,0x2023e47a879,0x1f23d4748b9,0x1f23d474879,0x1f23d45c879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fe3f47d87b,0x1fa3ec6d87b,0x1fe3ec5d87b,0x3f87d8f21d43685d07a,0x3f07d8f21d43685d07a,0x1fa3ec7a8bd,0x1fa3ec6e8bd,0x1fa3d4768bd,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3b46e8bd,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x1fe3ec7b8ef,0x1fe3ec7b8df,0x1fe3ec7b8bf,0x1fe3ec7b87f,0x1fe3ec778bf,0x1fe3dc778bf,0x1fe3dc7787f,0x1fe3dc6f8bf,0x1fe3bc6f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x4047f8fd,0x2023fc7e8c1,0x4047f8f9,0x2023fc7c8e1,0x2023fc7c8c1,0x4047f8e1,0x4047f8c1,0x2023fc708c1,0x4047e8f9,0x2023f47c8c1,0x4047e8e1,0x4047e8c1,0x2023f4708c1,0x4047c8e1,0x4047c8c1,0x2023e4708c1,0x404708c1,0x1c225430815,0x1f22543c815,0x18225c20817,0x7c8d712e1e42b817,0x608a513210412819,0x648a513212412819,0x608a713210413819,0x5b8a91320dc14819,0x7e8a91321f414819,0x648ad13212416819,0x6b8b313215c19819,0x648b51321241a819,0x608b71321041b819,0x6b8b713215c1b819,0x708b71321841b819,0x608bd1321041e819,0x6b8bd13215c1e819,0x7c8bd1321e41e819,0x6b8c113215c20819,0x708c113218420819,0x18226420819,0x7c8c11321e420819,0x19226424819,0x7e8c91321f424819,0x7c8cd1321e426819,0x7c8cf1321e427819,0x6f8d713217c2b819,0x708d71321842b819,0x1ae2642b819,0x7c8d71321e42b819,0x7c8df1321e42f819,0x1c226430819,0x7c8e11321e430819,0x7f8e11321fc30819,0x7c8ed1321e436819,0x1f22643c819,0x1c229430825,0x18229c20827,0x19229c24827,0x1822a420829,0x7c8c11521e420829,0x7c8d71521e42b829,0x1822cc20833,0x1822d420835,0x6b8c116e15c20837,0x1822dc20837,0x7c8c116e1e420837,0x708d716e1842b837,0x1ae2dc2b837,0x7c8d716e1e42b837,0x1c22dc30837,0x7c8e116e1e430837,0x1822f42083d,0x1c22f43083d,0x1f22f43c83d,0x1822fc2083f,0x1c22fc3083f,0x1f22fc3c83f,0x19230424841,0x19e30427841,0x1ae3042b841,0x7c8d71821e42b841,0x1ba3042e841,0x1be3042f841,0x1c230430841,0x7c8e11821e430841,0x1de30437841,0x1ee3043b841,0x1f23043c841,0x1f63043d841,0x708cd19218426849,0x1ae3242b849,0x1c232430849,0x7e8e11921f430849,0x7f8e11921fc30849,0x1f23243c849,0x1fe3243f849,0x19e3342784d,0x1c23343084d,0x7c8e11ae1e430857,0x7d8f91ae1ec3c857,0x1c237c3085f,0x1de38437861,0x1ea3843a861,0x1ee3843b861,0x1f23843c861,0x1f63843d861,0x1fa3843e861,0x1f63e43d879,0x1fe3e43f879,0xb,0x8b,0x13,0x93,0x4c018,0x23,0xa3,0x54028,0x5602c,0x5702e,0x5a034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0xd4,0x6b056,0x70060,0x7c078,0x7e07c,0x7f07e,0x3506604c,0x1f83303e04c,0x1fc3383f04e,0x8304600c,0x15f20d,0x1692bf,0x1732d3,0x17d2e7,0x1872fb,0x88050020,0xc9187a21,0x19c325,0x1a6339,0x1b034d,0x8c058030,0xdd9b0a31,0x1c5377,0x8e05c038,0xe81c5a39,0x1da3a1,0x1e43b5,0x1ee3c9,0x91863046,0xfc9eea47,0x9286504a,0x2033f3,0x1021f9a4b,0x94068050,0x107203a51,0x107a04a51,0x94869052,0x21841d,0x21941f,0x10ca0ea53,0x9606c058,0x111a18a59,0x112219a59,0x22d447,0x22e449,0x23745b,0x23845d,0x24146f,0x242471,0x24b483,0x24c485,0x9b07606c,0x12b24ba6d,0x12ba4ca6d,0x2604ad,0x2614af,0x26a4c1,0x26b4c3,0x2744d5,0x2754d7,0x9e87d07a,0x27f4eb,0x13fa74a7b,0x140100,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x150295a07,0x8284500a,0x155aa0a0b,0x2b5557,0x84849012,0x1602b5a13,0x2ca581,0x8704e01c,0x2d4595,0x16aacaa1d,0x8784f01e,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x1752dfa23,0x175ae0a23,0x2f45d5,0x2f55d7,0x2fe5e9,0x2ff5eb,0x3085fd,0x3095ff,0x312611,0x313613,0x31c625,0x31d627,0x8e85d03a,0x326639,0x32763b,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x9686d05a,0x3776db,0x1bbb6ca5b,0x3816ef,0x99072064,0x1c6381a65,0x99873066,0x396719,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x1ba637386e894e702fc08b818303bd1fb6147823705710a5e0d28325052e1fb41c183fa94e30cb40d483fa94df07cc1034a278216289a536c2a5058929ae08b81d2857f0afc02682c294d304cc09780f494cf1f6c2624a2b846e28aa532c5bf0f1a1f42531c4ed0b9218ba530c62f0a9a18b2367c2c900f903be18880ee820f025c3674103820e040a52fc0fd01e92976300860b0989050e09b814301d1245e33784c48d4b1a74352869e8dd31ba4149891694b705ac1ce83b8949318b431785e1149129663ac87f294af06e40ea4a5585de0ba2529c00f144129463fc87f30baa19c42624a4f87b20aea526c5e9149718e4302c6051493185c2624a4789ba174c00384c494731d1c41287ca92370e2c174465d80e228e219fc33f06720cf432e891a948b0cf40814a4387b20ae2520c09114811c362f4874e8d871c3432e446b8b8a13b423544b989de1b0c25c450981c214222a0c54109f61482284c50911f911ee0f280f488d712ec235847a905b152c415862c8e9f13c4416862c891715243a7851880e3122c038890c9483028c16582b8947f18343174a3d8a921d2428c46c589de1b1450c447b897612cc23f847a94771d443244a39920212244794a3788e616f425840c389ae1242011c0c3004603a251ac2eb05d128ce2d58a31890e12ca517c0c101e928b63018630945700bc0274a298d0e12043444a27806a013a24bc4b9092e12c2512c0d301d5288e40f86f50e69288641486d90e65287e2438a18943b11cc2e084b09437121c50b4a19887616c42594a178b4a11cc25b4a1586f61e5a509c6ed0fb31bdc26246798cf21b543ec86ce8e8b1d141744a1189de1cca507c2bf140f10bc20f498d872a0de414083c081df034c06080ee8017002c50846c98d92281a4c5c98d1315282e3a4874b01d5124e03684928e8b0bac008474385420e4c20f474182fa0de41db473f817a09ec15d46cd887a1932321c90711f6190c365c4410ca91b265058a0f0017284c50a8a19142d00260058745001119de0058743001119d60058741001119ce005873f0011001e36680068ce31b2c003466f8d92001a007c677001d19b633a800e8cd719cc00746698ce2003a333c66f001d190e336800e8c8319ac007463f8cd2003a31ec667001d000e0058643000518ee00586410005176e005863f00051766005863d0005175e005863b000517562ed80068ba7176400345d18bae001a2a8c5d5000d153e2e980068a9b1744003454b8aa2003a2a4c54f001d151e2a6800e8a8b152c00745438a92003a2a0c547001d13e62a2800e89ef150c00744f58a82003a279c00309f2002a278c4f7001d13be27a800e89db13cc00744eb89e2003a274c4ef001d139e276800e89c713ac00744e189d2003a26fc4e7001d1376271800689b7138400344d989be001a26bc4dd000d135626d800689a7136400344d189ae001a267c4d5000d133626980068997134400344c9899e001a263c4cd000d13162658006800b001c26480048987001c26380048983001c2628004897f001c261800488df001c260800488db001c25f800488d7001c237800288d311b4007400d801e11ac0064467801e11a40064465801e119c0064463801e11940064461801e118c006445f801e1184006445d801e117c006445b801e11740064459801e116c0064457801e11640064455801e115c0064453801e11540064451801e114c006444f801e1144006444d801e113c006444b889a003a224c44b001d1116224800e88831114007443f8882003a21ec43f001d10ee21e800e887310ec0014001800610e40004437800610dc000436b86d600221b4c36900110d9e1b3800886370c6c00443198632002217ec2fd00110bee17d800885f30be400442f785ee002217ac2f500110bce179800885e30bc400442e985d20022173c00905ce002a172c00905ca002a171c00905c6002a170c00905c2002a144c28900090a1e1438004850b0a1400242838506001211fc23f001908f611e800c847708ec00642398472003211bc237001908d611a800c846708cc0064231846200320cbc197000906560ca80048327064c00241918322001208dc11b0019046608c800c822f045c0064115822a0032089c11300190446088800c821f043c006410d821a0032085c10b00190426084800c817f02fc00640bd817a003205dc0bb001902e605c800c816f02dc00640b5816a0032059c0b3001902c6058800c815f02bc00640ab81560012054c0a90009029e0538004814b029400240a18142001204fc09f0009027604e80048137026c0024097800a025c0034095800a02540034093800a024c0034091800a0244003408f811e0012046c005011a001a045c0050116001a044c0050112001a02ac00d00aa003a029c00d00a6003a028c00d00a2003a027c04f00190136006804d001d012e006804b001d01260068049001d011e0068047001d01160068045001d010e0068043001d01060068041001d00fe006803f001d00f6006803d001d00e60068039001d00d601a800c806700cc0064031801a00c4007402f805e0032016c02d001900ae006802b001d00a6014800c804f009c0064025804a0032011c02300190086010800c803b0074000401b8036000200cc0190001005e00b8000802b0054000401380260002008c0110001) (ReplayFast.packedGroup 6 0x1a445888710dea01f448a81e1109706e40ec47bd91e223b431d85d91206151c2788a610c5e131437b84d50d45199614083c711fe242c48786a700ea10dc478805b0d5e19943de86db0db21b4423e8913095212741bc83bb078a212c444800f0e692226140837907760f4437a89150a92214405d81a503722a7a428c8891205212e33a80090c76176438f86a30d3e01a442880850f6202ec41189028f7b23fc485890f0d4e19cc004863b0bae1a241bf8a530f2d199648788ff00b61abc48586a70c76175c33286890f86003c39946af886e23c427584ef08f9199647f805b121e10dc47886db10fa11f228ec49d0d39142603486a48a0b0d0c54b447b921619cc004863b0bae1a1c34286d90f2d0f1e485890f0d4e01d433a80090c76175c51486db0db21b4448986af05021ef441e8aa9120602ec1e385c10a0a168c23d831315060fd448c86f50f6111ee487800f0a92240c05d883d050219d400485db0bb211ec48a87b1037224640348a8300fa0c440f0842902ba0f140ea81d902ae0eec086850907e623f428e84250846113c3b686f9055a160e332890888f7243c41e82810dea0c141fa43c7921e0a0435386db0da22aa4481883d01760f1c37a8a2309de0c141fac63b0bb20ee454183c50d3e01ac03e43c78db2244c36b89070502240c353883d0a9202ec36e8675001224540dc83c707ea0c4c188847b0a3e160c2c987b08b07147c31d85d90d421a8c03485910b0511ee48184fb09fe23ec089802f065a06a423d81d48b07147c28b85090876055c0ae807c87eb240c48a81b9017618ec2ec83b907a20f3c0ea81d9022606b40d288fb09f612041fa86a10d4601a45418581109605621fac6750012160c3d843c7920624540dc8913120e0a0441e80bb046a23d400188eb11de1bcc37c86f712120f1c030830507720f4421983d503aa076420f8423008a06ac1a183f5155a086a1e3c9130502240c05d83c7060a0ee21e3c9151206241c11a88f5000623ac47783d108660f1c1ea81d503b2107c2118045007e06ac1a183f5043602b4556c1eb152d2aa6487883d0502151c2dd8aab155120f631d85d9072a0e741d0883d12292aae48784f111e223b441a8a230fb2245437986f90dee06e448484c5152218e430188fd068a107c219830507712aa62dd8547110e24541ca88351111295e24c87b09113221c2788675001223c4476863b0bb2298431784c50c161bdc26a87b10d45221e27888f111da1814411862e8fb313c441a800f0e691ef648786af0502242c2eb86a70c7628a436c86d10db601d447888ed0bb21e342e1868508f211cc3ec854709e220cc4438a610c5e18b426284d50ac21bdc35187350d3e1ef423188890a2d221e487883309e2151c2e1800111e218ec2ec80bb110e224c458807b0852226448a8395037224643de8a570e6a1a7c231806b092a135428b85610c71295e48a86f30df2242419b841e92330004478863b0bb21a8434e86f711af01ac24a48998c7617643cc883d8dea1a823ecc2810cee000400488f10c76176448180bb00f6078441787d9037206ec48a87990dea1a843518811107a226424a88d709821f923ecc90302360752357c90b0d4e24443c685c3105e1aba374c11b14ad1abe48887490f95185e488863b0bb201a4035869f0e3e1d243e54075921623c4476863b0bae05c40b4817302da059403a8911120623e447f86ab0a8e28a43c6868508f211dc23986af1552185c0408051017a2aac487846310661b4439a86e394c21f6230bc9110f1a240c35582c90c2e243c41987490f95185e48889030a8e2aa435588f111da18ec2ec80bd052608ec37184f110661b443918a610c5e131430b84d5122a1a7c15082c48d5f05b447c8905087e1aba371c90f052608fc15c42958f322452149c29505261ba43718918955711dc47c89030a8e244435580010cea23c447688f700a202f448788330da22994530862f0c5a1e7c26285610c221484284850c95531aac48188f111da18ec2ec827904e6243c27888330da218b43178a911477135426e869e8d5f24142ec85d702e205b448888f90d5e28ea553c39304e20ee2552c4f709c2111423446c388ce1b0c5434aa38c5e204c4068007150d008601081f7040d2a0e1ce806915060ee22b7c2a1057512062b784810ae114be29785510a552a8627187010e6d2a0605e8a808873132421c847c8cff1f4c33f87cc8f17170c3c587d2953f046c0ef4a9d804207ec00f4a9b809a010c10e821b051207b454cc08f013200424d8c8f511ee26c24cbc8eb11da265a4cec8ef11e2267254bc3e107c60f941f38a9585d20bb404740fb806a042451540f781ee011407d41db834a02fc1fd84150571024604880b7014507660ec804b03b52a4e35a86d70e652a462ee85e709892a3e2f68638951b0de40d283c107a2076a405c80b0eda107a511c00f14452a2e1ce83931202183448a44fd8e820de413a83bd0f562432065c4fd019623ea0d1c1990346023a544c45d08ae175c2ec864a8a07116422b84bb11e513ce27988fb11fe032c2814a8789c213a42624a8582320c2c07440338066007a541c3c500f92a06137806900f9291601a8a4494ff08cc034829f00fa29f616482ba94f717842f884c494f310541fd4a77817a0094034816d010909b61ce826d077129d62a588210c5d))) ((.seq (ReplayFast.packedGroup 6 0x23d400188eb11de06940ef81e3085a03a40758023083e108c06280d901ae00441a083e114690fce485890f0d4e288c48a8a5312260c540ad88f900ea0a0441e831108f6187408b85770a960fca2bbc1b901760a04485863b0bae075454683d10aee23fc1dc878d0d090fce48786a7144624540dc88f9022e02ec5298913107a003c47888ed106a1f6439986f90dda1bdc36d84c507e603ac06980db11fa180c34a83b907a210cc0ef880b035214ec29188fa8d2b218444988b112310fce0f1842b0792077c21183f30781187648786a714a6244c47c8311107a0a045118915001e23c44768903106a152c3ec87330dda1bdc36d84c514c2164c2b983c9077226342df88fe8b27240c088810b11f623f42ef8a2c8ae7240c53088f901d203ac06988fd0c0618c42ef857311f6030447f447b921e242c353883d1446003c33a800911e223b423d8903106a152c3ec87330dda1bdc36d84c514c21efc2bd87b088f7243c48586a702b623e418a83111446245403a80bb022e06e423d854b09f2075447e81e3144911ee485890f0d4e288c48a81b902b623e408b80bb14a6244c18a8311107a01d433a80090c76175c23d87b10f721a142bb88bf03a915de02d828103c20f4403d898d09fb11cc47f449983aa077c2f1863888f7045c05d8311121e242c353883d0502244c2bd879f09fa185c1dc88ff0db61b441e88aab03a90c560ad88f91216243c35380750cea002447888ed0c7617642eb89050cd6193c326845f089e118421e847b122220f418a8a531446244c48a85770f6212642c685930af6173c05d811703721cec34f86f30df21bb437b89090c2e1b6c38f84c509fa23fc30e81d50bba18e230ec91511f2078c21680eb083e034c1a3824889fb045c05d8911034a13f41e881de8c2f244c488890b0ce6002431d85d70d1228a450a45cf920620d43174577921e242c35385d70bb22414335864d08be11ec488864f02b623e418a8a531226288c48a883d087a1184227807511e223b430b87350e661bcc37c86ed0dee1b6c48484c50aee187402581170e7615e44284577922220f40dc81c50386240c428863111fa15cc2a885cf0aee14f230ec915120a19ac2eb85d90c9e23e44888315107a193421e8461089e187434a890310a215e413a83b908660f2420f80eb068a0d1c06d88fd0c0614d202dc47900b623fa2bcc63b0bb21a742bc89188d2b244448285d70bb219ac326843d017607540ef85e30d2a1cee13a8a828d2b24142eb85d90cd6193421e846108be18ec34e89190af2162c31c461d922a244441e88f903c60f4421680eb0772107c06980db04ea0d1c47e89190c3a14d230bc90b0d4e244441e863b0bb2175c41a89030176045c0dc81d507a20ee41de827506f61a8438f868888f7243c482866b0bae176448586a70e8e193a1e3c0db049314d447e415b9216243c35385d90bae056c482866b087e19320adc90b121e1a9c23d883d12221e840ad89030a8e171c278883314c218b439c86db0da21ef20adc47b121e242c353883d12221e841e388ff0c7617641248915074e056c34e89130f122aa2124c47b121e242c353883d12221e8431d85d90dea226435182490d29056e0d2890b0d4e20f448887a100ea18ec2ec85d702b60e9c34e86a100d6185c3a487cd0e3e1cec24e86868e7702ec485863b0bae20cc38f81d90d0e078402d80828c2f20f448887a10b9616cc48c447b878e23fc485890f0d4e01d431d85d90bae11ec4888a130176185c1398899122a06e439d86890d0e1e2402d89130d5e069455886a10de61be455789088e77243c48586a71222226448a81b9017623fc36c8913034a1cec37986f9155e2422444c6d7120e1b64444473b9216243c36b89070db202ec47f86a70c76176434f86a10e762aa2509c90b121e1a9c47888ed1206151c2e384f11066298431687390db61b4426286f70fb11ce6485890f0d4e23c4476863b0bae1a1c39c84cb1425185e23d8911078e23fc485890f0d4e18ec2eb86170d0e016c357882f001e1cca558c90f0f66003c3994aaf866e2a7c216841e8c2f11ec34a80bb12220f1c47f890b121e1a9c03a843711e218ec2eb86db0db2244c0d28aaf0d0a016c23e84a90c2e02140f08ab10f3224540dc8a9e9563244431d85d90d461c7c3e84aaf921e1b6448981a50dae241c05d86a70c76176439d869d0d4601a437a891503722224207840503b2216c03e473b922606943cc8915037222242078a9e8d2b02ec48883c711fe242c48786a700ea2aa43c4882f0e76244c3cc8695034a245439c81b90dae241c444840f153d2aa6485863b0bae1a1434486db0cc91cee03580bb12220f1c47f890b121e1a9c03a800111e218ec2eb8789122606944178aa90e761a1c37a86f700b612743328915092a1abc04284cb037215e42c5873303c2003431c81d88e77243c3538aa90e731cec2338738955324443c4890f0d4e1b5c4838aa909421d243e64aa9817601f42028889852e244a332c8ff086e23c402d849d08f911ee1e388ff1216243c35380750c7617642eb82810cca1a1c34286db0db21b5c368837f1226241c23d87c30f921ee43de80bb034a22240358aa90d4221c403e8405052d2aa614087b91226069444486f50d2e24540dc8aa903b2218444989189553103c14b4889817618ec2ec869d0d46) ((.seq (ReplayFast.packedGroup 6 0x1aac11f80bd0d321f342a586390c5a07240d286e103be045c3a488f88dc302f40f082d70d2a217415c46998f12244c3c688ff05261aac11f80bd0f321e843cf87b5122a1b84421869905420b141648a81097a216c230862c9087245431d85d90d3e210c2a5862c908701ac05e81b9034a152c31c86e310ce127c42e82b905ae0b540ef8157022e210c434c51911f11b8648a891305261c8c15c82d70dc2137431986390372069402981de8dc324543378723052623c44768869098a1b84483886b0c5a18cc27b81c50c4d21ae15c8415052e244a434c72305720b5c48a891310d206e40d28a9e90d3152c530473190b2242c0ad843905261aac11f80bd00ea23d400188eb11de23c4476863b0bb2175c232873109da138415c8415085e0b2403d807d15021a5402d806b00c201943cc87a10f921a1434f89150f1a1e243c787b70f6619bc47f8913150e015c02c80950022026404783e507fe108c0d285e3038a18d242cc90b0d56175c0ad82790bb224143a386488f8b242c31d85d70b7e17243e286850f8313341d246e38c76176451d443982b6242c355823f00ea23c431d85d90bae1a2451486870f12016c48986e3087215dc23684e9099620fc42c827904de241443086490f8a1ed43e0863910ce1a72324c64908c6193a433c58b0f71218648285d90bae0034230864c90b302f403d82c90f8520fe41f885185561c5448a483f8f9218ec2ec86a10d460a843dc89150b1616b4447881d0c651f2631d85d90f321e7c48a87b905560a8434f47c385760b1414787288f73000447888d68e53176c2eb89070cce195a371c7891226016c3c786ab047e02f42ed863b0bb2175c2e48471093a129c28e87990f421ed43d9891509921a7c15587bb04f21ee415d82c50e521b8c147845b0f7f195c48347b98a961ee23ddc5d90bae192448247b9922a172448988ff017a0b5c16987b90372069409b81df107e045c28b88f88f7310bc48a82ab09da172447888ed14c629840e284dd083e1314383833712111b8e27688f111da217437686e2899302f4436806904de0a84264451d817a18ec2ec869d0d4621b4034826f10d6132653e8084892b242c355863b0bb2175c2648467001a125443887bb0d121a1c3dc851c892b056c24a82c904f6242c35580bd00ea18ec2eb807b0d2a016c3dc86848f77172443087bb0c5a133c3df47bb90e2242c355863b0bb2175c3dd87c30d3a127434247bf90c221c42e4890b0d5623c4476863b0bb2175c5318a610a7e1ee4342849d0d3e19bc3dec4dd098914fe47888ed0c76176434e86a1090a245a264c15b092a0b3c164841504f6242c355807511e223b42ed863b0bb2175c264878d0f121e3c3e187c90f721f1c47f89130d2a21dc276887110c21a74350849d093e12143438651052619bc48280ef10b2133c1fd86eb098a21ec4338a6108b61952077c6330c5a14fc02985470a8623f447c80ef11f5132613d890b0d5602f431d85d90bae1a14344805b099a01ec43b84a9093a128c43888610d3a1a7c35287bb0cde21cc26488690e3213742a58a628c230c4447c44c990c223c447689090e2213142a58a60892b09ec48586ab047e02f400088f10bb618ec2ec85d7099221dc46a889d0c22246448a87b90d120a4c391872b14da1a7c484806b0cc2134c24a44c984f6242c355823f017a176c31d85d90bae0ae415d82930d1228a434387890f72016c48987ed120e132432b863d12120a9c14f86a0899323c431d85d9099210e433288730d451a5605e863b0bb201f4540861d80d61a72308c8d51131160e14986d90dbe0ae411b89068af31c5435044a191f211ee0858a24862b244c481878d0f1e23fc0d2821183a6103c1fd415b9216243c353821109d613bc2bb815b11f213c44818117062a01d418584a108f515de485863b0bae28a41d28686894308f427884ef09c6119c22880510d4e1b6436b87211226241c2bb8915113201a425045779206176c2ec81b903aa0d7c1d1834b066e160a250c00111e218ec2ec879911321a8c44b849488f70c540ad88f90616243c10884f112161a9c03a8911050220f402f43f38db21b5c489814d864a241a02fc91111f2046448588f5000623ac477890301760ee41e883c5079207540e980e901d6053406b808500b604ac04e801700bb017402f8010868323c447686030c221312108c31502b623e4485890f0d4e01d447888ed0c76175c00783f3122220bc39a87330de61bb437b86db1212131411883411206152c2c98a610b7e1724185857304220e9434287b70af209cc0f988c5040d0e9621b88f100b611f21d1c32506a90d0618a815b11f20c2c485890f0d4e294c4898a23122a06e40ad88f9022e02ec00783f3122220bc39986d7120e1cd437688f111da1b6c37b84c50de6242436e8075020613e41a083a3074e0e9425081df08f6069447f44a18bb21a9c31d89110f421a7447c8117122623d400188eb11de078c20780e901d6055406b891909421f443c6878f11fe069401180c507f600441908a34868301d40ad890b121e1a9c5118915001e0fcc488882f0e6a1bcc484810309f2294c48981b911f2045c05d87330dda23c447686db0dee131437c834111fe11ec2168337083d11ee0ea85bf0c061262081c1b911f2045c47e80d3068a00d408180ea868324540dc88f9022e) (ReplayFast.packedGroup 6 0x178e02a823b0af31934482451d817a18ec2ec851c8a1301ec02d868486f7025c384867884b7056c1f2823b0106244413d80bd00ea242c33a80090c7617641bd805b0af2096c239849d074223fc2f18509092a0eec1e2808500d21a9434f89150c3b1ec4155885305751426488827b017a14242c183791225178e48883a107b20c141dc4509922209ec05e863b0bb20eec12783c5122a1424042457992160dec02d815b07ca08ec041891104f602f403a807b05920f1421c83050771114e2298902892b242c31d85d70d121e4c30b44398c76176441e8395073a0e8439f857912290dee0ad83e50476020c488827b017a01d44858675001218ec2ec85d70d0e1a14149868f12260dec24a8439122a0e541dd83c507b22a0434a83ff14ae1a7a21cc91104f602f431d85d908721476540807d00d61a9221cc91104f60b241e284390f4e0eea24ac68f1222244c1bd83e504f612541ec8305076d13260d4811303a5127e41086130c7112561f2823b0526244413d80bd10ea0ae2229c10d036e0752127c293122209ec05e867500120e541dd83d908720ae443c88530f61020e0ad80bd00ea242c31d85d70d5608fc127890301061e6448a81b908a61a1c34282930f1a1e243c787b5070623fc48983e5034a09e40ec82b9081e0fcc1fd4453849e240c0418799122a06e40ad80bd00ea114c16b811b03a9114e485805b01061e6448a815b0d5608fc05e807508a60a4c1ff84c90f6e09e4482874707c9114e485805b049e240c0418799122a06e43d0815b0d5608fc05e80750c76175c3448a290f121ed447f8913034a07640f0842d07ca09e403d84c905560aec20f86f3066e24221f2c5d90bae19244824083849e240c0ad890b0d5608fc05e80750c76175c1f284390d1228a4343878911fe020c48981a503c2046c0e94439817a176c31d85d905260ffc350826f058a1f5415c43ff8e46214415e43e5849e056c48586ab047e02f403a863b0bae0b2404183830d09020e05e863b0bb2016c12d8a810c3a020a1c1c2d712061e343c488ff1226069408d81d284b7016c24e851c849f056c48586ab047e02f447888ed0c7617642eb84390526216434c84cf04b6093c350869d0e4619bc26b82b9098a2a4420a85e10bbe178c332891311f61a14193878f07f5093e21c8699099e1cc442c890b02b60a4c355823f017a176c2ec8799122a093c16282b90f6e0a9415588330e561724484866108a60ffa127c799122a1a6442c890b02b610e414986ab017a01d431d85d70592093c03d805b0d0a1e343c4878f11fe244c0d883e4849f0b3c20a82d70f32245421c8699099e1cc4485815b05261aac05e807511e223b431d85d70b92093c24e849f090a1a143c687890f1e1ed43d988ff12261eec43981b110e20fec5308325098a1b4c483424f8b921e6448a825b08721a6439888591216056c24a86ab00ea18ec2ec869f0706118c12784bc8707056c3cc8915055610e43378723085e10543d08699099e1cc442c890b05261254355807511e223b431d85d70f921c4454884c511fe17842f1891310f60fec1c1824f0d0920fe225865e8f93133c337854d122a242c31d85d712121c6419b84c109b6107c0dc81c311fa13dc53188270f66244c375868508e6129c47f8469036211042fd425b90b2242c0ad8439052608fc05e807500d2096c3cc891505420b14164886f00f9096e42c890b02b610e414986ab047e02f42ed863b0bb21f2416282b904b61f5614f872b10da22543518909113a1ee23e4c06908721a64267873110b2242c0ad82930d5602f403a88f111da176c31d85d7082a0b2434a80850b92215c02d86850f121e3c48983fb064a0c9c194890711f61b4c22085df0caa1314231848509791f1647c8a610bbe045c47d875f818203a21ffc293017a23c4476863b0bb20b1415c82ab05421b4442e869f14c21214262432f8ebe0cbc48343e5922602f447a800311d623bc3db841505920ffc03d807d07ce0f9402b805900c2019454c47b7847e02f42ed863b0bb20b1415c82a505560a8439589090cc21a8422487c8849f133c14986ab0d02016c12785bf0b920e92127c8310a9608fc05e85db0c7617643e887cb0e961d1c3a4890511f21edc264807b041e0b2410382c50572093c15287c90e56210c34f47b7899e02f4391866f05720b5c164807b0a9a18bc42a81b9022e077a2a6c8f111da15343de46998e622164485815b0872125403a86990d021edc48586ab0f3220743e887c50fa91ede266805b0d020a4c355823f017a245441f87230cde0aac44b82b912260b24167882700f6172423987d111fe1e843db888f0c7120fe11f80bd0bb61764264807b05920b1415c883f054a1cac484889d88921982264c63b0bb21274264869e912f2454266805b05261aac11f80bd0e4619bc15582b905ae0b24167807b0b9211cc24e88ff0a3a21cc3d087b70c6e223e43888608f6f24540e28341141e0ce447e46998e622164485815b08720a4c24a86ab00ea18ec2eb86850f6e20c434c487b8bb6175c19283270652241c47d863d0d9521ce0dc81a5153d21c62a3854311f223ec0608a8490d70f841f2885b8486091c00847b7847e02f42ed863b0bb216b42e487b70d2a0b2416282b9107e1c8c39589190d460a7c421c4d30dc3198448446998f12244c3c688ff0526))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1ac04f84d100fa0784079820f05920d6c1e2820705721cfc1db82250526093c34183a501be23f43b2880d021320543be8785010e244a06fc2b9021e114c1aa882101be0fdc48940e785da0ba206fc54b11e223b452685e90b7618c447c810d060e2892032c90b00b600044c98905122219cc31d85d7076e081412782f500321a0c4fb808d00c9033e31d85d90d36203404fc4d510cd026e48388f5000623ac477821b043a00640f582130e89022e00c805c810f176c2eb82b90fda0a4c32c8906806705440ad890b04661aa4482823b0d4e020c488827b017a01d4019871505760f6418283b880cb00044c989b1132e267421b898f00ba2644045899513de26644f9899b13d6267c4f389a113c626944ef89ad13b626cc4eb89b713a626ec4e689bf006b271c4e1400b8cee002450186c91412280400582e71419004e04d801300b900ce0a8815b121608cc354890504761ab43538083122209ec05e807511ea000c00088eb11de176c31d85d90bae033c170876f0eca29fc47e8033010e01ec03e805b00d6018434d8805006a0044032809903e20c0c1dc841907960f4c1ec820505721cfc0f58293013e0a74483868300ba023c33481970eae196201ac90b00b600d4488827b017a016400988ff01be0a4c15c82d7058e114c513804f0a9623e4084810d0b7623ec2f2863481bf244448585db0c76175c341824f0f220eec48983c307b21fb40278907021219a447d84410cad021e48883c5060a0ee2032c0831222242c11986a9120a0c14073403380ca07dc06f807d010e00ca07dc51709f623ea073c15100ea056c041890b04661a9c35486ad019e0b843b288fd006a02f4488827b14fe1dbc482823b11ea000c47588ef11e223b42ed863b0bb2175c1dc83d108320f141e183cb07a60f64229807b00fa081401082b90e7e152c02d806b00c200441498283013e1a6c04c81f10d06017440287fb011e07bc0838095032e085c07d8a87009e23ec08685ed0c61033e172815102b6242c11986a9120a08ec35686a70106244413d80bd00ea23d400188eb11de18ec2eb8229121229fc24e83b9078a0f4c1ec807b00fa081c102802105721cfc02d8061044e00641498283013e088c11280110d06017404c8247011e091408e890b1222093c47a88ef000623ac482823b07720f4c01082050032004414d81f101a20bac1ec82b9013e0a4c10381f507be0f6c1e683cb078610642ed819706f61e440ce80cf05ee07ac09e819f0531033e47a8677000600242eb81ef042a085c02780e7019e04f40c8819306da0c7417440e7823223e2067c8f501ce032c067419d92161e4440a8095000623c447685d7033a04f406480c103de23e451580fb0a92044c47e89030c262a1c40787e70c61065e4858911049e006433980030012176c2eb89130f2e1fb40cf8135120e07bc33482f10cb210043ae819701ee23ea24ec90b0466020c48886a9060a2412212c531089a14da1fac911121618ec2eb81e107a201ec1f4c3bb06ff016c12786828453241448885db0bb20be4182823b04f60ee41e983d9040e08a439f42e582a2056c48582330d52241411d86ad0d4e020c488827b017a01d42ed863b0bb20b9439d83b9078a0f6403e873f00d61c54152869b1212201c17cc66308aa196a172c90b04661aa44828083060a2442170c5db0bb2242438782e085c72424170c7630c82198a0a8c15b121608cc35489050d5a1a9c041891104f601d448a839502a20c141dc425b8bb617644848641107d017647a800311d623bc02e408d9362265c4ce84370012015c02c837906e6263c4898a0d13221b9436a800b132a268c50489991406266c4ff899f13f226844fa89a713e226ac4f689b313d226dc4f289bb13c226fc4ee89c313b2271c4ea89cd13a2273c4e989c913ae27144ed89c113be26f44f189b913ce26d44f589af13e626a44f784c1011a272a127c79506fe23fa0a8c911122a0e54482823b04f602f433a80090c76176421983c507a60f64540807b00fa0ae439f806b00c20194149809f05060a94155869b0f62054418280011326245448289b1132e267447a86770ce6000c21b88eb11de00242ed863b0bb2081c1028019131e00444c880990402265404781ff13320b8417182e505f2266c4fb8a01141a10944cf800b07d226845048107134a28144f789fd13f227d44f989eb13ce278c4ef89db13ae274c4e689c7138626fc4dd89b7136626ac4d689a7135211b44d1423382b6020c488827b017a01d4485863b0bae096c34a8233122a0e541dc83c507b21274343872b0526093c1fa82ab0e460afa127c24f047610e421e8904893b244448a839504f602f433a80090c76176402d808500f601a403584a70d3a1a7c21c861c8467020c12d869502b6244413d807512161c44395849d05920f1411983b8893b02f428e849d094e128c25486648e57242c31d85d70d0a1e5433c4711810624440ad825b0d2a09ec05e8075121618ec2ec85d7076e0f141ec851d047e1c44352849d0d0e0a4c43a82b88e23056c041891104f602f403a890b0c76175c034886d0d3302142f1c2b900b60a4c34344398bb2175c2f142338c7617641ce83a108721a84119870f12111a5618489108cf323fc488890b0ce6002431d85d70d0e1a14347837f0f2d199631d85d90d4a12f4034805b0109) (ReplayFast.packedGroup 6 0xdc1e28305077103be1d28678819b1cac1bc84fc816b152448788f111da02d201bc91100be0c1401b40b5920620d43ec85c514c21ef4317407980a213bc03e403780be242c48786d7120e08d43458021121a24441ce817104e6027c1dc83c907a602d4102820703f60334277809f0042243402f8273122205c4485890f0db2244c1ce83b907a61b5c48382350d1602d410283c9040e07ec0f980cd1212106436d86d10dba00dc03480ef087604142a480bb010a016c33c872b0b8229c403c80fa820b243c47888ed1206151c41a87d90b8a298408240ef9212243c48883b907921b6c368868b01de04d6481890f11e223b42a588350fb2033c082c6fd098903be47c890912220ee41e4811701d6034c47e80e18ed2096a067c8f90b2615ca05ac0370042243402f8273121e17642eb866b0ca210fc21e80e111f100ee05d8902806f244402f831302e200844868273121e027c034890b0bb61764007803711f21d3401d86b50d1602d4028845108b21c9403e8729041e041205ac90b121e00ec34586b5006e23e42a4874d1222017c1898021121a0e740b88273013e01a431d85d7019e0ee41e283d300fa01fc02680bb016a016c102820712061a0c00c81fb106a16ec02e85670c59033e485890f00761a2c35a803711f215243a6800f1222017c1898021121a0e740b88273013e01a447a800311d623bc31d88ff01de20a439b813508660f141e783d307ae033c03e807f009a02ec02c8207120607ec0f985a90022242412386ef0dfa1bec37f8065122a095431881c502b2047c1218287084504d613983b9122103be47f8911121619cc004863b0bae244c1dc8379078a1e5c03f805b0d0500ee01b88f90a921d34488805f06260084486839d02e209cc487809f00d2242c08486dd0db21b5c36886db120e0ee411a8419078a0f241e98205040e07ec0f98909019a13bc09a80ef0cf212a401d40ef91f210ec2778021121a01a448584730b821cac07784bc826b2424487800f0bb6176439a877305f103be48988f90a92000447886fd0922162c2c885cf0a8229c447d40cd922205c4010890d00be09cc487809f00d2242c31d85d700fa01fc00c8051017602d402d890300ba1a1433c88350abe03340774109921e242c31d85d7026a185a01bc021121a24441ce817100be243c04f8069121618ec2eb803712261b64084813594a61a1c51484c709de0e92084c90f12161b644888313121a09cc33986750c8a1ad43aa85130a92033c1dc4105846a081c0f986e081a31bec48440cf921e20a40078273078a0f4c03e8051009a02ec39b82071206173c3a784dd03e601943778908806f244402f8313004224341ce817104e6243c04f8069121619cc33a80090c76175c1dc83c507a600dc3aa85130a92145403c807d00fe014402680bb016a016c1028207120600640fd883500ba18b41bc80cd0d161a0c2b387ef0f2d0336485863b0bae1a142b3867880f31524488817100020084486839d00be09cc1dc83d307920f14487800f013e01a448588f10bb6176435a84ef108a211c30b86d70da21b6c4838235040e07cc484803b097a124426984d70cc100ee48784ef0d6a05c402d8473010a23fc05d803b120500de488817100be0c4c010890d073a09cc1dc890f12161ac4323874d01c200dc4328616806f243c010890d00be09cc48586b101c213bc1e483c5122205c404f80690da21b6c01b805b08e612a404288ff0176240c2a5803b906a1f6406780ee806f243c48586db0da20084486805f04e61ac4070891102e219e401b80530216044408b88fd11f6240c2f288350b7a0d0431a403780be2134487890b0db61b4436b84ef07920f140078021121a09cc04f806901d603a406980d711fa13e401b80850176240c41a85bd068218ba01bc841086e241c11a83d3078609cc47a800311d623bc47680790026005c027801100ba00e401d80d1011211a401b844703e6212410581eb019903861e483c5122205c404f8021121a01a4485807d00fe012c05a805b01d603a433c80d7002e04d402e405f920a243c48586b107ca017c3a3891081bf18b4067c54d0c5d017e487890b120a1ac41f285d70bb219ac326845f00be1dfc399405f9216243c48286b107ca1d1c487890b0db61b44010890d04ea0e7448286b107ca175c2ec866b0c9a10fc47c830f023205b421e844f08be218404f88f111da1cec02f83b901761f6441a8775079215cc07584c501a6036c26e8248813f00ac013802511f2020e48285d90bae1d34336864a80eb24143a8806b8d720f92010c90b0bb2175c0108027004a241447c86a90e9a1922032c8f111da29ea030c90311e223b431a862d09d21812019c8fd000219d447b80e10a190086041891100660e841ce839502a2242c11986ad02b609ec05e80750c761764170809f00421a6c03587b9019e01f40a981550eca041447e810f1489008604f890b04661aa4482808312220c140a882e1001619d4019839b13f627fc0ad823b0d5a1a9c13d80bd00ea19cc384871505760b241ec82d900f601f41db8021040a018417a89a913ee01944fc89f4819f1aa4482823b0d5a1a9c05e806b0d2201f406782c90211027e48582330d5224140418911060a0544170803307420e741ca815b04761ab4353827b017a01d431d85d90bae11b426187130d36))) ((.seq (ReplayFast.packedGroup 6 0x1fe02d84730101017e488890b0f1a240c4868675001223c4476863b0bae1acc2788833145218bc03f87d0806f0084486890b0cea002447888ed0c76175c48780370d66017c0b8816902e605b40b2890311f223fc278883314ca151c514862f00ff0eac36886db0b1a18143d6405f80fe240c08d805e80f306e40db89150eca23f202fc021121a01a404f805f04e6243c48580370d66054c36886db0db2244c0aa807f012a20bc03c80ed120602ec36e88f111da18ec2eb83f3062a1a1402d808503c207540e984c908a606e40dd81a5035a23ec47e891511fe13ec3b28701084a148c26240ed80fe240c47c8117012a02ec0aa805f1216243c0a986d7120e08d436c86db0da21b7401b86b300422434139809f00d218ec2eb882f00f20fcc18583150d0a016c04281e101e609741ad81d508a603ac1aa81b911fa053c3b6891504b61c0c057c1f304a501e648180bb121e23c4476873508a2138c03c84c503c207540dc81bb036e245447e8765013314dc2ea880e812b017c2a488f9061601fc481805f121e054c01b8021121a09cc04f8069012a06dc27c88fc812b014c48180bb12161acc31d85d7012a23fc3c6868500b602140f081d4812b23e402989030176242c36c8913034a07740f180e90182151447d407f8a9601fc04a88f9022e02ec48784f1121600dc359815510661cd40a986d912260084486805f04e6027c03488f5000623ac477863b013203b448486fb0dfe24541d380af11fe06940ef81e104ca10b4042825304aa108c02c81fb10d502be010890d121e13c448580370d660554419873501da242437d8915074e054c36888f111da1b6c37e84c500d2027c02f807f012a23e408b8099015e02ec139863b0bae1e3454886850c72016c3008341010a23f40ae80d302ad03b6010890d00d2027c487805f006e054c0aa84f112161acc419873500fe025447c8117013202bc05d86db0da21b5c36c82730c76175c0f982af01da23fc3c6868500b6021412e8253073a0eac53240ed921a0abc0f988f9022e02ec489827300d206940768915074e094c13281de81db244c0d288f9022e13c448388f111da1c0430284c50c72177c47d802f065a030407a80fd150902be05d890b0db2244c13985bf0b9223fc03e81a503c2077a04cc07f012a23e408b80bb121e13c448580370d660554419873502a61b5c48386d912261b6c3688021121a017c139809f00d223c4476863b0bae06e40dd81cd122a1c0c37d8701121213140f980990c7216fc2e488ff00fa0e9420282970d09026647c890d0bba177c47f88fb005e0cb406080f501fa0984076814f04a5025648784f100fe02ec494890b006e1acc0aa88330e6a017c21b81530dae241c11a894d0db2244c36d86d10dba0084486827312b6027c03486770ce6000c47788f111da176c31d85d90a8e171c49c815b098a026404a86390bba177c2e888ff11f6044c017832d015e24cc2238761122a24744b886fb123e242449081f31246250c4928927125624b44978931126a24dc49d893d127e25044a28949129e25544ae896112ca25a44b6897312ee25ec4bf8989131626144c38981130625f44bc897512de25ac4b3896312be255c4ac895112a6252c14383690486251c1f7821307d5056e2e38547106613c4486870509ba1bf43808639121224540d983a703722aba057c32d005e044c05d81b9093207840f2840f010a29a4538409991e223b426285c7017613c43598001121a01a40e486010c0a0d04248891511fa0e9c1588339083e10a403e80850876016c25e407f921e13c448580370d660554419873502a61b6c368805f013e00840c8807f0a8e171c06f407f906613c436b8907046a1b6448986db0da21b74486827300d223c447688f900fe152c06f85bf0b5a172447f815b0c620264262870109b6245437e890d074e23e40348909055e094c12e826904be01f401e804b045603ac1a28347078d02660d888f9019e164c2ef80fd11f600bc1968a2e80ff20cc278890d11e223b40fd81f903e6242437d86ff0dfa245426283a70a9602544838235121a09cc03488f5000623ac47780df019e16fc2e480f30442097c47f807f00fa095402c8057008602bc00882eb0132023c1428241043e08740f5832105d106462a5890f09e2242c01b86b302aa20cc39a805f02a61b6c36880df0b8e0c2c47c415b921a23c447684dd0c0a0d04262891511fa181c1d382b101a6094c131815682ab003c4874153921e242c01b86b30c76175c3438a2900b61abc417800f0e65054631f88230df61cda07dc3b907ba0d5201bc90f121600dc08486b1001e00844868911073a017c139809f00d203ec48184f1106a1cdc0a888fd02a61bfc3b4825b060a08f40f9820704ce094a0a9c90d04e6242411881f3055e094c1338305040d0546487800f01f6240c41a803709e21cdc48581090d6200844868911073a017c139809f00d2054411881f3055e094c1338305040d0546487800f01f6240c41a803709e21cdc48581090d6a00844868911073a05c402f8273013e01a448486ff0df624540e18339122a2444485863b0bae107c214843307d201fa09ec6fb122904162ed85d90dc103ee487890b006e042435a809f00422434034805f04e624440b880bb00fa0f141ce8305077100de010890d12220e740b8805f04e6) ((.seq (ReplayFast.packedGroup 6 0x8fc02f8021121a09bc05e809f00d203b435986bd0d9e067a076c155121600dc11f805f0042243413780bd013e01a4076807d0592065c0cf41c38a9613e422988fc833b243448a83a7054202bc48480e10ed6070c47e419783c2065c0ce40ed82aa242c01b823f00be0084486826f017a18ec2eb85c909521a14343829307060b1415080ed1229065e2e385c31206065c47f419391e223b436a86e50c0905c6481890b0c76175c317863509d213841d280650daa1a0a0b2c90b0c76175c34287c10d11055601b80bd013e0084486806904de017c0c9807d05920554485823f0bb618ec2ec85d702e215240f289130f1220942c186890d061acc1d28a7f0576059427485f112120a8415186390fee245440182f883cb05c43a48549006e02f404f8021121a01a4137805f032601f416481e1121608fc0cf86b303ca038447e81f508a5070e0e1841e83eb13c4417890d0cea002444d88e1116e1f342e783ab0f5a20240a341e592161acc0b8874900ea00dc05e809f00422434034826f00be064c03e825d015e0e74485817100ea00dc05e809f00422434034826f00be064c03e825d015e0eac41787cc82e300dc05e809f00422434034826f00be064c03e82c9121608fc2ed85d903ca1acc0b841e5832600dc05e809f00422434034826f00be01f4164890b0c76175c0f289130f12160c34441e5859208fc486819f033b003c47c820f01e617642eb81cd08f623f407081b7118e1d1c32740ed853e03b20c9c90b0d7a00dc11f805f00020084486826f017a027c0348675001223c40c9819d00ea10ec0f281910f12244c0cf82c905be021402d838309da12f43a488310f9a0eac2ca87ad015e124426b814683cb21d401b41dd921618ec2eb87890db21a220cec90b0d7a00dc11f805f0042243413780bd013e01a447c819d03221e24489819f039a0722057c29f015d0736185830f07c9072616c82cf11f217642eb847b11fa03840db866d087a1d1c32841b794de24120cfc5db0bb2175c15c82bb0fda0a4c14f82a3120e242431e8657089a19820cec875006d064e48586bd006e08fc02f8021121a09bc04f8069073a21dc0c988f900ea06443c7819d060a0f020cec0bd121618ec2eb83c507b21a620cbc11b034a074a0c8c0bd121618ec2eb86850d12016c14981910109064e010890d073a242c01b823f00be09bc05e863b0bae064c3c787c707ca0c441e083c507b2178c53b41938042243401b826f017a242c31d85d70d0a1a2402d829314ee064616482b882ab055401b80bd013e0084486806904de017c0ad807d05920784485823f0c76175c0c88a290526114c16288fd053e03820c8c155006e027c010890d00be056c48586b302cb02f4034826f00fa07842298a7f02bb038447e4155806e02f404f8021121a01a4137805f02b601f4164890b047e176c2ec815d0a8e05543a488310322242c3c6823f0c76175c51487cb052622e415c406b86160c3c035890482bb23e40b2815d006e02f404f8021121a01a4137805f02b601f4164890b0f1a08fc2ed85d910621d2c0b481918d6605c615d8a7f054205c20b9ca87149905c6151816d85c624520b4c3e506221f2a0b2c053022e05520aec8f9006e02f404f8021121a01a4137805f02b601f4079890b047e18ec2eb80eb01a623f427b815502ba28a414980bd00fa0b2445b82b882bb083c485823f0d72241410381f301c30384484415b92161e3431d85d70d7a11cc342415592161e3401b823f00be0084486826f017a027c034863b0bae0554341868505261acc35e807d05920ae20aac90b0f1a00dc11f8021121a09bc05e809f00d218ec2eb847700fe0b240ad891502aa0a4c34486b30add056e11f881d02a6056c485863b0bae1acc3688a2882b70b2415d829f0546051a0aac021121a00dc13780bd05420b12076c2a3028d017e010890d006e09bc05e809f00d2242c31d85d702e205a40b9816d02ca244448188f911fe01d42a3878d0476017c076868300fe0b240aa856f1229055648188f90a8e20740aa862f0c6a117c2b087490a2d0556481881d11f2151c306861300660554316845f1479055647c85470ac21d2428f4153920623c44768605012903b60b4890302da23e42a3816511fe05c4488817311e223b4076881d02a6018404a85e70c09054e0768037004224343378153053e051a0a9c90b0cde05c44888169120603b440e8037052600840b9816511fe05b447c854700be01d411d878d121a09bc05e809f00d218ec2eb82c105920b6416f807f0d0a1ae40a381f304a6081c1d587530fa5051e2ed85d912121d8c17c40ed921600dc149802102e205a40b9816511fe240c0b688f90a8e017c488807504761e34486826f017a01a433a80090bb6176448a83a705420b0416f825303e62424076866f05f21d24418876b0fa6283c0a387ac81db05944858021121a01a401b80bd04de23fc0b8816902e6240c0b688f90a8e017c149891100ea08ec48a82a105820e9c16f825303e603b40a984cf106218b20a9c02102d2240c0b8817302ca23fc0b688f90a8e017c4868037122a0a84485891100ea01a413783a7052602f411d82c105be094c0f980ed1062242448188f111da0254530862d01be13142f484d90dd618f408240ed88a2119c270871b0209025648188f111da18bc31a85dd150d) (ReplayFast.packedGroup 6 0xaa63c7882f001e23cc35e84ef0e7a0acc47f8913120606940b080bf047e19cc21b81d3062a079c16b82b5051e04dc3e1890708ae110425988fb09e6030410f82338e9223e2115c8f908761d2425882030a2e11d406581fc843b244c05f81610372077c0f1840f07f60ff41ba838104060f8c011421b804223cc48586bd03ba244c115882f09de003c00f823f02b623fc31d85d70462087448180bf02c2069408d81d303ce0b5c1af835504361cf4344868705661e3c18a8475026e0ad4147887f0f86241c122845708b611043bd88fb018223e42e58516843708fc391821b122a079413581f484630fcc118421d804223cc277815b11fe242c35e81dd122620bc2e481af0a96007c45b8a610b9e08ac007823f11e223b431d85d7043a1cf434384dd08e2089c26284b30de21bb437784570876245448689090e5223e4135833711a60a3c08c823306a9087647984ef0a96172445b85cf114e20bc53088e1001e08fc35e88f111da1b6c39186d1098a221c1a084d509b2245447e84b7020a086c152810f0d020d543e8843111be107a00fc02111e6056c48586bd121e003c27781dd105e1ccc0da801e84071e3c1bc87ca836b23cc35e8247039a172c47c401f803e23fa07ec8f111da1c043028043898a177c31c402391ea000c47588ef0e9223e40148a0b0046035c06c8744803f23cc00f86bd121e08ac277882f001e2a4c48382350e661b6c39a866f122608840218903023605840d28355036a0d2c487882f11e613bc00787330e6a19bc11580010cea23c447688f714461bec3808909098a0cf447e84f90c4203f429d82030b6a172c12d88f881fb13e448386770ce6148c29288fb0ec200bc3c380f90e9203f447c80290ebd080e47e88f3000223c429b853b089e12cc03885910921010e41784ef0a96172406f820311220d5402181b5922a01be19b833902b9010e417854b01be22ec00786770ce6000433a88f111da23dc37d87010c0a24242628639067a177c2a888fd0ec214ec3c388810e92143a01eca970841007e1ab8363082e0d7c35e890f04560004277882f001e2a4c48382350e661b6c36e89130e6a23d400188eb11de08841548903023605840d281d303b20fec1fe8043008e00f405880b7037206d41ba8381043a245454d828906360794037801f15290aa61ae84170cde23c4476854b0b92037c10188bf052e05843e587490eea23e4014847b01d623f444083410a7614d431c8551088a1312151c5ed11f5098e2ed85d704c50a862768471122223c447685db0c76176413683b7077a243413b83950742218448a869d102e09741bd849b053f019452541938326205c31c429d902e292214dc911004223cc48580cd02220eda056c3fb081604e201fc03f00960aa405682cd057907f60fe83fa8533244c47a800311d623bc1fd83fd07022a5a142c0f511f507f6205813681c723d400188ef0c76094c12a81f914aa090a00fc1fd01c6007a134c26b05420b0a133c5db0bae0c94194826384c6241a132c8f111da18ec2ec890d04ba1e6426287090d41098e329845d0cb1085e479825d04c220343cc821684c323cc12e871709ae242425981f304bf00ac21e8206842f176c2ec879d0ffa139403880af042d097631d85d9121a1214352425b81b6143a12cc2930c7617642c182bd04b224343cc824987fe1a82123c8f30d7a07340aa88f908761d4c25886810f9509162ed85d7120e199c32c424191f210ec06585168437176c2ec821a84670a840008907122623d400188eb11de105c1b1836506ae0fec1fe82c507020f9c01e80b301722a6c54b806f01c62a72118c327064a23ec48384410e5108ae482866b00d108a647c87cb08761a0425840698bb2175c0344111822223ca113c4d700e2172441984ef000223c406f8a630dda162c2484223882e0fea0d7c1a5036206bc316854311f5033648880cd1215088648783f3064a1ccc22e8728843f23e428d85170b2213d4019421b866e0cec10bc2f91211080e029811b01bd07de335863f0109079644c890c82ab0c240aa411182ce05ac0b788ff120623e421d8a3681db20f41ce890c813f1c042624085836e242202ac5d90bae015411e80698d9a241202fc6e9120500de08880e88043242c010809f006e017c0768911010a0794486816d073a09bc05e80690bb6175c0fb807d0d8e1cec12e82c90cda1a5412982bf0576080c149823715121efa0fbc90b0042027c01b805f01da244404281e5121a05b41ce826f017a01a42ed863b0bb2175c35d847f095e12ac256890504760aec16b842f07b20b7c13683bb015e0c44127890901c223e4341864111fa122c2298033109e161c53a819d05f2197c33784490e350796486839d04de02f403485db0bb21ac435a8727120a01f4214825d015e242417c876303390216010890d006e05b40768911073a017c137809f00d202f448581e5010a0a4c16282bf046e1b5c483416d854605b2042c911121618ec2eb84950d0e0eec02d83c5010907d6149872302da0b120f2c91112160b241ec80850776065e02d872a82db176c2ec82a1053e05b20c8c9110d2a055618283e481db242c01b823f00be0084486826f017a027c03485db0bb203b448981550d661af453f807d12120b2415d82a1054624543b182f882ab242c3c4823f03ba0642076c90b006e))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x1a4082834503761b8c486403f8a9620c401088f30b9213b4081862d099e2984531821b003e056c47f890b0d7a05a40ac890b004223cc0ad801f043620c42a5810314c617242768a610c5a133c0b4810d0096011447f8913035e0a4c11f86bd11ea000c47588ef11e223b431d85d90bae1d2408988f9121a09940b1810b0a7e1e843cf86e3122a23f43da84c5038a0384342866f054a11d434f82bd00e210bc16a82cb05a6055c01f84230146039406c8a97070204da0b4c8f309da20c40da415f8a6600ca086c54b1062008447985c909da040c31684cf14c2298c10d801f02b623fc48586bd021a05660ac816702c608a20acc8f30d7a23fc41889130b92080c1f282930a9608fc47888ed02b205340af8915038a05a40dd890d0dc613143698325120d06ee48a816d04d20e9c50341698eda0d2447e415f87ca0994402826b028a1f341ec839d0781056647986bd11fe20c448985c904060f9427681af052608fc47a800311d623bc47888ed0c76176411583fb081a104c20a8435028a2434132853f0f421e7c3718915098a0714369866f0c4e241c34f80e100e20a940ab8159057a108c06b811d016602e454d414584d605b4161410d804223cc0ad88310b9213b42a5810314c218b426788ff122606bc485801f0526298c10d823f0d7a23c44768113121a1b8c26286d3120e0c94489811304ca245448686e30a7e1e7c0e2862701c20a942ec863b11e223b4262866f0d3e01c43d08747120a1d2447c802902c623d400188eb11de043405980b9028a282c07480d9018a0a6454b84350845051648a84070856057c14c841f05f6055a089c747120a1d2447c802902c609ac0b681c9058504363a389050e9223e40148163122623c4476863b0bb2043448682650a7e1e843cf86e3122a13140e2866f0c4e1a7c0708071054a0af420a82d5059e0fec0ac812901d1043647c802902c60ad2081c02111e6172427688310436007c0ad88ff12161af433984370bb618ec2eb816102061a2434387890f1e11d42388913035e04340b4874b0289043647984ed11fe17244188913035e02fc2a5810d0226045c47e88fb11f210ec3a48517019604dc16981bb043f0a3c10ec9070eba098a0ddc8f90e92038448988310a9608fc11582bd029a0a943b2891482d323cc27688ff0b9220c43c48913035e1e3c0818161047e1af433984370bb6175c0b4814583760a3c48382630cd20cbc3ae865711f613cc01884570966051410f41bb91e613b447f85c91062244c0d781030376103c13383fa837723cc35e83e509da23fc2e48831122606bc0b080bf0a9608fc0ef82b3037206ec0a689150c7208ac0fe81db018209ac47d85df04c905a627688ff0b9220c40d781610bb6175c3a387490f6a241447c8169051e241c1318669065e1d7432b88fb0062051606080f5028a04da0b4c8f9005213b42e48831035e058405f863b0bb20b0448686a102d2078c16b84a1057a23f415380e082d3058405f85c909da20c42a581df056606e40dd8915059a18e2081c8f30b9213b4418854b11fe1af43398437043a1e2436a86e505ee040c3a581690f9623e4449843b0916145c171c03305c613ca17bc10d022623f447d82e386822a3a081c78911e6172441886bd020622fc3e541038dca1b543c4829302c202fc47985c909da20c42a5823f0d7a23c447687470e920bdc48288f900520c0c17185f30342064c31c88fb122a0d043ac81030ff224242e98a470c82131426c810486071d1c482874911f200a4149823f03c60b5c2508259057a23f448a82a501c10b8e36a8161017e23cc2e484ed1062152c11f86bd0566077c17181b9037609ac48a86390b061fa403282d904c2203a10ec8ff02c223cc27688311226087418481b506050c2647984ed11fe172441881af052602fc2a5823f0d7a043408b88fd11f2038403a843b0e92145c2588203029a032c23a86810eca04dc3e5891505a609dc536430391e613b42e48831035e0a4c05f854b047e1af417b83e5029a0acc16b82bd057205b413b890d0f961f341ff86810f3212c448a8463089e0a94082414d865e1e1c334814c85ef13b42e48831035e058405f863b0bb21d1c3a4890511f20b04014890d05c6078c16b84a105cf0af41ff88fd0d4203843cc82a512290b8e0b080bf03be06e417142e5865e176c2eb8327064a1e0447d86cb120d087647984ed11fe20c414981610456045c0da821c845723cc27688ff0b9220c448981af0a961af4115421d89da17244188913035e0a4c11f86bd05ca0f94101821d03b60fec135840f05c50b9627685c91062244c0d78293017e08fc35e863b0bb21d1c3a48905043a2454160890d0f321a8417182d707fd0b8e48a890d0f32058405f85c909da20c42a582b303be06ec31c84cf059b09942e88812858323e40148161017e0ad613581c905710aa633b80090ba2089e33888c10fc9086e10d834f04360084479890b0d7a077400f815b0c76175c11382b50d121a1c23a83530f1e23fc4898903034a058405f88f305520c540e985cb051e079c47c8907048a04dc3ae80c111f50ad601088f31216086c41784ef0369089e10d802111e6242c35e882f09de003c00f863b0bae0ad439e868708e222dc47985c90a9613bc11384b30876073447c42b591e620bc27781b48567058405f807903bd) (ReplayFast.packedGroup 6 0xef41e48419106a1f642a588f111da008c47f8a71146e11cc2de88fb087612dc2f284a109ae18e447e86030989010e47984ed0ce610dc47888ed11f210ec2e28a1d10d2145c2598591006613cc26b8341008501e601088f3015a244c00f80cd121613b448881110a9618ec2ec8695007e28dc47f867908ea01e4149843904ee0a6c1e483cd079e0f6408680a30586051402380bf121a28cc08988210e2a1a94350807109360e8453a81af0c26186c09b88fd0066055c25080d301961482089c90d122219d4004863b0bb2245415583950f621a82086c8f308e211d4276803f146e1a5405689110222152c47888ed0e5e1c8c36888b701ca23e4014847b0217033c47e84c50682024c22285cf09361392072c8f309da152c21b88f111da171423585cf14c21354262407992160084479801f09da00fc51b867908e21a540568913019a2444088854b000210dc33a88f111da23dc48787d900f2003c07686d70da220d405a83bd01be23e41e485ab005211ec06788fd098a0d042228aa50c6200c4223852904b614f2056c9050cda01a2051c01f14860a6a03cc90b004223cc00f84ed007e28dc47f8695121e1b74011403f8d2a19cc33a843d08761d52011c913004223cc00f80cd121613b44888111121e03b41de8419106a069411083fa803f0084479890b0c76175c35e815b11fe007c10d803f120602fc0b080230f122094344868501460f9407282d7059e0b6416f81c3015a042c0d081a711f61d643fc810d0b9623e408b802903aa01e43c3845d150a031c295410d920602fc22988fd0386043402f8914821b23cc35e83e50f1220943e582770fae1b9436a823f11e223b43b287db10021ffc3c384c508ce11541238093042d042e481811b03a502b6485802111e6007c10d803f120602fc011863b0bae1af43c486890d0a056c47f80a301ca0b5c0b081a514d602b2072c6bd07ca0a4c4128789047e18ec2ec82590b06051415e891504ee243415587cb018b126c34f40ad804223cc0ad88ff007e240c0d2890b003e086c011863b0bae1af43c486890146209447c85490b96080c07240a38dca0a4c41287891206058405f823f0d7a1d1c3a4874b0606028c48288f908a6045c01488fd03a6075407081a1034e06e447d89150eb209643fc82d90fb6099413581b680470084479815b11fe00fc4818161003e02fc48586bd0c76175c48981a5015a1a24343878f08ea008c062811703a6079c2078137018223ec10e828f04ce0fea081c52b0a5e17fa062c8ff1206244c0d281610ce610dc47c843b0a92172c28b84f30196087409b828f03ce102c1fd81d9037201e448a88190299008e3c788ff1206244c0d28161017e1d1c3a4874b120a23e408b802903a6050c0f181e7018a030409d88fb023e0874011828f06420c52056c02111e6056c47f803f1206244c0d28161003e02fc10d890b047e1af431d85d90526028c1f280ad11f2045c0e981e905ae051415e890d07fe1a8434f879f0f421e6403889150372040a056c02111e6242c35e815b11fe007c11f821b007e244c14980a307ca240c0d28161017e18ec2ec843b0a92172c0568819122a06e40ec81e905ae051415e890d054a0aac07086a10d3e23f43cf87a100e200cc0ab80d310d102b601088f312161af40ad88ff003e08fc10d803f12260a4c05183e5120606940b080bf0406042c23284610a92151425888f911f60304056410b9216008447986bd02b623fc00f823f043600fc48982930146080c1f28903034a058405f863b0bb2039408b81d303d20b5c2078145057a0ae41fd890d04ee05341ff87cd00f21a7c3cf87a10f3201c448a810382ae0a94069815c81cb0084479890b0d7a0f9400f829302b623fc01f890302c202fc10d823f000223c431d85d711f210ec28b8a3d019602b434284b1096a0e0c26f80710b220af415c8491006609dc07082a5052a1f32056c2930d7a11d434081370f960b4c13b82b88147240c0d28161017e18ec2ec87470e921d2c089890511f2243408b802903a6078c16b847b05cd00fe10d801f004223cc0ad88ff12161af431d85d70a9620c427685c90206298c3168a61007e1a2434387890f1e11d42388913035e17ec10e828f01461d2c05683fb01ca102c0b18123048204e2056c2671225028e485863b0bae008447986bd007e1a243c48913003e056c41885c909da152c0818a610c5a1a1c23888ff035e17ec10e828f08ea1e3c531821b047e028c085816702c6048c3e688f90b1a10ec28b80cb147a02b401985330299042e489821d051e099c072c8f30d7a0f9427688ff0b9220c448981af047e18ec2ec83fb03fa08ac20a8435018a051448682650dc6245405c87cd0d4209dc15582c2817324540e288f5000623ac477858d0752189c07082a5057a107c21180b301721412051c91310621724276854b14c218b447f81af0bf6087414787b511fe1d2447c88310b9213b42a58a61122606bc531863b0bb2044c48682650d4224541558119122a07144898267122a1d1c482874911f200a447f8163122623d400188eb11de0fec0fe84070816105421a80c5141604ec15e80d9029602cc05c8a97084500fe2a58831004223cc2e484ed020618b4531821b1216007c11f86bd11e223b414984cf007e1b5414e806501be0d0448a84d509b2186447e84b308c6))) ((.seq (ReplayFast.packedGroup 6 0x24c05f823b04ee22dc02183c907b20aec0b680db01ae184406c40db921a18ec2ec85ab09361a9408940d991e613b4049816d105602b42a5891102d6035c47c8117005203a425080c111fa23ec07085ed054a127c48a40d7921a23cc27688f111da176c21d8a1f0966044c242837b053d010e488827711e611c41dd82a1073a0e541d086950622243448a810d0e12010a061c00111e201c4061409394a6243a011c01f12220084479890b0046240c04986c10d5a1aec35a890d120a243c0b6829304760b0c1ec830514b5024e00f89110046240c0b5802111e6242c05680930db21b9448780bf04ee160c16b83d901ae205402f891481af2444481816b08a623f40c8891102d60ee452d83950742243448a853f0eca1f6c31088128127008447980ad003e2444011890302d6242c48980cd01260a4c05f823b04ee035c15c83d903220eda06bc0ad122209dc11d8903017e0a4c489816b0cea002447888ed0c761764076872f0db61c8c36883bb07a210641ec84530992070c0fa88fd11f6243408680e10d3e121c24287b114da13143b285230c42203c29b85d10fc21134201832f0a59024e01088f3003e244c06680ad1222008c481816b121623d400188eb0cea23bc004863b0bae243c00784ef01da1b7436d86d70da2241c11a80e5034a066c0d581a9035a23fc2398685012616942ae85c111f2045c0148311077a0f4421983c907a60f5c07584a101b2036c47e80e101ae1cd440f89150f6206e40ea80b1021a09c40f982ad04162ab4211410d8c761764350890c81af23f4070890f01da23cc27780ad01ae2434157827103e606dc129843d0cba12e206bc8fd11f6151448788f111da288c37c86f7122a13140dc8523101614c42268538812723ec2a288ff120e244c47980ad1222240c0b588f5000623ac477800911e223b447b84b1096e00ac22b843b11f2045c18883bd07a210641e483d501d203ac250850101ae23f42b885310a561604291832f098a1554201809302922a6c0ea40e59222243c0768913120605ac07283bb083208c41fd40e59222243c076890302d609c4106890d077a288c1e8884b1229008e00f8911004223cc48584ed00461b6437386df121e241c11b80e50d821ab435d847f121a24140a283d905be01e452d826d02ce05d447f85e91059039648580230db2243c36f8907046e20ac37286d50dce1a3c01088f309da152c00f891111e223b431d85d7022202b4342827708ea11cc072810d0b56171424d88f900520c4409183c907b2033c1618145098a09740894123922218ec2ec83b904da0e8434e890c821b23cc056890f105613b42a589110cea002447888ed0c76176441680df0c5e0a743f88065122a13543058619072a12cc3d88463007e1a8c3c3890d069606ea072c8ff0db2243c488827711e613b408886df120e08dc37380bf05720b5c1ec82cf01ca171447c811700520c4407580e907720edc0a7812d14e5039636c890f122209dc36f8907046e1b9c05f82b907b223cc27681110dca1b54072810b0622296c1dc890d072a0e8448a853f0bc2064a085c8f309da19cc21b88f9087611ac28c85170b220b8a072c6d9121e1b7c48382370dce02fc15c83d911e613b448881110daa1a5401f8a5b077212cc4868395090a2454069c0650325008e01088f309da152c00f8911121623c447685db0bb2008c36086ad0d761ad423f890d120a243c0b6839d052608ec161842f07b20b7c03c83b914b6059c0b7817511fe23e421d84bb00e202bc05c890914ea18dc320819d0cbe0be426d866f152102e600088f10b1613542484079922224341ce88f309da152c34a831111f210ec2e28519097616440198071015e0382011c913004223cc276801f1222242c31d85d9022203340568023052608ec13b80d300f2208448a839507760f64161814502260aac051c90d090e1a7a03cc023122601e406980a3017e008447980ad003e244413b890b05260334276854b11e223b405c8a3708e616f421d84b70c5a18bc47c84d50bd617941888a9111f60a6c3698419120e0cb41fd40b98046244c03c80d3014602fc01088f3015a007c48882770476242c14980cd09da044431d85d911fe19e423a8471017216ac2e2849b11f20c443a083d90586051408980cb8d4a243205cc8ff11e602b448882770476244c276854b14c218bc0d780cb06221d0420c8433079a0f641fd8137028a0534179890d0a7e1b8c40280b8819723cc27688ff122606bc2a5843711f210ec23585190a2e162c0af80cb029a07f2051c02111e602b400f891104ee08ec4858293019a13b4088854b0c76176405182b906220f6447c83bb087617141ce8395074212c448689150d4211c4410866f0085034e01088f3015a007c488802304ee244c066890b09da04442a588f111da03b439786db0e461b441dd83c9116e034c23985bd096e025431684d51521034e01088f3015a242c27689110222152c47888ed0cf211d405a88f900520c44250810a816b23cc21d80e4804701e401088f3015a244c00f80cd121613b448881110a9623c447685d90bae243c3ec800f01da1b7436d86d70da220d44838235008600a418883bd07920f4c01180b501be033c09a85bd098a242433c86f7094a24343288271036d008e00f8911121e03b401088f31226033448584ed0222) ((.seq (ReplayFast.packedGroup 6 0xd20abc1a9035a23ec27d8568829f0cdc19c833b121223f4283844b0a69052e28388fc829313ec2f285688287244c479890f017a0ae4164841511ea000c47588ef02f206940ed807b00fa0ff41ba805900ce0c643a2413989f617d42b4412391f6244c47888ed0b5a209c2a185ed01861fe422c8a870baa14b2029c9030b42014c08c8115021e23e447d88fd0a0e182409140ef8cf21334077413784f201ea09ac9030b5a18b431a87cd08be1614434412d803e240448185ad11e6242c3c486d50dca209c0b280cf012a17a42328632824717942a0845f0c6d047e489890f11e6242c47f81650f1e076a08ec78d052e23fa08bc5db0bae0c9419483270c85044e48780bd0c76176415c826f121a1e7c12440ef91e603bc485411186b60f74085c91111e6242c0138281020f01ec0cb83b681ab23f447c80010cea23dc06a8510807f244c47a800311d623bc01f8a9707f903b6479890b11fe22240b240e58c761764486879f0d421c7c3e640df87f60ff41b3838681bb240c2d584ed12220edc1df817d02fe23e42a38a1f121a0e4c5458915102e18ba06dc2ab0145035e06b88f88197240400488f111da23dc06540d98b5616c40e988f9025a035e0148a84819713142ab84830b35030e2f680c2801b175c485863b145223fc24a801f1202240c2d584ef1222003413b83b7077e05f40bf88f90a8e287c06b862e801b125400f8901120616ac27789110e66118c00680cb0c5a298431783bf0e72035e545890c814718ec2ec80a2819f23c44768a5c812f0e5c04b890c819709c41408a311219032650d890c818b060c0c288f90876125a061c8f111da150c52e86388173207451f40b5816a1f32024c90309da007c48085b512160124025805302320454087819f11f223ec47e82d90876141c30488690a4218dc3a88527036e14f42258908816b161431740b3903602c63cd87cc8123075c0e981bd02ee23f447c84f508760242057c63b0bb224343cf8097890e1a72048c5070a3101e618681550f9501c6528852c80472434243802280bf244c0d283fd07ce241c08d88f5000623ac47788f902ee00a40e681d301d602c454d80dd0531010e48782b1055a1cd431f8908807f00b4048403391fe19cc21b88f111da10ec50c84830b12163c26286390bbe23ec279802f145e1482018c90f001e2842011c63b0bb2032a010c1b702b9007e01088f3121618ec2eb801f1222008c02f89030a9613b401886c10d5a1aec35a847f121a2414487868302da0e7411d824f006620ac3c888ff02ce0eec1e483d307ae0f6403c82bb008e06dc07088fd094210ec2e284bb0c5e01c405c4033920a243c11d890d02da240c2a588f30ce600242ed85d90bae244c3cb85bd006610cc1e983d707b201e415d82c3008e0a3c0db8907121219a432b844d0a06197c0388763033900ce48188f30b7a2444486839d09da0eec1df816f0d2a23e421d85170976158c03880b90c6d00c601088f300be240c276854b0046007c488890b0bb618ec2ec85d71452044405686170d121254343882b012611d4238804308660f241e683d307ae0f64018803f121a00cc04b83950742245434e837b0936037a04bc90d015a24440498277047611c423a890309da19d4004863b0bb2025c2d5849b0d3a1a943d84097920620ac47f854b11ea000c47588ef0bb620b431780df0be617b43f5809706f61c2c3838137027623ec131891505760b0c48480c9023a047c14881c50166023c211841f05da0c641a182e880672434479863b0bb20314019403f91e602b44888277047623fc48184ed02da0e740a282bb008e02bc47c8311007d02be481882b11e613b42a5843b0b8a12cc31780330d2e162c061403f920620ac2a588f9094200dc47e88fb0eb217b410e8631051e184c1a086150fea24543ef84228067240c41588ff11e613b42a58673086e23c447685db0c7620b4530862f0be617b43f3813711f613cc08380c1098a042c1a088f90c1600fc0198520806323cc0568911012609dc2388475120620ac47f84ed0222152c47888ed001e03b439e81910062243437b86ed016a131447c8029019d00c6481882b11e613b4007873d015a08ec2a580af0b8a129447c80290942033c47e80e1036e23240188007006e23ec3ac85ed0fe900de06080368063240c21b88f111da0d042628631154a17b43f58031088e230c12240af847623cc48184ed01be1bbc48481f3015e097c259405f8046007c488802111e6242c47888ed0bb618ec2ec85d702d603640568617092a1a1c06b8471012602fc11d827700be036c1e883d908a60aec47e816d01c2243415382a50d3e2454242881506f61d9426287db0c42203a06dc91103220eda02fc8f3015a244413b80bf02d6003c27780ed10521cf41dd83d107a60f5c02f89150dea24340c886f5122205ac05f845311fa038407688f309de02b413b823b0cea00240f980af04be12cc06d857b0f5d036e05f845311fa0384414823b11e223b437887010eca13143ed86211026232c0dc81b700920752057c0710d2e02ba049c90f09de024a06cc01f122205ac011802111e6242c31d85d70d821ab435d86b508fe2434482890f0d0605b41ce80bf0476093c15d83d90775035e01088f309da152c00f891102d6008c485863b0bae28a40568617092a1a1c47f882b08e2) (ReplayFast.packedGroup 6 0x245401181b712121bec17c4047803e240448888ff121611cc06280cd11e223b450b84b1090e120c015843b121a131447c82710aa60edc1e883c903a6132407481ad11f614042b8403380762444007890b106a13c445b80330e661cdc0b786b50d4e1adc35888b511e624344828185004e059c0db890901c2054447e8915067206f41c98aa70866107a019c8b709e220d42a5811b00762444007890b11e223b434586d70da20fcc0a78735120e18e411c803311e603bc0c28a910dee1bf4380890d1212245413a8337072603ea019c90b0db2152c2788835029e18e415481b30dae241c11c8913116e003c345873507e61b4436d88b3023600ec00f89010cee19cc33a88f111da0334034885f07f622ac204841706aa0d2c03780fd122a1d8438088130f0e2a4401987548077007c48080d1008e16d42d6803b11e5011e068804b008e014448586b3036a08f40ee8913046220bc007801f120202cc05d80bf00be23cc3998735119a056c05786dd11fe09c40d2837907f6104420b81b706aa2424037813c81670344025805112161acc0da823d03ba244c118882f001e007c480863b0bae240c2a585cf0c5a02e40a789150d121ccc037878f11420adc111835480bf0344025804700a2242c35981b5047a07744898231105e003c00f8901017602dc05f88f30e66056c0608a930dba1b6c47f8907034a017c1aa806f122a1e6c05987d10e921dec3c18681052e23e4258840708ae05dc47c88ff006e2a1447d80c70205017e48381b51226007c480890b06be105c1b1835d023a1f443e5879b0e92017c48a40d192161acc0da81dd122608c4417800f003e240431d85d701e2240c08d80d1037216e42da85a711e623fc0138165034a0c540e986dd03c21a1c2bb805b09d604da068c82f12161acc007863b0bae23840688a290d0e1ccc41c86ae81a3242c35981b5119a03c4481811b047a07744898231105e007c480863b0bae1b7436b8907037623fc3c6815b0d0a23cc23c8027030a0a0403d819d03c2083c1aa81d5069601bc45489150f36079440681b701a106ee0d2817b06f208420dcc0f11206046c48586b3036a0774489882f001e18ec2eb81b914521a1c47f81a5037623cc01381790aee016c0e984eb03c204de09b87328377175c48586b30c7606e451488ff0d1203c4481811b036a08f40ee8913046220bc00f890109de00c443a81bb06aa01bc48a80b30e921dec47c826302ee0a3c18a41bb803e2404057803102da06d413589030bae242c31d8a2911fe06941af836503a61f0c0bb845711f212cc51e87490b1e1f320dcc0f11206046c48586b3036a08f40ee8913046220bc00f89010dae241c0dc88ff0f1a056c3e887cb11e61e6c3cf8749004e245448688f900de09cc0c0819d06a906e648586d7120e1b74078890302361acc0da823d03ba244c118882f003e24040dc835500de24543cd80b30fa21d2418a817711f106e648181a50236242c1af841703a604740bb82330f9503c648586b3036a20bc007801f1202152c2d684f101e222fc47085cf029e1cca0dac9050e8e0f92078c4f1003e24042d6854b12161acc0ee8913046220bc007843711e218ec2eb823d01e2173c3168a610172182448a88fd021e0ce41aa8417029e1a24343873311ba066c5148837099611f20cdc01f120216b4489890b02b623fc0d7847107f6087c2fd414f803e240448586db0da2033a078c23d09e2007c48085ad105e242c359800f000210dc45b88ab0e661f6406088f3004e066c139814f11f2110c0c0801f120216b42a584f1105e242c359800f116e1ccc36d86d1019e18e421b86d7120e1f6408d81dd122608c447888ed033a0d5407e88fb005e111c234803909b6013c54884c501e21f1447f419d91e6242c31d85d7082e0d6c08e8508829f007c480890b09e220bc359800f116e1ccc36d86d1019e1b5c483811b0b5a152c0ee891304621d2405987cb122a04740a781968337242c36b890702361acc0ee8913046220bc00f8901121a07943cf86f3122a1f44484811d066e065e20b8354818313c400f89010b5a152c417890b0d66056c42f88ff018205dc47c843b0e921b1424b85190b1e19fa060c15b11fe217c00f89010b5a152c278882f12161acc00788b70e661b6c36880cf0c7206cc36b890711661f6408d823d03ba244c118822b005222140cb835501fa23ec01b80c1005e297a07ec4f111e223b407e85df122a131419b86fd1211065e442802911fe152c00f8901019e18e40d9811b1226002447888ed11ee105c1ae83fb0f8a2a140758129098a22042ab84830b3905ae4798905004e243c05e8911121618ec2eb816a82fb24441ee8361154e07dc0db891501a21cda0bac9030b5e05fc0c588ff11f2151c386416f847e08f448786b1120905ae0b38205042a0ae40b4c2c907b205820b3c8f31222242c31d85d7041e0f4c0b0416391e62444485863b0bae0d6c1ee816180f60dfc1db41599226242c31d85d70d0605643f9415f804e0d6c1ee836100fa0ee4128820682bb1adc13e890e82b323cc2fa85f90749016619582a2806b26c44e789c9138a27044de89b9136a0b2416b8437000223cc4cb899d02f201ec03e81d300b2015c03380630332263c4d18993132226544cc899b133e26844d389ab135e26cc4d489b7098226ec4e589bf13a2))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1b943ac87f911ce001c48a839300de109a003c82512161e2400f89010f3623a400387d70eea2032014c00d121e08fc4858293028a0d9416c82d704d602fc08d801f120200842a5883100660d541a5806f122a1e6c30687d1102618e434782a88043007c480890b03a607540d289130f12209451c87d10f961e6c3a4891511f206f4014802080670cc42ed85d70a9620c40198325064e0b940a6890711f61de436540338662007c480890b12261e2436a86e50dbe048c1958906801b007c480890b001e00ec488800d0066240c2a5883509e216bc2d585a10b52167c47988ff11f218c408c8025008e05bc34586a70d6e1ac4486890500a2015405e873702fa0d5403780b3122a06dc3788aa107a601943a0891280ab00cc481854b09e220d4006801f1202167c318890b007616ac2d080470d160144353890d0d621adc0b788f30b5223e401281190b5e058c0b38355036e02ca028c2670662244c02c8262808f03bc0264033801a00ec488800f121623d400188eb11de046c0c4803302de1ad434586a70d6e1ac4479890d120a02ec0af802702ce06dc10382051212038405981fb03f223f41aa826706620bc44898263105207b418f82190656004447d82eb02b20ba4127838f076e0f0c0278039020a1bec48a81bd00a100ce01d8911001a0624485863b0bae00cc47980bb008e28a434384950212016c45b827b0b9a0edc1e2807b0056009c0414047806623cc05d803b122200340c4811b003e240448588f111da1b6c36b86d107e6241c11c80550222011c1aa845108ca1c8439684e3069601bc05984c5122a0cf430f88fd0a6a15d44064055806623cc006801f120200ec07785a311f2009448586d7120e08e42d086d912260fcc36886db017624440c4811b001e23c447685d90bae241443083e50c9a1dfc3bd8775089e115c060835500de02cc48a833d11fa188c29b85350aea204c40685d5013d011e01988f3001a007c480803b01de168c47c802512161b641f980bb12261b7408d89110b4206ec36b8907047215640c4800f050204441aa806f016e02cc48a833d103e288c47e8735121a188c38081f300be011c1e883c507a6074c03e807b041606ac033805b0115011e4798911050223e4012801f1202042c1dc80f3041e0e7c07582071106165a019c03b122200340c4811b001e007c480890b0ce619d403484ef0b62169402a88f911fe19e401484a9008e1b644148a21092a1cf405f8277118e0edc46c875507920f4c1ec83dd006e081416288fb0a8a08743ac82150f0e236c1aa400d80762444007801f1202242c01989030a9620d427885cf0c5a1834304860f029e245447e806f021e0034479804d02de1a9c35b890d1516024c218843306aa0ee413381751225024e3a1841f05621cda028c8f3120a009c48a8911154e059c21983c5040e107c126807c809b23cc485863b0bae1a1c2658576801b00cc481801f120213c42a585cf0c1223f4087860d122a01bc0a788350c5a00ec007890b0c76175c35a80690d12185c02a800d0fd617b41ee826311f60cac1aa40338076244400f8901121600cc028804d017602fc47986b50126011c062817b09f9011e48588f30d6a00ec30b86dd12260334118800f00d2046c488801f1202011c1aa806f01662454011827103e60edc20c83d307f6097c0d284fd092d011e4798913019a244400f89011216105c1ee83fb076e069413880c911fd00ce08d803b1222242c47a800311d623bc0048033008e02640b786b50d4e1adc35888f3121a24140c2815f004e059c1038205036e07ec0fc80e111fa02cc1aa826706620bc44898263105207b418f832b002223ec175815905d2093c3c8838f076e23fc1fa83c507be074c0ea807d00f6069c0de824b024a1fd448a87dd06d902ce48485db0bb20d2c037813d05f10266023803b1222003c485863b0bb2175c5148687092a23fc0bd809911e6042402d827b076e0f1403d802b004e15e204cc03b1222175c48580470c7628a447f817b0c2e20a424a86870066046c00788f5000623ac477805500d213bc01884710e7a239443a827711b20edc1e8843307a60f641ee81d303aa0b140d081a711f608743ac828b0fea238c003891500de06fc1aa842703460c7c191838d0722039a003c00711e223b41308a66808f00cc08d803b1222003c48585d90bae1a2c36e86db0dae1b441f986d9120e244c11c81bb11fe011c47981850132241443083e50c9a1dec3a6845f0056115c0608355016609ec05b40b380de2454479803b122202cc51182751219030647c835f06ba074c26480e9035a23ec280852a813323cc48586d7120e08e41f986d10db61a2c01d8911001e007c48088f111da009c140811106aa0d2c0378915103e02dc059845108ca1c842718105098a0cf430f809911f902de0378915103e0d2c48586d7120e08e401d8911003e24043918147067a23f4311880d0f521e941dc890d07b207d2059c06f122a207c01d8911001e007c48088f111da1cd451187010df6131448485530c3e0cf447e805f0b3616743d485070a160ee447c83c901d5017e000890d11e623c4249404792161b6436e83f30066046c01d8911122606ec47f86d7120e08e436886db0d16003c00f89010bb61764066806909de11cc062804710c6009c14083b707a60f741aa834b00de) (ReplayFast.packedGroup 6 0x19dc0048913022e0d541a582271025009e41d88f3004a243c13f823f003e23d400188eb11de22ac3638207040a22bc00e80190022017403b808900e500060058911001a243c003802911e609fc4858293017e08fc15c83d9076e0b24012807b05ae046c000812f03a500960158027004a020c47c40019216002c488800d121e001c01488f304fe0a4c05f823f05720f641db837912261b7c48386e50daa0ee41b2867b0236007c480854b117a20ac0678001120a1aa44868393122a00bc40987710ece1fe402c8354805f1b5447888ed0fd21f6c5438192800319cc488800d121e001c000802911e609fc4858293017e08fc15c83d9076e0df44fb83b905b20b2416b811b0cea009c455807b00fa081c09782fd003a077c4fd8993014e0232005c90b001a243c14980bf047e001c01488f304fe0ae41b282d9058e0b2416b867d02361ae43558905121a009c03d807d036e081403380e1003223f4005801300ba013c04e81d303be00cc08083548017002c33a800712161ae448286ab121a00344878293017e08fc01488f304fe0ae416c8027040e07e44fd89ff036e2424320820506ca046c33985db0bb200bc36a86e50dbe241c0f589f713f227d44f889ed13d227944f089dd13b2275401a854b00660d541a5806f0cbe2454228844901a500be48780bf047e0ae41b2811b122621ec1aa81db0702050a014c90b000e19f433d800d121e0a4c05f811b047e007c48088f111da1af4360891105720b5c1688365005216dc0c2818302f623e447f843b0a92019401d86d50dca1b7c09c890711f60cac017835500be17dc2b68553098a137c24184ba80bf23ec47c81d701ea03e427f80ff0296148201dc065000e242c35e89110052060c47c8549087605ec47f8185003e24042db800d121e1ab4486816d052602fc11f86c105720d9416f82d1082a0b5c35d89050cfa19ec08d891300e2075c01d85030976114423384e709be017c1aa834b00de245431280850efe146428b850709f613fc47e88fb01fe03da042c91511fe23e448088f111da0214048856d0aa61314338866f101d024648a89010bb617642fe80050aa617442ce880f0a0e1c7447e833d0cbd021648a88ff11f223c447684fb0a8215ac2b4855b0afe13143388812807723e421d88ff003e24042db8489007623ec27d85410afa15aa038c15711fd0196003890b0d7a2444014818311f2152421d817b11fe061400f89010b6e00344878293017e08fc36082b906ca0b7c20a86bb120a1ab433e867b023613b40e88149097623ec244803b0daa1b942f4882b019e18e201dc00d121e24340b6823f12260c9c1aa83fb07fa0ecc1b883770632095414380e28053242c006890f052602fc11f80070d820ae416783d905ae1aec48286bd1222046c00f8901076e00a42d280648053001c48586ad121a1af448886c1001a243c14980bf047e0ae41ec83b9073e1aec4828aa7122a0edc1b282d905a20b3c16b867d0cf6046c00f890111e223b4014803b00e2074c0ea8625010a244c36a86e5102a17dc2b68553098a137c2418599012212ec01381b712121d8c38b880c812300ac21d81b701c20352042c11b03a613240d688fb0ad213ec28080d680e30e7c48a811b0a9613b454588210c7217942f482a911f6244c409832700d31d9c1aa403b8236223409881d28053046c00f890b11fe0de448986d50dca1b7c40a89070052074c0ea81a1034e049c47d803b0eb21fe2003c90b001a243c14980bf047e17642eb800711e601a448880ef030a09ec15c82c907b2042c1db89050e5619b43268479005601ea034c00711e6242c006890f0526046c11f801f120206d4089802704f20b641b28055030a05e40c088ff11f21e343a485b9001a243c11f801f12021f2c3e78819104a1e7c48a8913121a01bc1aa811710f6021202ac01f1202242c4878293047e23cc08982c905ae06d413c8027017e046c31d85d700f6016c342878d0d1e1e3c47f891303b6069401981d2800f242c006890f052602fc08d823f003e24040568007122209dc15c82d707b20b3c02a81890b4a0edc032c0d911fd0156485800d121e0a4c05f823f015a001c48882770572105400f89010c76175c02a817b030a060c47f88f908e610ec50e86850e5612d422c84670d1e244c02f83fb035206b447d84fb0a8215f4240405f8bb6175c19883250caa241a02ac90b001a243c14980bf047e02b4003891104ee0ae416883d905ae046c00f890107720edc395824f019a11cc238891311fe1b5436f89070052074c0ea81a1034e049c47d8759008e245440a803b0ff1011e31d85d90726025a01dc9010c4a1ea43ed80ca805323fc08d801f1202152c41584ed117a030c06788fb0c720684195802f0bc203d409480ca800f02b4485800d121e0a4c05f811b047e007c480815b0b6a02bc47f814505ae001c0bc817b02ee04fc47c843b0e9200840488915103202c2010c5b5106213b43e58681092d001e006890f047e242c14980ad003e2404057814505b20b5c135815b11fe16d405f811b11e223b4003845908ca13b427384df03a600840d288a30342244c47d8789104a1d640384007801a243c11f890b052602b400f8901015e051416c842f05ae05b4135815b11fe16d405f811b005222fc43e81d303aa069445181a11152244c47d8789104a))) ((.seq (ReplayFast.packedGroup 6 0xd943a18427077e183c0a0862f11fe20ac029891307e20d5200dc0291222243c003801f1202242c056804700360f641df872b028213f200dc01b121d00a6488890f121600a435686bb121a24140a283d9154d00a6488890f000e007c48080ad008e0ee41ec801b84d2036c15f401589da16ac3068a748013000448184ed003e24042d5890b001a243c149854b047e1af4418803314c602e405680af0c1224540a288fd00de0d940878354800f007c480890b0d8202b413b826b015e2442000c00d121e08fc00f8901121618ec2eb80bf0002001c00488f3004a061c0c281790302244447f88f90f1a28a43a480750d0609fc35c86ab002e243448a816d0ade01bc21782c905b201fc0db820701c2094447e81bd083d00260038001001a243c05f811b047e007c480890b0c76175c2db80090d7a11fc36086ad0d762444341890d030a060c0bd824f02da23e447f82bb087615243c882d7082a0f6416382d105b20d9448983bf04ce0e3c1cc83550696006c00a8041005206a40d688fb09f615042b885170afa1dec281852a8053244c47c8549017e007c48083fb043e017a00ac34b120a23d400188eb11de176c2ec85d7036e081c102890901c207ec320865f11fa00e42268335009e005400882eb05d207ac3df401b872624541cf891303a22a2c41084011182204a004c01f120216dc487823f121619cc21b863b0bae28a434480ad11fe05ec0bb891111f202bc3c4878f087615243a4826b1226145c13384f3043e076a003c001001a243c05f811b047e242c31d85d7000e23cc012800911fe28a413f802b1222059c00d8169121e23cc13f8025017e007c480890b05720aec0b6890d0d522414103820500762434488801f1202242c0f083c503a607541dc83b707f210743d582fd049e0dbc17a838507620eb200dc00d121e001c47985d71216000431d800911fe28a413f80bf004a08fc0158167122200a403d807d00b620ec341802f0f2a006a014c00d121e001c47985d71216000431d800911fe28a413f80bf004a08fc015816702c6244408d801f11ea000c0f082c9078a0ae415d83b9076e05b445e824f06de24343548905040e081417e82f50052077c44f83f912260e14415838b07621fcc17483ad0eb60ccc1aa4029917a243c11f80bf057622d40b6801f1216229420e8915075a208440683b10ee21de404383848013001c47980250002003448780bf023608fc00f8901121618ec2eb802904fe00ac4888167006a00242d486290c5600dc03d807d00b620ec01786830576093c1ec83b6806f23e4488890b01e60f1401b83b70e8223ec1278a59122500d6488890f11e609fc01280bf006a0b5c16483d903a601ec09783b6806b243c479827f004a02fc00f890112160ae415d816d121a1aa44828207006a00ee03d807d091e00ba01ac90d0506244448088eb11de07841e281d303aa0ee41db80a1033202ac20e82fd0f560dcc04783af07590026006890f000e23cc014827f000202fc012823f0056059c488890b0012093c1db83c500f601f441d8a4f005f007c48588f5000623ac477816d121a1aa44828207040a006400e80a9002201dc0394009911a152c006890f047e02fc0008007005200ac48888f304fe009400f8901121619dc004863b0bae1a0c02d83a500f611bc25f84c709960f141db8379122620ac31c87f70c1a23043f1402b921e23cc13f8025121618ec2eb868d0d561a0c486805b02da29f403d4029800e23cc0128001001a243c05f890b0c76175c02686890d0e15dc02d84c70046244424a827b004f0edc1e2807a804723cc01280bf0236007c480890b036a1e2413c891300f606940f081d303be152c2d68831114a18e2003c001001a243c05f823f121618ec2eb80231452001c47f4023921e242c31d85d70d7a11fc36086ad12221a0c486824f02da006e52783b6800f0004006890f017e08fc00f8901015a001c488849504ee0edc1ec82bb02da008c05182ab1229001e485863b0002175c3438475015a1a24514800d121e02fc08d823f003e240447a88ef015e1e243c7826b1226067c13381a505ae1054169836506aa076c20081d303be04ec037828d1182065418c888b06d604841f683ea8003003448780bf023608fc00f890112160a4c003867b005223cc13f82b905b20d940128001030e06140bc8181122223fc47c86b90d5601d43a48207121a07cc0b6890901c223f400b891500de06f41aa8a0f10f61e8c48988250f15005e40c879b0fa5000601488f3004a242c006890f052602fc11f800704fe0ae416783d905920b5c33e811b003e240403d807d0002009c47f85a30b4223e401781d301d6005c04e801b00b9009e00581d3025e04ac01785b3076e2442005c5ad0b5224441db8133005d0006006890f017e00a4479800704fe242c149823f05720b24012807d00f60b6416783d905ae19f408d800b12220ee4000802703a6027401589050d522434033805d002e00bc21f8082805f03a447c402b804a242c015890d0d52081c102801d011500ae012825100ce022c1054027800223fc0058911001a243c003802911e609fc4858293017e08fc15c83d907720b24012807d00f60d9416c867d003e240447888ed0a9622f441d8027120a1aa44868393151624542cd88210aa600ac36a86e502e500ae48a88210236) ((.seq (ReplayFast.packedGroup 6 0x242c00d806f003a0d9400a817f11fe014c1aa826706620144489882b0f221fca00ec01b00de00444798025001a243c05e80091222002c13e80050002240c2a5823f1216176c2ec873f05560a9448480e10c82198417c88fd08a200e43b88777021e18b4131808700a2244c1aa85ed06b228ac47d401b801a243c00888f3017a0024488800b04fa001400089030a9608fc00f890111e223b448a88210c1a18d453a8051003624343d2802706ca00540bf88ff00a6177400e4027922a0b8400f89010f4a119c00089030c1a2084006890f002223cc05e80091222002c13e823f121623c447685db0e7e0a9c40688110ee217440438a8706f6244a00dc9150002240c00f89010c1a29d422f80050a96208431a8051001a243c00888f3017a0024488800b04fa08fc47888ed02da1cfc1ec8365002a05fc0c588ff0bba006c029801d80d22a8a00dc8f91222243c13e801f1202242c31d85d70d261ea436383bf0e9a093c28b85610d0500561ec82c911e60094488890b0c76175c0b0401180122444006890f001609f400280011206152c11f801f1202242c31d85d70b5613b400a847f0d5a2454341890d00de093c1c983bf08660f641ee87430ade183c025863700a20d52005c00912220014006890f121618ec2eb8a290d0e125447f800b11e602f4012805b04f605fc013400b8002240c00280090c2e20ac2eb890b0c7628a447f84950a960034487823f003e24042d584ed000e005431680dd122a01442f683dd00de23ec08a83548013001400089030a960034487823f003e2404485863b0bae16b441880090d7a1afc34686b90d5623cc3418905121a02f4012805b02da0aec21782c905b20d940408207036e094407088fd021e002c48a806f083e0d5430780510c69002e4848641003e240448185ad0a96176c2ec80b90ec6114432f40098002240c418801f120216b4002854b121618ec2eb8a290d0e0024479804d074a131c3164009800a242c31d85d70d121e2448982670f1e1a1c00089031062007c48085ad0a960034487823f09da001c00a80af0c5a298448a8049033601bc0cb40058002240c006890f047e007c480890b0526002447980bd004a001433d867d04fe0ae416483d9059e0d9400d8911001600a40378011031605fc47c88ff00a605241aa88fb064e0cac48986df120d004600f89010002240c004800d121e23cc05e8025000a09fc4858293047e0ae416483d9059e006c488800b005201bc1b282d905ba0b6c47a800311d623bc2ec85d700fa0ee41db807b07260e441c6890d0d52123c4828207040a00bc00e82f500320044175807703e20804174807303de07fc10980a5063e08b41aa88d1008a026a005c8f3031a16842d4807b11fe23e408c800a8053007c480800112062454306882100362444485800d121e0a4c00488f3017a08fc002827f05720f6416480250a9623c4476863b0bb229d431a803300fa0ee401487a9121a123c34d859b0cde153c54340338002240c48a8821003e2404306854b0c6a006c488890b001a243c149800911e602f411f800504fe0ae41b2867d0cf6062c0bf88f911fe014c0a480950bd223ec338866f12260c9c034880e8053240448a860d122223cc47888ed00fa0ee4036839f0b36153c01b8a868037242c006890f0526002447980bd047e001413f82b906ca0b6401280011206152c00f89010bb617642d680330d721aac4828207121a07cc48480e10c8223f40878355069601bc32f891508a202e2002c00911e60094006890f017a242c1498001120608fc00f890111e223b431d85d90bae006c48880ef04f6014c2d082b905920f641b28005121a00a41df87ab021a1a74337848f091a01fc54886850d1e244c01a891500de0aac1aa887b0e3100d6481854b10420182014c005121a006c488800911e6003448780bd04f6242c149823f05720b241ec802903160d94217801f1202000448180ef0b42014c012854b0c76176439583b3099a01fc01a848f00de1a9434f83550cde0aac0678427012a0fc44158912800b242c006890f0526002447980bd047e006c488827b05720f6400f89010002240c07785a10a9600141df8393073e2a2c48a8a75104213a40a980378ce219bc40840058036244400488f3001a243c05e827b12160a4c11f82b905920f64014818b11f20d9416c842f003e2404000890301de168402980250a961cac1d984cd006a01bc1aa803710421834002862f08be020a01bc16d003e240448185a10a96242c3a184270c1e0fc448986d510560252002c01f1202240c2d0854b11e223b42ec88cf104218340db815314ea242400284510ec61b0a01ac4cd11f2007c48089030b42152c48a88210c1a054c53a86350ce219bc22f8561101e1dd428b4029922223cc01281071215006e00488f31216003448782930002240c2a5823f003e240447888ed0c76175c2d688310066044c096841506ca006c3428165099a014c1aa806f069624543cd81530c1a0014551401b9226000448180331062007c48085ad1216003448782930a9608fc2ec878d0f1e23fc1fd81af0362114423384e90c6a033c30686090da619bc47e8907067e043c1d140099216003448782930002240c2a5823f003e24042d584ed000e00244888015122a01bc014801b0d5a1aec486890502da05141c9842f07b2) (ReplayFast.packedGroup 6 0x3e2404485800106a200244888005000616e42da85ad0b6623cc48188f901760734359802a800700040048911000a0c5c1a68351003e2404485863b0bae001c35986bd0d7e1a3435c86ab121e23cc3418017120a24340b680bd122a0c2c15d88f9085e1524001890310621f4c3d1841f0c1e18d431784cb08be0e942b085168007000400489111216001c355890d0d7a23cc31d80050bae1a34341805b004a1acc48780bd0d7e0d440b682bb0592020403182df05960b74217841500561ae448282ff0602007c4808317002e24541a7834d11ea000c47588ef00221e8c3e988250efa244c131828f007e072c0d5803c800f00040048911000a0c5c00f8901039a23e42a48007120620c409a804d087613b405a8a3c800f175c485800100122444002863b145223fc3438689000e23cc02683a500b605e42638023121e003c4178732800f00040048911121618ec2eb80050d121e244898a2911fe06940e688f90a921e3c18b834f06a2007c4808673086e02bc21d851709e60874005800702da02fc1478a790589002e487882f0061002618b85d90bae0c14183890511f219b421f864a800b000400f8901121600142d9806b11f1001600288f3000200241a98317069e0d341a8801f1202242c005868b0cf619f435c86ab121e24144868293017a05b4182830b06020bfc15c801711f20b5c20a842f05920b7416882d905be24542a4800d120620c43e987a3083e109c30786350c5e117c51e85170a0e23f40e38013002a23fc0c785eb0bd20e2406f8912802b240c3178635086e23cc48780bd000200241a8890b05260ae420a834f0ce623c44768565002a13cc0b885df0bde2a1c14c86d3148200b448340139206152431a88f3004a01f403d8067002a23fc009814909fe17ac1424015920618d447988f5000623ac47780570aca2a5c0b88912801b007c4808001062e24141828017122a0c2c47c8353069e003400887a30fa62094489801503ae106c1fe4015834a01c2008c001061623e42a4891505fe0c04486834d06a2007c48088f5000623bc31d841f084e06f40e088fd01c2141c0f98a3d04ae113c1b48287048614d4177876905d20c6c117400d803e24040008317120a0c1400b8915121a23cc012834d06a223d400188eb11de18ec41887d30f46107c21381cf037a01f403d88fd00ce038445681f3041208bc12b801905120da442d400b800a23cc0008317069e0d4400f8901121607340aa88f90a92002c481812d1062244c3e581350f1a1e3c47f81b1001a243c1498a790225003648184f1029e173a005c001036a0bfc1808155000a23cc0048317069e0d341a8801f1202242c47a80030176002c4878055052605e408988ff082a10bc3c68079002e1f3c41289150f461e7c489890d02da283c21381cb07c20f8c48d80de8017002c00288f3017600040aa8353062e0d3c48586dd0db220bc3e5878d062a05e447f400b800a23cc05d8001036a0bfc1808155004a002418b834f069a0d4400f8901121623d400188eb11de20c445987cb0f9a1e3434787a30f361e7c47f8913023e2454486817901da13c445b8043080a10d420f842700f606fc02b8a96800b00041a98317069e007c480890b02b616d435e88ff039a055447c8549087628f40058903001a1b7436c882f000a1f2c05d817906290036485801f1202000418b86bd02aa073447c8549087616d451e800b1206141c47e815b11fe02bc004834f069a0d444878293017e05b400680170f9e24543d181bd141d003648782930d1e1e3c0ed8912800b007c48085b5000a242a005c6bd0b6a20c4276802110be02d2004c90b001224440ae819080130c5c00f890112160ed435f81b5039a23e42d9800911e609e413980e5121d002600f890112161afc0e688f90b6606d400380af121e09cc002c82f09de091a000c01f1202242c006890f047e0004481800500122444005827d002223cc05e8025003606342d48163002a23e439f811902da2434354802700de0d54198801c804f002c485800d121e08fc00888f300122444002827d017a006c0c680150e7e05b448686a9120a00940b38207003e240400089030b5223e408c81630b3e245441087a505c21c5440682250ee20d5400ec16b04c5006e006890f002223cc05e80091222002c13e80050002240c11f801f1202))))))))))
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
def cut : Nat := 0x2000000000008000000000000000100020000001000000000000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.up 2 [1, 6, 10]), 0x2a03402803),
((.up 2 [1, 6, 34]), 0x8a03402803),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.up 2 [1, 10, 34]), 0x8a05402803),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 23]), 0x5e04407807),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.low 7 [5, 3, 15, 23, 39, 71]), 0x21c2382702e03c03c05006),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.endpt 6 0), 0x87903),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [7, 24, 72]), 0x1220c40880f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 10 [12, 14, 26]), 0x6a0740c815),
((.up 10 [12, 2, 26]), 0x6a0640a805),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x4504a03403805409004),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 27]), 0x6e07c0c817),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.up 11 [12, 43, 75]), 0x12e15c0c817),
((.up 11 [3, 27, 43]), 0xae0dc0b807),
((.up 11 [27, 43, 75]), 0x12e15c1b817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.cycle [11, 12, 27, 28]), 0x720dc0c817),
((.endpt 10 0), 0x8b903),
((.up 12 [10, 16, 76]), 0x1320840c815),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x2302602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x2302602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x2302602c0380320580a008)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.low 12 [11, 10, 16, 4, 44, 76]), 0x2302602c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x2302601c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.endpt 11 2), 0x8c907),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 45, 77]), 0x13616c0e81b),
((.up 13 [29, 45, 77]), 0x13616c1d81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.up 14 [13, 10, 6]), 0x3a06c0a80d),
((.up 14 [13, 10, 30]), 0x7a0740d815),
((.up 14 [13, 10, 46]), 0xba0740d815),
((.up 14 [13, 30, 46]), 0xba0f40e81b),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.up 15 [13, 11, 7]), 0x3e06c0b80f),
((.up 15 [13, 11, 31]), 0x7e07c0d817),
((.up 15 [13, 11, 47]), 0xbe07c0d817),
((.up 15 [13, 31, 47]), 0xbe0fc0f81b),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.up 16 [15, 12, 8]), 0x4207c0c811),
((.up 16 [15, 8, 32]), 0x820840f811),
((.up 16 [15, 8, 48]), 0xc20840f811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [14, 8, 32]), 0x820840e811),
((.up 16 [14, 8, 48]), 0xc20840e811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x2482903202c05009411004),
((.endpt 17 0), 0x92903),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 19 [23, 27, 3]), 0x6e0bc13807),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.up 19 [27, 3, 51]), 0xce0dc13807),
((.up 20 [19, 18, 24]), 0x620a413825),
((.up 20 [18, 24, 84]), 0x1520c414825),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.endpt 21 19), 0x96929),
((.up 23 [21, 31, 55]), 0xde0fc1782b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 23 [31, 7, 55]), 0xde0fc1780f),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xc417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [22, 8, 56]), 0xc416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xc414811),
((.up 24 [32, 8, 56]), 0x10418811),
((.up 25 [26, 27, 29]), 0x760dc1a833),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.low 25 [27, 29, 17, 9, 57, 89]), 0x2642c83903a06c0cc11012),
((.cycle [25, 26, 27, 28]), 0x720dc1a833),
((.up 26 [25, 30, 10]), 0x7a0d419815),
((.up 26 [25, 30, 58]), 0xea0f41a833),
((.up 26 [25, 18, 58]), 0xea0d419825),
((.up 26 [30, 18, 10]), 0x7a0d412815),
((.up 26 [30, 18, 58]), 0xea0f41a825),
((.up 26 [30, 10, 58]), 0xea0f41a815),
((.up 26 [30, 58, 90]), 0x16a1d41e835),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.up 26 [18, 10, 90]), 0x16a0d412815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 30, 18, 10, 58, 90]), 0x2682d03a03c06a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.cycle [26, 28, 30, 32]), 0x820f41c835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.cycle [26, 28, 58, 60]), 0xf21d41c835),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.up 27 [28, 31, 91]), 0x16e0fc1c837),
((.up 27 [25, 31, 19]), 0x7e0dc19827),
((.up 27 [25, 19, 59]), 0xee0dc19827),
((.up 27 [31, 19, 11]), 0x7e0dc13817),
((.up 27 [31, 19, 59]), 0xee0fc1b827),
((.up 27 [31, 11, 91]), 0x16e0fc1b817),
((.up 27 [31, 59, 91]), 0x16e1dc1f837),
((.up 27 [19, 59, 91]), 0x16e1dc1b827),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.cycle [27, 31, 59, 63]), 0xfe1dc1f837),
((.endpt 26 11), 0x9b919),
((.endpt 26 19), 0x9b929),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 20]), 0x720dc1a829),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 20, 60]), 0xf20e41b829),
((.up 28 [27, 12, 60]), 0xf20e41b819),
((.up 28 [27, 12, 92]), 0x1720e41b819),
((.up 28 [27, 60, 92]), 0x1721e41c837),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 12, 92]), 0x1721041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 28 [12, 60, 92]), 0x1721e41c819),
((.low 28 [27, 26, 32, 20, 60, 92]), 0x2702e03c0400720d81a028),
((.up 29 [30, 21, 13]), 0x7a0ec1581b),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 29 [21, 13, 61]), 0xf60ec1581b),
((.up 30 [29, 32, 26]), 0x820f41d835),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [29, 26, 22]), 0x7a0ec1a82d),
((.up 30 [29, 26, 62]), 0xfa0f41d835),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.up 31 [32, 29, 27]), 0x820fc1d837),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [27, 63, 95]), 0x17e1fc1f837),
((.up 31 [23, 15, 63]), 0xfe0fc1781f),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.up 32 [31, 30, 28]), 0x820fc1e839),
((.up 32 [31, 30, 96]), 0x1821041f83d),
((.up 32 [31, 28, 96]), 0x1821041f839),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x500600410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x5006004107c0e018020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0x5006004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x5006004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x5006004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x5002083e0780e018020),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.endpt 31 21), 0xa092d),
((.endpt 31 25), 0xa0935),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 38, 2]), 0x9a12422805),
((.low 34 [33, 38, 42, 50, 2, 98]), 0x5106206409811421004),
((.endpt 33 0), 0xa2903),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [36, 51, 3]), 0xce12423807),
((.low 35 [33, 39, 43, 51, 3, 99]), 0x28c3183305609c11c21006)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.endpt 34 0), 0xa3903),
((.up 36 [35, 52, 100]), 0x1921a424847),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.cycle [36, 44, 52, 60]), 0xf21a42c849),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.up 38 [34, 46, 54]), 0xda17426845),
((.up 38 [34, 46, 6]), 0xba1342280d),
((.up 38 [34, 54, 6]), 0xda1342280d),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.endpt 37 19), 0xa6929),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 7]), 0xbe13c2380f),
((.up 39 [35, 47, 103]), 0x19e17c27847),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0x14426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0x14424811),
((.up 40 [48, 56, 8]), 0x18428811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 41 [43, 45, 57]), 0xe616c2b853),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x548690720b414c21012),
((.low 41 [42, 43, 45, 33, 9, 105]), 0x5486905a0ac14c21012),
((.endpt 40 0), 0xa9903),
((.up 43 [44, 59, 107]), 0x1ae1dc2c857),
((.up 43 [41, 35, 11]), 0xae14c23817),
((.up 43 [47, 35, 11]), 0xbe15c23817),
((.up 43 [47, 35, 107]), 0x1ae17c2b847),
((.up 43 [35, 59, 11]), 0xee15c23817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x2ac3583b05e0b015c29046),
((.cycle [43, 44, 47, 48]), 0xc217c2c857),
((.cycle [43, 47, 107, 111]), 0x1be35c2f857),
((.endpt 42 11), 0xab919),
((.endpt 42 19), 0xab929),
((.endpt 42 21), 0xab92d),
((.endpt 42 26), 0xab937),
((.endpt 42 31), 0xab941),
((.endpt 42 35), 0xab949),
((.endpt 42 38), 0xab94f),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [43, 36, 60]), 0xf21642b849),
((.up 44 [43, 36, 12]), 0xb215c24819),
((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [48, 36, 60]), 0xf21842c849),
((.up 44 [48, 36, 12]), 0xc216424819),
((.up 44 [48, 60, 12]), 0xf21842c819),
((.up 44 [48, 60, 108]), 0x1b21e430859),
((.up 44 [48, 12, 108]), 0x1b21842c819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 44 [36, 60, 12]), 0xf216424819),
((.up 45 [46, 47, 13]), 0xbe1742d81b),
((.up 45 [41, 37, 13]), 0xb614c2581b),
((.up 45 [41, 61, 13]), 0xf616c2981b),
((.up 45 [37, 61, 13]), 0xf616c2581b),
((.up 46 [45, 48, 38]), 0xc21742d84d),
((.up 46 [45, 48, 62]), 0xfa1842e85b),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [48, 38, 14]), 0xc21742681d),
((.up 46 [48, 38, 110]), 0x1ba1842e84d),
((.up 46 [48, 62, 110]), 0x1ba1f43085d),
((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.low 46 [45, 42, 38, 62, 14, 110]), 0x5706e07c0ba1682601c),
((.endpt 45 0), 0xae903),
((.up 47 [48, 45, 39]), 0xc217c2d84f),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0xfe1842f81f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 39, 111]), 0x1be17c2b84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.up 48 [46, 44, 112]), 0x1c21842e859),
((.up 48 [46, 16, 112]), 0x1c21842e821),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x580700610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x580700610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x580700610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x580700610bc1702c020)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x580700610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x5803085e0b816028020),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 13), 0xb091d),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 25), 0xb0935),
((.endpt 47 26), 0xb0937),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 42), 0xb0957),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 12), 0xb191b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 54, 34]), 0xda19431845),
((.up 50 [49, 54, 18]), 0xda19431825),
((.up 50 [49, 58, 34]), 0xea19431845),
((.up 50 [49, 34, 18]), 0xca18c22825),
((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 55, 19]), 0xde19c31827),
((.up 51 [49, 59, 35]), 0xee19c31847),
((.up 52 [51, 56, 36]), 0x1a433849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 52 [50, 56, 36]), 0x1a432849),
((.up 52 [50, 60, 36]), 0xf21a432849),
((.up 52 [56, 60, 36]), 0x1e434849),
((.up 52 [56, 60, 20]), 0x1e434829),
((.up 52 [56, 60, 116]), 0x3a43c869),
((.up 52 [56, 36, 20]), 0x1a424829),
((.up 52 [56, 36, 116]), 0x3a434849),
((.up 52 [56, 20, 116]), 0x3a434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.cycle [52, 56, 116, 120]), 0x74869),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.low 53 [54, 55, 61, 37, 21, 117]), 0x2d43a83d06e0d81ac2502a),
((.up 54 [53, 56, 38]), 0x1b43584d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [56, 50, 38]), 0x1b43284d),
((.up 54 [56, 62, 38]), 0x1f43684d),
((.up 54 [56, 62, 22]), 0x1f43682d),
((.up 54 [56, 62, 118]), 0x3b43e86d),
((.up 54 [56, 38, 22]), 0x1b42682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.cycle [54, 56, 118, 120]), 0x7686d),
((.up 55 [56, 53, 63]), 0x1fc3786b),
((.up 55 [56, 53, 23]), 0x1bc3582f),
((.up 55 [56, 63, 39]), 0x1fc3784f),
((.up 55 [56, 63, 23]), 0x1fc3782f),
((.up 55 [56, 63, 119]), 0x3bc3f86f),
((.up 55 [56, 39, 23]), 0x1bc2782f),
((.up 55 [56, 23, 119]), 0x3bc3782f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 55 [53, 63, 39]), 0xfe1bc3584f),
((.up 55 [51, 63, 39]), 0xfe1bc3384f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.cycle [55, 56, 119, 120]), 0x7786f),
((.up 56 [55, 52, 120]), 0x37869),
((.up 56 [54, 52, 120]), 0x36869),
((.up 56 [52, 40, 120]), 0x34851),
((.up 56 [52, 24, 120]), 0x34831),
((.low 56 [55, 54, 52, 64, 40, 24]), 0xb806e0d81a028030),
((.endpt 55 2), 0xb8907),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 19), 0xb8929),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 47), 0xb8961),
((.up 57 [58, 61, 49]), 0xf61d439863),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 57 [61, 49, 25]), 0xf61cc31833),
((.low 57 [58, 59, 61, 41, 25, 121]), 0x2e43c83d0760e81cc29032),
((.cycle [57, 58, 59, 60]), 0xf21dc3a873),
((.up 58 [57, 60, 62]), 0xfa1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [60, 62, 50]), 0xfa1e43a865),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 50, 26]), 0xf21d432835),
((.up 58 [60, 26, 122]), 0x1ea1e43a835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 58 [62, 50, 26]), 0xfa1d432835),
((.up 58 [62, 26, 122]), 0x1ea1f43a835),
((.low 58 [57, 62, 50, 42, 26, 122]), 0x5d07a07c0ea1c832034),
((.low 58 [57, 60, 50, 42, 26, 122]), 0x5d07a0780ea1c832034),
((.endpt 57 27), 0xba939),
((.endpt 57 48), 0xba963),
((.up 59 [60, 57, 63]), 0xfe1e43b873),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 63, 51]), 0xfe1e43b867),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 51, 27]), 0xf21dc33837),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 63, 27]), 0xfe1dc39837),
((.up 59 [63, 51, 27]), 0xfe1dc33837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.low 59 [57, 63, 51, 43, 27, 123]), 0x2ec3d83f0770e41982b036),
((.endpt 58 12), 0xbb91b),
((.endpt 58 57), 0xbb975),
((.up 60 [59, 58, 28]), 0xf21dc3a839),
((.up 60 [52, 44, 124]), 0x1f21e434859),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x5e07c0790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x5e07c0790ec1a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e07c0790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x5e07c0790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x5e07c0790ec1d034058)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.low 60 [59, 58, 64, 52, 44, 28]), 0x5e03c8760e81a02c038),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 14), 0xbc91f),
((.endpt 59 19), 0xbc929),
((.endpt 59 21), 0xbc92d),
((.endpt 59 25), 0xbc935),
((.endpt 59 26), 0xbc937),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 37), 0xbc94d),
((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 52), 0xbc96b),
((.endpt 59 55), 0xbc971),
((.endpt 59 56), 0xbc973),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [63, 29, 125]), 0x1f61fc3d83b),
((.low 61 [63, 57, 53, 45, 29, 125]), 0x2f43e83f07b0e41a82d03a),
((.endpt 60 24), 0xbd933),
((.endpt 60 40), 0xbd953),
((.up 62 [61, 58, 54]), 0xfa1ec3a86d),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [61, 54, 30]), 0xfa1ec3683d),
((.up 62 [58, 54, 46]), 0xfa1d43685d),
((.up 62 [58, 46, 30]), 0xfa1d42e83d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x5f07e07d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x5f07e07d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x5f07e07d0f41d02e03c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.low 62 [61, 64, 58, 54, 30, 126]), 0x5f07e07d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x5f07e07d0f41d03605c),
((.endpt 61 11), 0xbe919),
((.endpt 61 19), 0xbe929),
((.endpt 61 21), 0xbe92d),
((.endpt 61 25), 0xbe935),
((.endpt 61 26), 0xbe937),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [59, 47, 31]), 0xfe1dc2f83f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x5f87f07f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x5f87f07f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x5f87f07f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x5f87f07f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x5f87f07f0f41d83705e),
((.endpt 62 11), 0xbf919),
((.endpt 62 19), 0xbf929),
((.endpt 62 31), 0xbf941),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 59), 0xbf979),
((.endpt 62 61), 0xbf97d),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 66 [65, 70, 74]), 0x12a23442883),
((.up 68 [72, 76, 84]), 0x15226448889),
((.up 68 [72, 76, 100]), 0x19226448889)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 68 [72, 84, 100]), 0x1922a448889),
((.low 68 [67, 66, 76, 84, 100, 4]), 0x3205409811221842008),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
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
((.up 73 [74, 77, 65]), 0x13625449883),
((.up 74 [76, 78, 106]), 0x1aa2744c895),
((.up 74 [76, 90, 106]), 0x1aa2d44c895),
((.up 74 [76, 106, 10]), 0x1aa2644a815),
((.up 74 [78, 90, 106]), 0x1aa2d44e895),
((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x3505a09c12a24842014),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x2d04e09812a24842014),
((.cycle [74, 76, 106, 108]), 0x1b23544c895)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [76, 79, 91]), 0x16e27c4c897),
((.up 75 [76, 79, 107]), 0x1ae27c4c897),
((.up 75 [76, 91, 107]), 0x1ae2dc4c897),
((.up 75 [76, 91, 11]), 0x16e2644b817),
((.up 75 [76, 107, 11]), 0x1ae2644b817),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [73, 79, 67, 91, 107, 11]), 0x3585b09e12e24843016),
((.low 75 [76, 73, 79, 67, 107, 11]), 0x3584f09812e24843016),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x2d84f09812e24843016),
((.cycle [75, 76, 91, 92]), 0x1722dc4c897),
((.cycle [75, 91, 107, 123]), 0x1ee35c5b897),
((.up 76 [75, 74, 92]), 0x1722644b895),
((.up 76 [75, 74, 12]), 0x13225c4a819),
((.up 76 [75, 68, 12]), 0x13225c44819),
((.up 76 [75, 92, 12]), 0x1722644b819),
((.up 76 [74, 80, 12]), 0x1422644a819),
((.up 76 [74, 68, 92]), 0x1722644a889),
((.up 76 [74, 68, 12]), 0x13225444819),
((.up 76 [74, 92, 12]), 0x1722644a819),
((.up 76 [80, 108, 12]), 0x1b22844c819),
((.up 76 [68, 108, 12]), 0x1b226444819),
((.up 76 [92, 108, 12]), 0x1b22e44c819),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x3605c0a013225044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0x3605c0a013225844018),
((.low 76 [75, 74, 68, 92, 108, 12]), 0x3605c09912c25044018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x3605c0a01322584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x3605009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x2e05009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x3605c0a01322584a088),
((.up 77 [78, 79, 13]), 0x13e2744d81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 80, 74]), 0x1422744d895),
((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.up 79 [80, 77, 75]), 0x14227c4d897),
((.up 79 [77, 75, 71]), 0x13e26c4b88f),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 76, 72]), 0x14227c4c891),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891),
((.up 80 [78, 76, 72]), 0x1422744c891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [76, 72, 96]), 0x1822844c891),
((.up 80 [76, 72, 112]), 0x1c22844c891),
((.up 80 [72, 96, 112]), 0x1c230450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.cycle [82, 84, 90, 92]), 0x1722d4548a5),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.up 84 [92, 116, 20]), 0x1d22e454829),
((.up 84 [68, 116, 20]), 0x1d22a444829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 92, 68, 116, 20]), 0x3a05c0a914c29044028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [87, 93, 21]), 0x1762bc5582b),
((.up 86 [85, 82, 94]), 0x17a2b4558a5),
((.up 86 [85, 94, 70]), 0x17a2b45588d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 71, 119, 23]), 0x3b8580af1542984702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.cycle [87, 88, 95, 96]), 0x1822fc588af)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [87, 72, 120]), 0x2c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [86, 72, 120]), 0x2c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 88 [84, 72, 120]), 0x2c454891),
((.up 88 [96, 72, 120]), 0x30458891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.low 89 [91, 93, 81, 73, 121, 25]), 0x3c85d0b616628849032),
((.low 89 [90, 93, 81, 73, 121, 25]), 0x3c85d0b416628849032),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3),
((.cycle [89, 90, 93, 94]), 0x17a2ec5a8b3),
((.up 90 [92, 82, 122]), 0x1ea2e45a8a5),
((.up 90 [92, 122, 26]), 0x1ea2e45a835),
((.up 90 [94, 82, 74]), 0x17a2d452895),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.up 90 [94, 82, 26]), 0x17a2d452835),
((.up 90 [94, 122, 26]), 0x1ea2f45a835),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 92, 82, 74, 122, 26]), 0x3d05c0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 83, 123]), 0x1ee2e45b8a7),
((.up 91 [92, 83, 27]), 0x1722dc53837),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [92, 123, 27]), 0x1ee2e45b837),
((.up 91 [89, 83, 75]), 0x16e2cc53897),
((.up 91 [89, 83, 123]), 0x1ee2dc598a7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 91 [89, 75, 27]), 0x16e2cc4b837),
((.up 91 [89, 123, 27]), 0x1ee2dc59837),
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7),
((.up 91 [95, 83, 27]), 0x17e2dc53837),
((.up 91 [95, 75, 123]), 0x1ee2fc5b897),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.up 91 [83, 75, 123]), 0x1ee2dc53897),
((.up 91 [83, 75, 27]), 0x16e29c4b837),
((.up 91 [83, 123, 27]), 0x1ee2dc53837),
((.up 91 [75, 123, 27]), 0x1ee2dc4b837),
((.low 91 [89, 95, 83, 75, 123, 27]), 0x3d85f0b71642984b036),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.low 91 [92, 89, 95, 83, 75, 27]), 0x2f85c0b71642984b036),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7),
((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 90, 76]), 0x1722dc5a899),
((.up 92 [91, 90, 124]), 0x1f22e45b8b5),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 76]), 0x1822e45b899),
((.up 92 [91, 96, 124]), 0x1f23045c8b7),
((.up 92 [91, 96, 28]), 0x1822e45b839),
((.up 92 [91, 84, 76]), 0x1722dc54899),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [91, 76, 124]), 0x1f22e45b899),
((.up 92 [91, 76, 28]), 0x1722dc4c839),
((.up 92 [91, 124, 28]), 0x1f22e45b839),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 76]), 0x1822e45a899),
((.up 92 [90, 96, 124]), 0x1f23045c8b5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.up 92 [90, 84, 76]), 0x1722d454899),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [96, 84, 76]), 0x1822e454899),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 76, 124]), 0x1f23045c899),
((.up 92 [84, 76, 124]), 0x1f22e454899),
((.low 92 [90, 96, 84, 76, 124, 28]), 0x3e0600b91682a04c038),
((.low 92 [91, 90, 84, 76, 124, 28]), 0x3e05c8b61682a04c038),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 96, 30]), 0x1822f45d83d),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.up 94 [86, 78, 126]), 0x1fa2f45689d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.low 94 [93, 96, 86, 78, 126, 30]), 0x3f0600bd1742b04e03c),
((.low 94 [93, 96, 90, 78, 126, 30]), 0x3f0600bd1742d04e03c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 93, 31]), 0x1822fc5d83f),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [96, 91, 31]), 0x1822fc5b83f),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 87, 31]), 0x1822fc5783f),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [96, 79, 31]), 0x1822fc4f83f),
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 91, 87]), 0x17e2ec5b8af),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e),
((.up 96 [94, 92, 32]), 0x1822f45c841),
((.up 96 [92, 128, 32]), 0x2023045c841),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x400608bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x400608be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x400608be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.low 96 [95, 94, 92, 88, 128, 32]), 0x400608be1782e058040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x3045f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x400608be1782e0580a0),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [116, 68, 36]), 0x1d232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x3b86f0d019e3184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0x3b86f0d019e3286308e),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [103, 120, 72]), 0x34467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891),
((.up 104 [102, 120, 72]), 0x34466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x34464891),
((.up 104 [112, 120, 72]), 0x38468891),
((.up 105 [106, 107, 109]), 0x1b635c6a8d3),
((.up 106 [108, 110, 122]), 0x1ea3746c8d5),
((.up 106 [108, 110, 74]), 0x1ba3646a895),
((.up 106 [108, 122, 74]), 0x1ea3646a895)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 106 [110, 122, 74]), 0x1ea3746a895),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x7a0dc1aa34862094),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x7a0d81aa34862094),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x6e0d81aa34862094),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x7a0dc1b0354690c4),
((.cycle [106, 108, 110, 112]), 0x1c23746c8d5),
((.cycle [106, 108, 122, 124]), 0x1f23d46c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5),
((.up 107 [108, 111, 75]), 0x1be3646b897),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.up 107 [123, 75, 43]), 0x1ee35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.low 107 [108, 105, 111, 99, 123, 75]), 0x3d86f0d81ae34863096),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 124]), 0x1f23646b8d5),
((.up 108 [107, 106, 76]), 0x1b235c6a899),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [106, 112, 100]), 0x1c23646a8c9),
((.up 108 [106, 112, 124]), 0x1f23846c8d5),
((.up 108 [106, 112, 76]), 0x1c23646a899),
((.up 108 [106, 112, 44]), 0x1c23646a859),
((.up 108 [106, 100, 124]), 0x1f23646a8c9),
((.up 108 [106, 100, 76]), 0x1b235464899),
((.up 108 [106, 124, 76]), 0x1f23646a899),
((.up 108 [106, 124, 44]), 0x1f23646a859)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.up 108 [106, 76, 44]), 0x1b23544c859),
((.up 108 [112, 100, 76]), 0x1c236464899),
((.up 108 [112, 124, 76]), 0x1f23846c899),
((.low 108 [107, 112, 100, 124, 76, 44]), 0x3e0700d91ac3204c058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 106]), 0x1c23746d8d5),
((.up 110 [109, 106, 102]), 0x1ba36c6a8cd),
((.up 110 [109, 106, 126]), 0x1fa3746d8d5),
((.up 110 [112, 106, 102]), 0x1c23746a8cd),
((.up 110 [112, 106, 126]), 0x1fa3846e8d5),
((.up 110 [112, 106, 78]), 0x1c23746a89d),
((.up 110 [112, 106, 46]), 0x1c23746a85d),
((.up 110 [106, 102, 126]), 0x1fa3746a8cd),
((.up 110 [106, 102, 78]), 0x1ba3546689d),
((.up 110 [106, 102, 46]), 0x1ba3546685d),
((.up 110 [106, 126, 78]), 0x1fa3746a89d),
((.up 110 [106, 126, 46]), 0x1fa3746a85d),
((.up 110 [102, 126, 46]), 0x1fa3746685d),
((.low 110 [109, 112, 102, 126, 78, 46]), 0x3f0700dd1b43304e05c),
((.up 111 [112, 109, 107]), 0x1c237c6d8d7),
((.up 111 [112, 109, 103]), 0x1c237c6d8cf),
((.up 111 [112, 109, 127]), 0x1fe3846f8db),
((.up 111 [112, 107, 103]), 0x1c237c6b8cf),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7),
((.up 111 [112, 107, 79]), 0x1c237c6b89f),
((.up 111 [112, 107, 47]), 0x1c237c6b85f),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 103, 79]), 0x1c237c6789f),
((.up 111 [112, 103, 47]), 0x1c237c6785f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 111 [112, 127, 79]), 0x1fe3846f89f),
((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [112, 79, 47]), 0x1c237c4f85f),
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 107, 47]), 0x1be36c6b85f),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 103, 79]), 0x1be35c6789f),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.low 111 [112, 109, 103, 127, 79, 47]), 0x3f8700df1b43384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.low 111 [112, 109, 107, 103, 79, 47]), 0x3806f8da1ac3384f05e),
((.up 112 [111, 110, 128]), 0x2023846f8dd),
((.up 112 [111, 110, 80]), 0x1c237c6e8a1),
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 108, 80]), 0x1c237c6c8a1),
((.up 112 [111, 108, 48]), 0x1c237c6c861),
((.up 112 [111, 104, 48]), 0x1c237c68861),
((.up 112 [110, 104, 48]), 0x1c237468861),
((.up 112 [110, 128, 80]), 0x2023846e8a1),
((.up 112 [110, 128, 48]), 0x2023846e861),
((.up 112 [110, 80, 48]), 0x1c237450861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 116 [120, 124, 100]), 0x3e4748c9),
((.up 116 [120, 124, 84]), 0x3e4748a9),
((.up 116 [120, 124, 52]), 0x3e474869),
((.up 116 [120, 100, 84]), 0x3a4648a9),
((.up 116 [120, 84, 52]), 0x3a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 84, 52]), 0x1f23a454869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068),
((.up 118 [120, 126, 102]), 0x3f4768cd),
((.up 118 [120, 126, 86]), 0x3f4768ad),
((.up 118 [120, 126, 54]), 0x3f47686d),
((.up 118 [120, 102, 86]), 0x3b4668ad),
((.up 118 [120, 102, 54]), 0x3b46686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.up 119 [120, 127, 103]), 0x3fc778cf),
((.up 119 [120, 127, 87]), 0x3fc778af),
((.up 119 [120, 127, 55]), 0x3fc7786f),
((.up 119 [120, 103, 87]), 0x3bc678af),
((.up 119 [120, 103, 55]), 0x3bc6786f),
((.up 119 [120, 87, 55]), 0x3bc5786f),
((.cycle [119, 120, 127, 128]), 0x4047f8ef),
((.up 120 [119, 118, 56]), 0x778ed),
((.up 120 [119, 116, 128]), 0x404778e9),
((.up 120 [119, 116, 56]), 0x778e9),
((.up 120 [119, 128, 56]), 0x808ef),
((.up 120 [119, 104, 56]), 0x778d1),
((.up 120 [118, 116, 56]), 0x768e9),
((.up 120 [118, 128, 56]), 0x808ed),
((.up 120 [116, 128, 56]), 0x808e9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 120 [116, 104, 56]), 0x748d1),
((.up 120 [116, 88, 56]), 0x748b1),
((.up 120 [128, 104, 56]), 0x808d1),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x800ee1d83a0680b0),
((.up 122 [124, 126, 106]), 0x1fa3e47a8d5),
((.up 122 [124, 126, 90]), 0x1fa3e47a8b5),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [124, 106, 58]), 0x1f23d46a875),
((.up 122 [126, 106, 90]), 0x1fa3d46a8b5),
((.up 122 [126, 106, 58]), 0x1fa3d46a875),
((.up 122 [106, 90, 58]), 0x1ea3545a875),
((.low 122 [121, 124, 126, 114, 90, 58]), 0x3f07c0f51e43905a074),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x1fe3e47b8b7),
((.up 123 [124, 127, 59]), 0x1fe3e47b877),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [124, 107, 59]), 0x1f23dc6b877),
((.up 123 [124, 91, 59]), 0x1f23dc5b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.up 123 [127, 91, 59]), 0x1fe3dc5b877),
((.up 123 [107, 91, 59]), 0x1ee35c5b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 123 [124, 121, 115, 107, 91, 59]), 0x3e07b8f21cc3585b076),
((.low 123 [124, 121, 127, 115, 91, 59]), 0x3f87c0f71e43985b076),
((.up 124 [123, 122, 128]), 0x2023e47b8f5),
((.up 124 [123, 122, 116]), 0x1f23dc7a8e9),
((.up 124 [123, 122, 92]), 0x1f23dc7a8b9),
((.up 124 [123, 122, 60]), 0x1f23dc7a879),
((.up 124 [123, 128, 60]), 0x2023e47b879),
((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [123, 92, 60]), 0x1f23dc5c879)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 124 [122, 128, 116]), 0x2023e47a8e9),
((.up 124 [122, 128, 60]), 0x2023e47a879),
((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [122, 92, 60]), 0x1f23d45c879),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x3e47b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 60]), 0x4007c8f61e83a06c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 127, 61]), 0x1fe3f47d87b),
((.up 125 [126, 109, 61]), 0x1fa3ec6d87b),
((.up 125 [127, 93, 61]), 0x1fe3ec5d87b),
((.low 125 [127, 121, 117, 109, 93, 61]), 0x3f87d8f21d43685d07a),
((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.up 127 [125, 123, 119]), 0x1fe3ec7b8ef),
((.up 127 [125, 123, 111]), 0x1fe3ec7b8df),
((.up 127 [125, 123, 95]), 0x1fe3ec7b8bf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.up 127 [125, 123, 63]), 0x1fe3ec7b87f),
((.up 127 [125, 119, 95]), 0x1fe3ec778bf),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 119, 63]), 0x1fe3dc7787f),
((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.up 128 [127, 126, 120]), 0x4047f8fd),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 120]), 0x4047f8f9),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 96]), 0x2023fc7c8c1),
((.up 128 [127, 120, 112]), 0x4047f8e1),
((.up 128 [127, 120, 96]), 0x4047f8c1),
((.up 128 [127, 112, 96]), 0x2023fc708c1),
((.up 128 [126, 124, 120]), 0x4047e8f9),
((.up 128 [126, 124, 96]), 0x2023f47c8c1),
((.up 128 [126, 120, 112]), 0x4047e8e1),
((.up 128 [126, 120, 96]), 0x4047e8c1),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [124, 120, 112]), 0x4047c8e1),
((.up 128 [124, 120, 96]), 0x4047c8c1),
((.up 128 [124, 112, 96]), 0x2023e4708c1),
((.up 128 [120, 112, 96]), 0x404708c1),
((.nth 9 47 55), 0x1c225430815),
((.nth 9 55 59), 0x1f22543c815),
((.nth 10 31 55), 0x18225c20817),
((.nth 10 42 59), 0x7c8d712e1e42b817),
((.nth 11 17 31), 0x608a513210412819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.nth 11 17 35), 0x648a513212412819),
((.nth 11 18 31), 0x608a713210413819),
((.nth 11 19 26), 0x5b8a91320dc14819),
((.nth 11 19 61), 0x7e8a91321f414819),
((.nth 11 21 35), 0x648ad13212416819),
((.nth 11 24 42), 0x6b8b313215c19819),
((.nth 11 25 35), 0x648b51321241a819),
((.nth 11 26 31), 0x608b71321041b819),
((.nth 11 26 42), 0x6b8b713215c1b819),
((.nth 11 26 47), 0x708b71321841b819),
((.nth 11 29 31), 0x608bd1321041e819),
((.nth 11 29 42), 0x6b8bd13215c1e819),
((.nth 11 29 59), 0x7c8bd1321e41e819),
((.nth 11 31 42), 0x6b8c113215c20819),
((.nth 11 31 47), 0x708c113218420819),
((.nth 11 31 55), 0x18226420819),
((.nth 11 31 59), 0x7c8c11321e420819),
((.nth 11 35 55), 0x19226424819),
((.nth 11 35 61), 0x7e8c91321f424819),
((.nth 11 37 59), 0x7c8cd1321e426819),
((.nth 11 38 59), 0x7c8cf1321e427819),
((.nth 11 42 46), 0x6f8d713217c2b819),
((.nth 11 42 47), 0x708d71321842b819),
((.nth 11 42 55), 0x1ae2642b819),
((.nth 11 42 59), 0x7c8d71321e42b819),
((.nth 11 46 59), 0x7c8df1321e42f819),
((.nth 11 47 55), 0x1c226430819),
((.nth 11 47 59), 0x7c8e11321e430819),
((.nth 11 47 62), 0x7f8e11321fc30819),
((.nth 11 53 59), 0x7c8ed1321e436819),
((.nth 11 55 59), 0x1f22643c819),
((.nth 17 47 55), 0x1c229430825)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.nth 18 31 55), 0x18229c20827),
((.nth 18 35 55), 0x19229c24827),
((.nth 19 31 55), 0x1822a420829),
((.nth 19 31 59), 0x7c8c11521e420829),
((.nth 19 42 59), 0x7c8d71521e42b829),
((.nth 24 31 55), 0x1822cc20833),
((.nth 25 31 55), 0x1822d420835),
((.nth 26 31 42), 0x6b8c116e15c20837),
((.nth 26 31 55), 0x1822dc20837),
((.nth 26 31 59), 0x7c8c116e1e420837),
((.nth 26 42 47), 0x708d716e1842b837),
((.nth 26 42 55), 0x1ae2dc2b837),
((.nth 26 42 59), 0x7c8d716e1e42b837),
((.nth 26 47 55), 0x1c22dc30837),
((.nth 26 47 59), 0x7c8e116e1e430837),
((.nth 29 31 55), 0x1822f42083d),
((.nth 29 47 55), 0x1c22f43083d),
((.nth 29 55 59), 0x1f22f43c83d),
((.nth 30 31 55), 0x1822fc2083f),
((.nth 30 47 55), 0x1c22fc3083f),
((.nth 30 55 59), 0x1f22fc3c83f),
((.nth 31 35 55), 0x19230424841),
((.nth 31 38 55), 0x19e30427841),
((.nth 31 42 55), 0x1ae3042b841),
((.nth 31 42 59), 0x7c8d71821e42b841),
((.nth 31 45 55), 0x1ba3042e841),
((.nth 31 46 55), 0x1be3042f841),
((.nth 31 47 55), 0x1c230430841),
((.nth 31 47 59), 0x7c8e11821e430841),
((.nth 31 54 55), 0x1de30437841),
((.nth 31 55 58), 0x1ee3043b841),
((.nth 31 55 59), 0x1f23043c841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.nth 31 55 60), 0x1f63043d841),
((.nth 35 37 47), 0x708cd19218426849),
((.nth 35 42 55), 0x1ae3242b849),
((.nth 35 47 55), 0x1c232430849),
((.nth 35 47 61), 0x7e8e11921f430849),
((.nth 35 47 62), 0x7f8e11921fc30849),
((.nth 35 55 59), 0x1f23243c849),
((.nth 35 55 62), 0x1fe3243f849),
((.nth 37 38 55), 0x19e3342784d),
((.nth 37 47 55), 0x1c23343084d),
((.nth 42 47 59), 0x7c8e11ae1e430857),
((.nth 42 59 60), 0x7d8f91ae1ec3c857),
((.nth 46 47 55), 0x1c237c3085f),
((.nth 47 54 55), 0x1de38437861),
((.nth 47 55 57), 0x1ea3843a861),
((.nth 47 55 58), 0x1ee3843b861),
((.nth 47 55 59), 0x1f23843c861),
((.nth 47 55 60), 0x1f63843d861),
((.nth 47 55 61), 0x1fa3843e861),
((.nth 55 59 60), 0x1f63e43d879),
((.nth 55 59 62), 0x1fe3e43f879),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x4c018),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 32 1), 0x5602c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0xd4),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 37 0 41 0), 0x3506604c),
((.pair 37 0 61 0), 0x1f83303e04c),
((.pair 38 0 62 0), 0x1fc3383f04e),
((.hole 5), 0x8304600c),
((.firstc false 2 5), 0x15f20d),
((.stayc false 3 1), 0x1692bf),
((.stayc false 4 1), 0x1732d3),
((.stayc false 5 1), 0x17d2e7),
((.stayc false 6 1), 0x1872fb),
((.hole 15), 0x88050020),
((.incc false 7 2 15), 0xc9187a21),
((.stayc false 8 2), 0x19c325),
((.stayc false 9 2), 0x1a6339),
((.stayc false 10 2), 0x1b034d),
((.hole 23), 0x8c058030),
((.incc false 11 3 23), 0xdd9b0a31),
((.stayc false 12 3), 0x1c5377),
((.hole 27), 0x8e05c038),
((.incc false 13 4 27), 0xe81c5a39),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 15 4), 0x1e43b5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.stayc false 16 4), 0x1ee3c9),
((.hole 34), 0x91863046),
((.incc false 17 5 34), 0xfc9eea47),
((.hole 36), 0x9286504a),
((.stayc false 18 5), 0x2033f3),
((.incc false 18 6 36), 0x1021f9a4b),
((.hole 39), 0x94068050),
((.incc false 19 6 39), 0x107203a51),
((.incc false 19 7 39), 0x107a04a51),
((.hole 40), 0x94869052),
((.stayc false 20 6), 0x21841d),
((.stayc false 20 7), 0x21941f),
((.incc false 20 7 40), 0x10ca0ea53),
((.hole 43), 0x9606c058),
((.incc false 21 7 43), 0x111a18a59),
((.incc false 21 8 43), 0x112219a59),
((.stayc false 22 7), 0x22d447),
((.stayc false 22 8), 0x22e449),
((.stayc false 23 7), 0x23745b),
((.stayc false 23 8), 0x23845d),
((.stayc false 24 7), 0x24146f),
((.stayc false 24 8), 0x242471),
((.stayc false 25 7), 0x24b483),
((.stayc false 25 8), 0x24c485),
((.hole 53), 0x9b07606c),
((.incc false 26 8 53), 0x12b24ba6d),
((.incc false 26 9 53), 0x12ba4ca6d),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.stayc false 28 8), 0x26a4c1),
((.stayc false 28 9), 0x26b4c3),
((.stayc false 29 8), 0x2744d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.stayc false 29 9), 0x2754d7),
((.hole 60), 0x9e87d07a),
((.stayc false 30 9), 0x27f4eb),
((.incc false 30 9 60), 0x13fa74a7b),
((.hole 63), 0x140100),
((.incc false 31 10 63), 0x14527fa81),
((.capc false), 0x515),
((.hole 1), 0x81042004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x81843006),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x8284500a),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 3), 0x2b5557),
((.hole 8), 0x84849012),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.hole 16), 0x88851022),
((.incc true 8 6 16), 0x1752dfa23),
((.incc true 8 7 16), 0x175ae0a23),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb),
((.stayc true 11 6), 0x3085fd)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.stayc true 11 7), 0x3095ff),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 6), 0x326639),
((.stayc true 14 7), 0x32763b),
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
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.stayc true 25 8), 0x396719),
((.incc true 25 9 50), 0x1cbb8ca67)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.hole 52), 0x9a87506a),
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
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9)))) ++ (((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ++ ((rows15 ++ rows16) ++ (rows17 ++ (rows18 ++ rows19))))) ++ ((((rows20 ++ rows21) ++ (rows22 ++ (rows23 ++ rows24))) ++ ((rows25 ++ rows26) ++ (rows27 ++ (rows28 ++ rows29)))) ++ (((rows30 ++ rows31) ++ (rows32 ++ (rows33 ++ rows34))) ++ ((rows35 ++ (rows36 ++ rows37)) ++ (rows38 ++ (rows39 ++ rows40))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9)))) ++ (((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ++ ((rows15 ++ rows16) ++ (rows17 ++ (rows18 ++ rows19))))) ((((rows20 ++ rows21) ++ (rows22 ++ (rows23 ++ rows24))) ++ ((rows25 ++ rows26) ++ (rows27 ++ (rows28 ++ rows29)))) ++ (((rows30 ++ rows31) ++ (rows32 ++ (rows33 ++ rows34))) ++ ((rows35 ++ (rows36 ++ rows37)) ++ (rows38 ++ (rows39 ++ rows40))))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9)))) (((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ++ ((rows15 ++ rows16) ++ (rows17 ++ (rows18 ++ rows19)))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ((rows5 ++ rows6) ++ (rows7 ++ (rows8 ++ rows9))) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ (rows3 ++ rows4)) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 (rows3 ++ rows4) rows2OK (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK))) (C6Projection.checkJoin cut (rows5 ++ rows6) (rows7 ++ (rows8 ++ rows9)) (C6Projection.checkJoin cut rows5 rows6 rows5OK rows6OK) (C6Projection.checkJoin cut rows7 (rows8 ++ rows9) rows7OK (C6Projection.checkJoin cut rows8 rows9 rows8OK rows9OK)))) (C6Projection.checkJoin cut ((rows10 ++ rows11) ++ (rows12 ++ (rows13 ++ rows14))) ((rows15 ++ rows16) ++ (rows17 ++ (rows18 ++ rows19))) (C6Projection.checkJoin cut (rows10 ++ rows11) (rows12 ++ (rows13 ++ rows14)) (C6Projection.checkJoin cut rows10 rows11 rows10OK rows11OK) (C6Projection.checkJoin cut rows12 (rows13 ++ rows14) rows12OK (C6Projection.checkJoin cut rows13 rows14 rows13OK rows14OK))) (C6Projection.checkJoin cut (rows15 ++ rows16) (rows17 ++ (rows18 ++ rows19)) (C6Projection.checkJoin cut rows15 rows16 rows15OK rows16OK) (C6Projection.checkJoin cut rows17 (rows18 ++ rows19) rows17OK (C6Projection.checkJoin cut rows18 rows19 rows18OK rows19OK))))) (C6Projection.checkJoin cut (((rows20 ++ rows21) ++ (rows22 ++ (rows23 ++ rows24))) ++ ((rows25 ++ rows26) ++ (rows27 ++ (rows28 ++ rows29)))) (((rows30 ++ rows31) ++ (rows32 ++ (rows33 ++ rows34))) ++ ((rows35 ++ (rows36 ++ rows37)) ++ (rows38 ++ (rows39 ++ rows40)))) (C6Projection.checkJoin cut ((rows20 ++ rows21) ++ (rows22 ++ (rows23 ++ rows24))) ((rows25 ++ rows26) ++ (rows27 ++ (rows28 ++ rows29))) (C6Projection.checkJoin cut (rows20 ++ rows21) (rows22 ++ (rows23 ++ rows24)) (C6Projection.checkJoin cut rows20 rows21 rows20OK rows21OK) (C6Projection.checkJoin cut rows22 (rows23 ++ rows24) rows22OK (C6Projection.checkJoin cut rows23 rows24 rows23OK rows24OK))) (C6Projection.checkJoin cut (rows25 ++ rows26) (rows27 ++ (rows28 ++ rows29)) (C6Projection.checkJoin cut rows25 rows26 rows25OK rows26OK) (C6Projection.checkJoin cut rows27 (rows28 ++ rows29) rows27OK (C6Projection.checkJoin cut rows28 rows29 rows28OK rows29OK)))) (C6Projection.checkJoin cut ((rows30 ++ rows31) ++ (rows32 ++ (rows33 ++ rows34))) ((rows35 ++ (rows36 ++ rows37)) ++ (rows38 ++ (rows39 ++ rows40))) (C6Projection.checkJoin cut (rows30 ++ rows31) (rows32 ++ (rows33 ++ rows34)) (C6Projection.checkJoin cut rows30 rows31 rows30OK rows31OK) (C6Projection.checkJoin cut rows32 (rows33 ++ rows34) rows32OK (C6Projection.checkJoin cut rows33 rows34 rows33OK rows34OK))) (C6Projection.checkJoin cut (rows35 ++ (rows36 ++ rows37)) (rows38 ++ (rows39 ++ rows40)) (C6Projection.checkJoin cut rows35 (rows36 ++ rows37) rows35OK (C6Projection.checkJoin cut rows36 rows37 rows36OK rows37OK)) (C6Projection.checkJoin cut rows38 (rows39 ++ rows40) rows38OK (C6Projection.checkJoin cut rows39 rows40 rows39OK rows40OK))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1.H1 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h120 h56 h64 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = false := Bool.eq_false_iff.mpr (fun e => h42 ((C6Projection.modelSeenZ z d' w' 42 (by decide)).mp e))
  have m120 : Higher.Six.model (C6Projection.ofZ z) d' w' 120 = true := (C6Projection.modelSeenZ z d' w' 120 (by decide)).mpr h120
  have m56 : Higher.Six.model (C6Projection.ofZ z) d' w' 56 = true := (C6Projection.modelSeenZ z d' w' 56 (by decide)).mpr h56
  have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = false := Bool.eq_false_iff.mpr (fun e => h64 ((C6Projection.modelSeenZ z d' w' 64 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0x2000000000008000000000000000100020000001000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x2000000000008000000000000000100020000001000000000000000000000 : Nat) = (2^84) ||| ((2^241) ||| ((2^113) ||| ((2^128) ||| ((2^195))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [m42,m120,m56,m64,m97]
