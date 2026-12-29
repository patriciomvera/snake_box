import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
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
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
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
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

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


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Replay.Sat f m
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

def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xd003410d24b5107b81ed2d2c1ea2b64ac72b2c673233c8cc18d063326c4658195c8ba272c65a19648bc22edc6e23403040c183070c6430d23448cb1ed07b01ebc1e307741dc20441da03e40ed03a07b71ecc7b2039c0e603907ac038826609c427f19e451a14641ba14701b506d01b2 else 0x8091054411c834338118045d0da04590d304550d0433dcbd72bdca37239c732838a0f3494a33286cacc3c80abe2af4ac12aecac32af0fc03edccfe2740cf93ee89d533ec9cf3d44cf823b8c1123b4c002ffc8ea2464bfe728475e2c3075f1f35ca02cb04e7137452e2d78b5c722dc6f) else (if page < 3 then 0x729c78c1e407dd1f4c7db1f653571bfd1ca1bf51c61bd11b046bc6fc46f11bb46b5ce67379cd372c9ca671d84f3140c4fa14f453c7375cd27295c7511f848843912164855cd172f9cb07291c8f71d11cb47103760de037b0df038d0e103be47310db435110b432110f0814204080d107 else 0x344d31254b4c3230bd1ee30c11f073d5cef73a5ce17359cb472a1c9471e4a934c98a952aa4aa22a6ca962b5cad02b4cad54cd94834bf948527753084c194104bf546f4ad13bd4a8d46426ed2b24abd3ba4edd2a2511096547a89634794962478895f47411cf25851de47751ce2095cdf)) else (if page < 6 then (if page < 5 then 0x3f25d06740dcfe73b1ce47365cc672ddcab71f0f783dccf6f3dc0f8751a96ee557163073f5ce37361caa71ecf073c28f113c3dc9f722965639b5418596541654bd62d3938e2e38ed3c938b53bf5910e434f1152773f1cf073a9ce2735dcc472d5ca97255c7a3524d5334153103450d04 else 0x61c99a861c07e61f858221f947e466287e0608181f1f8d98462445e317906131d4d8b81d3d91c62d992d646986a152454864b992c64ac546619586441f508153ed08342314fd423d503424d508584d6dd7421cff73b5ce57369cac7261c7d51e0f9c3e6cf973e50fc23f0cfc73f2148b) else (if page < 7 then 0x6b059fe6c79abe6c54f173c60f396738f403ce19d66a3cf3f6749a8d6bb59d13780dfd3784de56bb1ade64a4cc8337ccca334d9392f9cbc969e4ab22b80add652cadf672194565119ec651d9bf66f994267f194a65259c3670994322288b5222c89c224899f26518bd266d8bb20b482f else 0x66013a34e393964e3d392665999c665199a6d7d99366613686f81bdf6f413494d419606565b876571ba9657dbbd6e15ba74bad31964fd93e6e75b7649b127a49b52744891b9a4889b996e612086225b5843cd0f760d5a104189054414109d426909b687109e4271a1a3e94fa43f4cfd7))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x55edac46b29ac66f19c3a6b21bc77109b9470bdc37685d4f353914ed53a14e6688149268194946821bc07019453514547567d94716eb547667e147267cdbb051d19f56fd1bac6fcdbab7059bae6fc9421676943f6781b8f6775b8b6fc19df70119db6fb5bec70153f550019b86f91bf1 else 0x6d0dc296d15c546d19c55718d7b85ed9b36708dc526c997765dcd6eb6c956da5b496cf5b35b166c61c11710d6607025c0d70f5664702d64b5935af85931af76be5bf65949afe6fe9c355945afb6fe1c596b415fa57d95f45879622587561f6b516236f456286f596246f4962670fd568) else (if page < 11 then 0x1ce07361c7070b1c287081bc06e71b946e31b846e01b786dd1b4c6c81a1c653194064b1920647189c62514fd7ca71a1c675b71c5e582dc3e709dc227071c0e70093a74d55bca4bc9298484db806db90c66cf4fa93c6db013811ab36a20ab566ed9a6660462064a839e7429b3e6d09c28 else 0x7881df06f01b803c820c04a403b3a14e8239fce7939d8e7139b0e6b399ceb0396ce593634c8e2df0ead2c0c83f3a645793a5c43e53f12c547ed1ed46b908b4225087420908041f907b41c507041b906d41a8e403880d843604d002d909672558952253c9431f407451d107431cec739)) else (if page < 14 then (if page < 13 then 0x619985d61718596161823602980960198045f6d7e7362162f36192c24af92c1557cb6555755303870f8026d4e1b3854f4f35f8d5d2fcc68d2fc4cef2fb15633e244b33e204b02ca44ac2c9cd6612bcb213220b1f3228c7c2ca8b1c0420b19206944a277c4b412a00bd12904a102e01f4 else 0x6bc5aef6c71aad6b91b1f6aadae26555ad365519506a29ab86a25912649db2c6499a716489a6e6b5d9256b49a6c6ac99236ab9a6b6aa1aa760bda6d60b5a6a60b1a68681193364c99ae66b592f67ed9f164859ed67ad91f6371b226829a0267bd9e9606591d646d81561d987461ad869) else (if page < 15 then 0x4bf0a6b37358b229b4dd258258b13d75a5968f8b2e68e8dc90e54396333546d37b58b05a8d8b421e49ff230ca852a3d8f3538ca3957a0cd90d552936b95ae86b9dbe97171c586ed1bb37135c327119aaf6ac5ba46e8dc4970eda706945c4a70f1ba16e81c176e7d9f26bc99ee6c9d9f0 else (if page < 16 then 0x2eecefa182903f175504a531124c499494217a064157ed4b62e9c85765d95e217448bd3ddcde7609c46a11b90bc415d7752f408a11ba94c85818bb52ec05ea62d438c418578264a032422643082848a520c705e9387597a0d712dc0b3528e0e098f25b4144c3dad1c25f811da535d271 else 0x3324fbd6a7d3f369908ad5c34fb93491a5416b05ab63a0c645fa0cff32417eb698c7745dc88682fb860163518d669418300d844dc5db944e236cae931e0b3a11a445d055815301600530130052015004f0144059013804d270402404c4f4d3acceb2747dd1e49fd90b18506901e510be))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x38a08615b1d76f19f42a62a643594e69b4848dcf75393060069684e65768dcb22a05545350364182145f3d188a76bf4464170ce1743b84835fe0eea12055655d558ed639d81221945535d884c52a2885c6900dcc69717f7330d7115d04a14227971557d581b13dca5635849fa29f0a5f else 0x37ccd50f883a22798cd620c82d0136d3a54fe54de416867f22dc84a212d03c61341d75d79a154e4c5d91708888355084d06a105816e461521f88b15df0195303c88709843a503344955d3c23b29cc6a949605fe09515d81858bde410868156c8f6d538422e061cf93541d5f12b192e7) else (if page < 20 then 0x61e087b3d943095bfd23802456c00ca5a470cd8379299038023155ea5d708c459ed5ee2ab976304857793330d035e05aa25d800de0c501d001802bb63a4a2c5389a1201c930c174173749bc5d3036cdea5a988075d60a21226dab907800fb60382d40b483180f8438b28c83ce28bda4b else 0x63d02cc155455715586363d8c2ce6ad0ca715b4db61ae4bd10bf54d817746bb236123119d11c037d4df8591967c1a60b5857714685b308a51e4d23d33110154144b450b1c60f28e0394413474149411db1728897300527509bc69109f02ed0e903c64a0832e0cd18990fe8e293738880)) else (if page < 23 then (if page < 22 then 0x54c584e56602901aa05023a354da48e54c2198127d0331974633ca3748b53b913617853a24e66278cb2637c4e690be98eb47802f00f2d96a10604121044404102002b04e402c600524e043c9c65da93e75c491e4412032322b88a92c91459410485221b05152a8066152c82ee1be8b15 else 0x17785f22b245a61401ad83a291c817ac5f528d45f453702cf1230493624c4f60f2842e017046548fcdba36e539419d837f1c9014042a597e028887656512024e24a2947a55b60bedac2529189568e537f10780d052ad6a419b0f306740a4a29b09f61bdc2df67006d6032c0a119d4dcf) else (if page < 24 then 0x5fc075826c09c23ad0a3b023d6586704a3a5d201a42a8d1c339701fa034c0c203019f95f8d76604a0e8c02f970c5c2422c63205c463f94ba29d42bd33f52ec359074919a4480161d4b961440f7574d5cb33a98e43a04f794e543e00f90210638d80f10c0f844ac43d304093851331259 else (if page < 25 then 0x55c99fa06b4853020c39102fc062331989c08e418b063c14949440ca1704efc27ac2600e2922b1a314e01c01b006bfc7a96b30c101ded5a309c977a0a294ac0dc54a8060c79c0bc8291182ce4706481c463f13865d101ca1e1422a3eac3862a1946355cd0a724a173b3934f680cdc049 else 0x1d1c07006a84df60ac76513b840b5c857e56b68d6e6a90ad8001d8ff3c856495604c8b0a395882210a3d33008af17e061f24288f63718a6846c8a7d53351b821f15ab6249a1425cc0d504ec03142914be6438b11698990a57f92114840b40430850d202879b66e9a87609442b49095a5)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x16c47a8497822740318c908d4244090d71d40c424008f422529a583a49f0f66005cb7a17383df08a1a4a0234aca47049e25d0c5f614043cd52ec6b70a90f0202805c6025c24b08490bd0c7ca440918348043832037cc35b004984c13f527301e4dc3562567d603125c040c18d564c392 else 0x56a95f70d381bd16f51c70fb4a5b0ddc8590f5003c4fe833a33ac12c088cc8910813e82b8c26d52bd2dd089061101056860f6c3c55c7c42132512550884f1201bd59707a58ca14111f963444844ad957d0964258058801d08782196844222578c5e65a4c9f02a21460561c2bc5a30886) else (if page < 29 then 0x497548708f0a5a05c44d308dcf6228754dd502417e575c21d49a102a169424e531425c715cfcd40b4a5c5a4809a495dacf33b0faa0934172094460564902412ebc09e04109f85e1826300801b0102574614442af231c3f623255b456808604eacf1949a401e61b55b3626c3390cd58cd else 0x7ffa0107dd1fff7fedf797da9ee3806200d8069ff87ecdf7e7ff1ec87cc1ece7fc9fc27adde067679d967701d7477c1dc77705d727655e3b787dda876c1ddd7669eaa77e5d7175bddfd765dd777a61d897674c85026c33b2d05a0e5cd46ed00a04e45b58bb640d1acb08c0cdb2b003d1)) else (if page < 32 then (if page < 31 then 0x8a0e1bf88fa321873a1628c6e182899a18185ea2618a26157894a1ac8afe330891a35d85fe153879e251863215487a2189897619e8ca632c896a185861a1888a8626784920ed815e05e812605980ee06c818e024808a099844a046816e09682a204f81ee0067e89ee57dcdedd7d5200a else 0x8c163398ab231a885e2fc884e18b8bb21c18b9a1728a5a1c08536196875620b864a20c84ae28b865e18e8a3221486462dc870a1e58aca27f8cba17c8a022fd89821908b622348b4e2888a4e230874e372875a2ed876e2538da215e88be1fb87522b4887624187463718b2a2878a1a29d) else (if page < 33 then 0x9552539983a514977e58e95da51595f23e58fae4df8fe64758e564bf904e415916e4a391f23bb8eba445909e49c8e4e4d2928242190e64e68e7a3d08eb63978ea64b490124a7924a3d592463ec8f322f884e62158b8a1488a962168c4a1308a9a1ba85e629c8c02224884a23b8c522f9 else (if page < 34 then 0x99ca6819c1270d996664b9a5265b998272a9c3e6bf9b0276298fe63d98d26b4999e72d99c670399be715985271a9a4a7199d2a7319ce67119b4665299b25b89506531953a59995ca5c3962e53e957a548973e5fe975e5cb97425ce94da57b97da5fb96365e59582544981a60995425d8 else 0x9dd668e9a42654994e6119a3e6d89b4e6a69aba6ad9a366459b426cb9c5a6d7986a7259cc26299c4265c9d0e72b98ea6389b3a6c99dc26e39a866af9a166f69d8e6239a1a6379b2267b9c1667a9c766ba9b8266b9a3274e9b9a70a99f26409c7e71e9a566a59c3a69c9bd2698))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x350bf0450461940760ec03126c0771b205a00f1710261c50980200fe01a16a1061ba28319c10c27715b0f925612604410a1c01d104105c0641821191490911f41961c70880272120a027d27800e0fa0d31bd24523a04e04b03200500b100051 else (if page < 2 then 0x370931370142632890921c103e12f06205704f16003016c0660891c40c308a12114f0a501d0ab0db06f18103c13015d00603b00216901e04301f06c10e04206b07b0eb03428801c0bd03a02b2420e31df3710c600904d17a19f07016d007028 else 0x220030b921102d06a02914d02100a0e80ee28028c02c1e318825016b1b703602e1a100c1f80f00f223b07915e0c027b1911a315c20e27928720527628528a0d205f0ac0fb01b13d0f70190820860482640af26f1e22590740651f901004c09e)) else (if page < 4 then 0x1601301704014105e00106003d0490110fd00405b0591864d21eb0181ff0e21c21fc14b0d409626526d10d1a20ea19e28606d16806324e28d05227a0471f512c17d0240230780fc05416608001203802a26b20c0ff07502f8b900d03f0611bc else (if page < 5 then 0x9b0a60c11090cb10723f2001a725518e0720ce0de1450680aa07123d24006e1e107d27408d0850251c30500330561a026e0080971900671f20a90ca25b0d01ac1d705d1511be20401509d08f05810110425a1891761b015f15903905300004a else 0x1b32261d8)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x611ddee622f13a06cb3faac7e5291010707162aa976b126b297240088c64ad3692fd6e2e2c96cce50488b11ced7ebfe1e7c7f331ea821983186a8012d88f1e2097c06f35f175f301 else 0xa1d0e53432a50d46d11b0e98c85a1cd25c43324adbc582aaea87308d9bd081a6e1d582f84a3ea261b790d1e30c3a48686cf813640123398188c8102c01ec8b6b8f07a202d15838fc) else (if page < 3 then 0x1f50c9f43a1d0d7b43a1d0e8743a1d0e874344d0e8693334be3343a1cf8d143a1d0e860fa1a021d439fd0e862f8eb9a87433f1e42d4386d0e4f43a19acdc12a1a324d43a1a3686cd else 0x638b5e8d04902c474347d0e8743a1a9686a6a1ad2863929b8686b5a1d0e874325bae8743a1cca874332d0e8743a1d0e86e7052568716a1cce87439dc628743a192287433650e7aa1)) else (if page < 6 then (if page < 5 then 0xa1d0d2143a1d0e87433ed0e8743a1d0e86613b50e86d5a1d0e8743a18868743a1d0cd543a1d0e8743a1d0c3143a1d0e8743a1d0e8743a195dc626a187e79439d0aa870aa1d0e1601 else 0xa1d0da943a19168743a1c1e8743a1d0c6543a1d0c8470568acb8dda1b3a8743a1d0e867282a88c09d1250e0943a1d0e8743a1d0e254334d0d71437450c2f43a1d0e6343a1d0df743) else (if page < 7 then 0xa1c4412c0a18a687435650e8743a10d68706a1d0e8715a1d0e87439bd0e87434f3895320223828627a1d0e8743a1852863ba1d0d3f1ca1cd68743a1d0e10afa1bc28743a1864c743 else 0x7650e86e9a1d0d06a7a1d0dac15a1c6a8743a1d0e87437750e8743a1d0e87435821e55432550e8743a1d0e87408a50e8743a1d0c3b43a1d0e8743a1d0e874309d0c606d923a8f01e))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x9cd0e5b435201e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d068743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a18417943a1a7286c8a1d0e8743a1d0d3310a1d0e8738 else 0xa1d0c1d4350361360d12a628728a1d0e87434447dc83764d0e8743a1d0dca8a3dd0e8743a1d0e87438bc250d43a188a6d43a1d0e86aea1b6e8743a1d0e8743a1d0c1143a1932872c) else (if page < 11 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0db4b2a1a58f4514d37d2f431450e86b3 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743)) else (if page < 14 then (if page < 13 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0c9343a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743) else (if page < 15 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else (if page < 16 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743) else (if page < 20 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1bbe8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743)) else (if page < 23 then (if page < 22 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743) else (if page < 24 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else (if page < 25 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743) else (if page < 29 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743)) else (if page < 32 then (if page < 31 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743) else (if page < 33 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else (if page < 34 then 0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743 else 0x28743a1d0d8943a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4a015003801800a404c0240044a015006801800a404c0240044a015006801c00c00520240046901c80a404f4e029013801f380a404e007ce02f014809ef014809c00fc20a10308086040c2041010d08184082021c204101080468408202100ce1020808403384042019008c101080640238408202100ee101080740230404201d008e101080740338408202100fe1010807c0230404201f008e1010807c0330404201f00cc64223840b202100cc60130038010006402c014004460130058010006402c01400446013005801c006402c01400446013005801c008003201600446013005801c00800320140044c81640420199901c80840336407201900acc8084032015b202100c80565c0ae017003cb806402e007ae01900b801eb807c032017f806402e0079502a805400b5406a015002ea01d00a8016540aa01900aca80d4032015aa03500c805654032015002d500c805400ba806402a005d403a01900af4032015002c400a0030010004401c00c004440120050018004401c00c004440120050018008002200c00448814404201191010804401f44042011007cf017803c00f3c05e011007cf008803c00f7804401e007f804401e007,0xdbf0d5b0cf70c930c650c360c080bda0bad0b7e0b4f0b200af20ac30a950a670a390a0b09dd09af09810953092508f708c9089b0885085707f3078f072b06c706630634060505d705a8057a054b051c04ee04c0049404650437040a03db03ac037e034f032102f402c7029b023701d3016f0140011100e300b500870059002c0000) else (0x4f024811c00f9c09e049023d7027812408f4508ad1026812408b8a04902280172812408a005c502a812408b54092045002e281340920459a049022801728134092045aa04d024811682135a084be82129a0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101e00e0060020c104081040438208102080e704082039010c08104072021c102080f40430407a039010e0810407e0218203f01c80870417e04101fc081fc08203fbf03f80fc05ffc07e02f00fff01f80ec05f7e07f02080fff810407e01ffe04101f80be080fc05e01ffe04101f80ee080fc07602ff20390148066e4082039014c101c80a40337203901a80a7c80e406a029e406a02900cc101c80d403304072035014cd42533405a00f007003501900900293405a01d007803801a80c80493405a01d007803501900900296a07501a80565e1299702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede02f013803ebc07e02f013d780bc05602794846652111,0xcf30cc50c970c690c530c250bf60bc80b990b6b0b3c0b0e0ae00ab20a9c0a860a700a5a0a4409e0097c091808b40850082107f207c3079407650737070806da06ab067c064d061f05f105c2059405660538050a04dc04ae047f0451042203f403c70399036b035502f1028d022901fa01e40180011c00b8008a005b002c00160000)) else (if page < 3 then (0x2aa129aa03500b805802a8148088014aa03500e805c02c0154088014d503a815402bd40aa04500af502e815402b740b205500adb02b81540a7c40a2049008e881840a2049c20510248047881840a2049a204d02480478814409a049c205102681268813c092011e205102781270814409e049a204f02681269e14da785269e141a784be9e129a784469c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7813c08e00fbe04f023803e9a149a685069a129a68446980cc036014009a04a0220032980cc03601700a004d0220033340ba04d022e5813c09a04bd604f026812e92141a484d69212fa484a692119a48447881a40a2049c205902881269006802c01400920460220022900c802c01400920460220022900c803401400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a0049022002348164092009c90348144093a40b2049022d9028812408ba40b2049023d9024811c08b920c7024811f1c092047003e7024811c00f5c092047003e3813c092047,0xcae0c980c340bd00ba10b730b450b170ae90abb0a8c0a5e0a300a0209d409a60978094a091c08ee08d808c208ac08960880086a080607a2073e071006e206cc06b606a0068a062605c20593056405360520050a04f404de04c804b20484045603f2038e032a02c6026201fe01d001a101730145011700e900ba008b005d002f0000) else (0x3f81c40de02ffe071037813ff81c40de067e206902480a748194092029e206903281274819c092029e20690338126c2155b0853ec214db08526c2141b084bec2129b08466c2111b002000c205e02e01600a0020b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e10408184043c20610288087840c2059010f081840ba021c205f02e8146040fe06102fff02f815c09fbe07f030817ff81840be01fdf030817c09ffc0c205f027ff030817c0af840be057027fe83740fa05ddd03e817409bba07d02e8157e81740aa04ddd03e81840bbf40c205d00eee81840ba04dfa06102e8137740c205d02afd03081740ab840ba055026fd03081740b7b20590248067640f2059024f902c8124033b206102c812708164092019f206102c8126c8154092019f205902a8127081640aa049b20570248067c81640ae049c205902b8126c815c0aa049be057023805eaa149,0xc1a0bec0bbe0b900b620b340b060ad80aaa0a940a7e0a680a520a3c0a260a1009fa09e40980091c08b8085407f0078c072806f906ca069b066c063e060f05e105b205840555052704f904cb049c046d043e041003e103b303840356032702f902cb029d026e023f021101e201b401860158012a00fc00ce00a00072004400160000))) else (if page < 6 then (if page < 5 then (0x3f81ec0ee03fbe85e6fa171be8586fa14dbe8526fa141be84d6fa12fbe84a6fa111be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfa07b02e80f7e81ec0da05d8103f81f40f7fc0fa07b035ff03e81ec0e7790b0de4293790a0de425379088de010007903b01d00d005801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c5dc24f7708bc081fc0f2077bb03d80f007703901980ac036f703f81dc0afee07f03c81dff81e40ee057fe07903b819ff81e40ee073f503e81d406bf40ea05501afd03a819406bea07903a8157c81d40aa035f20750328157d40fa07903afd03c81d406bf40f207502afd03c81d40cb710b0dc429f710a6dc4293710a0dc426b71097dc42537108cdc42237004001c40dc06c03401400617007802000e206e0360140061fc0de04f017ff03781ac09fde07103780bf881bc09e02f,0xb520b240b0e0af80ae20acc0ab60aa00a8a0a740a5e0a4809e40980091c08b8088a085c082d07ff07d107bb07a5078f0779076306ff069b063705d305bd05a70578051404e504b60488045a042c03fd03cf03a103720344031602e702b9028b025d02470231021b020501ef01d901c301ad01970181011d00b9008b005d002e0000) else (0xd704c825c10fae09f04c825e7c132097043ea82d412a015b504a821402baa0b504a82175413209500ada826412a015d505a826412b32095042805754132095042da826412a0859d04c825402b6a09d04c8257401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208e046004344142091008e88284122089a10488234023a20a104882374412208d044e8828412208fd1048823c11b9e0af047821f3c12208f007d7824411e00fcf057824411f9e09f048823ebc13e091047c8823c10e00fcf048823c10f5e091047821e040e2061020c081f40c20418103e81c40c30207f0308106040fe071020c081fc0e20618103f81e40830207f03c8186040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf8586fe14dbf8526fe141bf84a6fe119bf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbf81bc0be03ffe07702f80fff81dc0de03ffe07b03780fff81ec0de05f,0xc980c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a930a640a350a0609b0095a090408ae087f0850082107f207c3079407650736070706d806a9067a064b061c05ed05be058f05600531050204d304a404750446041703e803b9038a0374035e03480332031c030602f002da0276021201ae014a00e600b8008a005c002e0000)) else (if page < 7 then (0x3fc1820bf057e082fc15e09fff06082fc177820bf05d82be020f906082e7001720b605a02a0130038f805c82d81680a804c00e3e417209901cfc82e4152099f906082e4073820b904c80e7e41820b904cfc83041720a9f905c82d4073f20b905a8267e41720b5054fc83041720b5c105c82d4133780b805a82c814809401a7a02f01700b50590290069e80bc05a82c814809401a7a02f01700b50520250069ea0bd05c82d7cc1760b5059f702f81600af055029811d7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805dde0bf057823fa01700b00548298148028e805c02c01520a404400a39c15e0a9053f0028413c09c04c0240041c20c1050808784142091010f08304142091e10508264043c20c1050826784142099048e08284132091e1060828413b820a104e82478414209d04ce0828413a099a104e8264123c20c1050827f8414209f048e0828413e091e1050827c133820a104f82668413e099048ec028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b20a104c80668413208900cec8284132089a104c825c0334209904b82275c12e08700beb826412e017,0xea60e770e480e190dea0dba0d640d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ab30a5d0a0709b10982095308fd08a7085107fb07a50776072006ca069b0645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702a1024b01f5019f0149011a00eb00bc008d005e002f0000) else (0x3d01b80d806a8348188094f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03601aa0c404a0153d41aa0c504afa83741aa095d906a831412bba0d906a8257741b20d5062ea834c18a095d906a834c12be60d5069814fcc1ae0d5069ed835c1aa0d38083c41c20d1f106882440a3e20e10688147c41c20d1048f88344192091f10708344193e20d10668247c41c20d1066f8834419e091f1070834419fe20d10678327c41a20cf066f703781a00cf065023809dde0cf047813fbc1be0cf047f7833c19608fef06f833c197de0cf065831fb01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c40460133ac19a0cb025f5836c19a0cbcf066832c097d60cf066832f6c19e0cd065f4832418a049d7067831c10fba0d506683175418a085022ea833418a045d5066831410b0006082f81780b80580282000c105f02f01700b00204001820be05e02c01400408003041780b80580280081010608284083820b905081070417a0a1020c041820bd050e082f4172041c105f8284083820bf05c8287f81800bf05d02d815c03efe06002fc1740b604f00fbfc17e0af01fff830417e03f,0xe5e0e080db20d5c0d060cb00c5a0c2b0bfc0bcd0b9e0b6f0b400b110ae20ab30a840a540a2509f609c709980969093a090b08dc08ad087e084f07f907ca079b076c073d070e06b80662060c05b605870558052904fa04cb049c046d043e040f03e003b1035a030302ac0255022501f601c7019701680139010a00b4005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x77833c15e06ff1077833c15ffe0f107782bfc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07582bfc41de0eb067c041f20f1074fc83c41d20c9f907883a41cbf20f1074839e000e106f03701b00d00504001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06c03401400608003841b80d806802800c1c20dd0688287841be0cf02ff0837c19e09fe106f835c0bfc20df06b827f841be0d7067f0837c1b60d7fc07003741b40cc04e0173f01ba0da06a033013805cfd06e83540bbfa0dd06a8277741aa0cd02efe83741aa0cdfd07083740bbfa0e106e8277841ba0cd02ef0837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0dd06d8357741b60d5066fe83841ba0dbe106e836c19bc20dd06d8357801b20d606a0320130058f906c8324133f20e106c8167e41c20d904cfc83841b20c9f906c8354133f20d906a8327e41c20d906afc83641ae099f907083641afb20d706a8267e41b20d706af083641ae0d5f907b83641afbc0d806b834818c09602b7b03781b00d706902580adee0d7069825fdc1be0d7069fc83d41b20d5,0xd730d440d150ce60cb70c880c590c2a0bfb0bcb0b9c0b6d0b3e0ae70a900a3a09e3098c0935090608d708a80879084a081b07ec07960740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f2039c036d033e030f02e002b102820253022401f501c601970168013900e3008d005e002f0000) else (0x10107e83c41830107e83c41c30107e83e41830107e83e41e30107f83e41830107f83e41e30107f83f41f30007f83e81ec0de05f01fa000ff07b03b81bc0be03f7f83dc1de0bfff07b83bc1bffe0fb07b83be000fd07d03d01d80dc05e4001fa0fa07a03b017807c8003f41e80ec06e02f00f9fc0fb07903a81b40ba03d7f83f41f60bb8003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03a01b00b803c4001f20f40740360170078f90748364173f20f507482e7e41ea0e906cfc83dc1ea0e9f907b835c0eff20f7073835ffc1f20f706bff83e41ee0e7f907b83cc0eff20f7079835fd41aa0b503afe83d416a075fd07a835416bf20f505a81d7e41ea0d505afc83d41ca0b5f907a83941abfa0f907a81d7f41f20f505afe83e41ea0d5fd07c83d41cbf20f507981d7e41ea0f305afc83d41e60d5fd07c83d41e70007883b81d80e806802c2000f107703b01d00b00384001e20ee07603401600708003c41d80e806802c00e10107882c40e30107883440e3e20e905881c7c41d20d1038f883a41a20b1f107683a40e3e20ed0748346020f107781c6020f10778347c41de0e9038f883bc1d20d1f107783b40e3e20ef07683a7f81de0ea073033815c06e,0xe210df10dc10d910d610d310d010cd10c7a0c230bf40bc50b960b3f0ae80a910a3b0a0c09b5095e090708b008810852082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903c2036b031402bd028d025d022e01ff01d001a101720142011200e300b4008500560000)) else (if page < 11 then (0xf106e82440e205d008f0835412206102a8047c419a0910388134023f20c904881e4092011f106482440e2049008f083241220610248047c418a0910388114023fa0c104881f4082011f106082440e2041008f0830412206102080477418209102e81040239e0c1048813c082011c90608244092041008e283041220450208047c417209103880e4023e20b504881c406a011c10538244082027008f8826412207100c8047841320910308064023920990488124032011c504c824408a019008e0826412204100c8047c412a091038805402396095048812c02a011cd064823c09a049007c02080ff83fbfa0fcfc81e3ea0f4f881c3d20e8f08383be0deee8373b20d8eb835baa054e9814ba20d0e7813b9a04ce5812b920c8e3831b8a044e083037e03edc80e36e0b6da80d35e0aed482a342020cc82632e096ca825322010c7823b120088003fc1fc0fd07e03e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888083c41c20c18083e41e20c18083e41e20e1,0xcac0c630c1a0bd10b880b3f0af60aad0a640a1b09d20989094008f708ae0865081c07d3078a074106f806af0666061d05d4058b0574055e05480532051c050604f004da04c404ae04980482046c04560440042a041403fe03e803d203bc03a60390037a0364034e03380322030c02f602e002ca02b4029e02880090006000300000) else (0x23805c00f3805c00f1c01e0079c01e0078a015002c3801e1400bc00bfc0b603f00dbf016c07c01b7c02d80f0036f005b01c006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db0c16c036b602180db0016c04001b5b02d006c034b605700d805d6c0a801b00a2d8146036b601b008ed813003600c5b024c06d6c09001b0042d8116036b601b002ff41e20e103e81c40c3fa0f106681f40e204df907883240f2071024f8838419207103081273c19a0c90278134093fa0f106081f40e2041f907883040f2071020fa83c41820750388107f41c20c103e8184083f20e106081e40c2041f107083040e2061020fe835418207d02a8107f41920c103e8124083f20c906081e4092041f106483040e2049020f083241820610248107341920c10268124083f20f105a81e40e2035fd06082d40fa04101af8838416607103080cfc41820b30388104067e20cd05781c409a02ff1060829c0e2041013f083241320610248067ec18209903d8104033e20c104c81c4082019e106082640c204100ce483041320490208067f418209503e810402bfa0f104881f40e2011f907882440f2071008fb83c41220770388047c41c20910388184023e20df04881c40be011,0xe3e0e1d0dfd0ddc0dbc0d9b0d860d710d610d320d030cd40ca50c760c470c180be90bba0b980b760b470b180ae90aba0a980a760a470a2509f609d409b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 14 then (if page < 13 then (0x4b823c10f8e089043d3822410f2e089043c7822410f8a095042e2822410b4a089042ca822410b1a089042e1028812408a04302121c10bec0e6033f6077039f503980cfe81b409bb40ca04de206d026fd03881b73811c04fd606be7033fd01e80d7e810407b0407a01d8203d01afa03b01ac101e80efd80ec067c4082031e2031014e2029008c101880a7880c405f880bc053da06dbd01eed006ed01efa00dda0259401be8097680c71006e2025da02bac04b5602bec05e02ba5012e501480969012801750148096f807c02fb605b9f00fc680366807401b3401a0059a011006f402200d8803400b1c04e007,0x75b0739071706f506d306b1068f066d064b0629060705be05a90588056705460525050404e304c204a1048c047704560435041403f303d303b203910370034f032f030e02ed02cd02b802a3028f027b026802540241022e021a020701f401e001cd01b801980183016201420122010100ec00d700c200a10080005f004000210000) else (0x6082f416b7a0bb05ae082f4177f60bb055fd82ec167f60bf05ddf82ec1577e0bb059f882c4123e20c1058e082c4123620a9048e082c4153e20b1057d882bc153d80bc05802a814808ced046f682f6f411bda0a5a5046de8297b41636208dbd058d88297b41575608dbd055d58297ac15e0abbb05782af9414a085e505a8296d414a085e50548296a414a085b505482977c17e09fdf04f823efc13e08fdf04f825efc13e0979f04b823efc14209fdd05e82777413a08ddd0508276f414209da104e82376817409e04e0248115b60bbdb04fdd827eec13b3e09dcd04682173412208d9d04882364411a085c704b821e9c12e087c7047821e9c11e087,0x7d707b507930771074f072d070b06e906c706a506830661063f061d05fb05d90590057b05660551053c0527051204fd04e804d304be04a90494047f046a04480426040403e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601e401c201790164014f013a0125011000ee00cc00aa00880066004400220000)) else (if page < 15 then (0x3f81ec0e006c035c19c0c604f02580fe056027d801c008003e81840aa0500248083d01aa0bc05c02d410a034c906102881240910450226c00e004001fc0c20570280124041e80b805a825011a0348003c41dc0e806801c3081520a20490244114089be03f010007f03e81bc0d805c01f80f3f41f20f507503981840a2f907a83a81cc0c205a828bc81e20e6072030817c0b605782a014402e0137903c41de0e406102bc145e80bc05c02d412808501a444190068030815c0a004f0248022900c803401840ae0500278124011dc0be057829811c02e8003f41e80ec07082f00f805df405c02d416409401a61028813209204882281130007e83e41d00d805c02d40f1920c2051026412408a044ec035c1700a004c824410e018a0020008203e01c00d4060020b0038010006102a814009a02000cd801c007f03c81840b00500278082c00e004001840bc0550280083f41c20dd05d027812408a8003841b60d806802800c14006001fc0fa04101f00c00410007883a01c20cd05801c3b81b40be05802bc14c09e04e024805d2805401a00700290130023701a00cd0650310099e60d3059fd83cc167ee0f3059fb83cc1a7f60f7079fb83d41e7fa0ed066f883b419bfa0f1076f883b41cbe20ed075f5832c157f60eb055fd83ac197de0eb065fd83bc1d7ee0ef073fa839414be40ea07303901840a2f3075f9839fec1b60cbdf06d832fec1ba0dbdd06d832ff417a09dfd05e82d6f416a09dfd06082f70417a09d,0x10fe10670ff60fa00f4a0ed90e900e460df00d720d1c0cc60c2f0bd90b830b120aa10a5809f409ab095508f1089b083807d4076306f2068e063805e1057d052604a90452040903e703c503a30381035f033d031b02f902d702b502930271024f022d020b01e901c701a5015c01470132011000ee00cc00aa00880066004400220000) else (if page < 16 then (0x7402e015208d04400a2f00f804001f40f206802a8124071e20c906102881400920488230114010f907883041780a004c81033c1840b0051028012409104602281100108003fc1820bc0578280081f20e106e03401920c10500183bc1d80d0067833411e08c0448214099de0ec068033c19a0c404782300996007002000c205c0280124082019f1064828012208c0440042800c0040010407803800c8046000f1074034017a070f907883841b80d805002440c1d00b805802a41100850146c03081700a205002641280920450210031c20cd05e028013a0948003e41e20cd06482c00e1a00b0050024411808700850010004101f00f00600290100066f80f907a835410007d0360170079e80bc05c02d415209401a7083541780a004e82165206c01e00c00540240065340d803c01800a804800ca603300b80500268128089f20f106082f01700a00207e83e81e80ec07082f00f9d00b80548298110028d806b830417009f04c82200314c06601b00b804d02481100230007e83841b00cd06482800c1f20f107703a01c20cf0387403081700af054828812408a04400a3a01700b0054829010e028d006782bc12208c0440043241840a905102481140899483200d0058028012408c008e106082f81780b80580102000fd07d03d01b807cde05f028013e0960474a015006801a80c00520190046c02d414009904b02200316809803a016007803801a809004001900a00238018008003081700b005002080f007003001050018008002080f80700208c02600c204902080e003201600478838414009104602200210006082e01600a001e80d7d01820b805a82c81480949402a00f206801a80c0052008ee06f033c194089043813b20120068030815409a0490180080022008df06e033c19a0c40588132900c8034015c0a00490220023841ba0d505d027812408af907b03d01e20d805c01e2f80fc04001f40f407402e5f01f808003e81e80d805501e5801c008003e81840bc0550280127081440970490228112084e406a032018a0c204201540930007083781b00cd0500183b01b80cf066831011804c,0x182317da176916ec1696160c15b5155214d5146513f4139e133a12f0128d123711ad1164110d10b710460fd50f7f0f360edf0e880e310ddb0d850d3c0cd90c750c110bbb0b3e0ae80a920a3c09d80982093808ef088b0835079e070706b0063f05e90592053c04d8048203f803a2033e02e80292023b01d70166011000ad00560000) else (0x3c419e0b005782a814c08e0177f02d815c04101ffd03b81d80eb06502ab6c1b00d706a833c18c09602b7e83d01d00e50620293601aa0c2051028013e099049024411e08a00c4001fe0fd07a035417409e04e024811407cee05e82bc14c07f02080fe800c0030810407c03c01c00c3fc1f20f707503901840a28003c41d00c905002441100700084001e20e806802c014009104401c0021f60da06082fc15e09c049022be01ea0e90730320150079014e2029012808c0440216fc0fe04001fc0ec05e027810405ffc0ee06002d81600af053027811c03e0177a839412808c0440217d01d80e807283101493405a01d007803801a80a4029fe0fd07a03b01b80bc03e6b832414009904a022010e018d380bc053da0d00500244110010fd07d83c41d20c9061028813c09c049022bf41f60e6072030814409e04e0248115fa0fb07303901b60c20517603141780b00550216500a803681a00700300148022520ae03700f806002f013003a000fd07d03b01aa0bc03e4001fa0f407603801a80cc05e02700f805c9a02d00fa05501c00d40480198a81c80d406603201080454907501e80dc06c03581280552907301d80dc068033811804d1103600f006002a01200325209c02e00f004001d00a003282086023009802c00e004001e52086023009802c00e004001efa084022009002800c00400169a084022009002800c004001622084022009002800c004001692084022009002800c0040016aa084022009002800c00400166a084022009002800c004001682084022009002800c0040016fe084022009002800c004001652084022009002800c004001632084022009002800c0040016e9169c14409e011007aaa022810800a0025540450218014006cc463905d00eb1c183c16c036c6c60d05b00db07174f061747941b80d5068033411804cdc05a828013a09904668033c15e0a004882300212805401a009203801a80a40235406a01f40e805802a8134092014a603300fa05b028013c09a044,0x16d61673163715ee158b154214ab142013ca13661310129f122111be115b111210a110170fce0f850f210ecb0e680e450dfc0d720cf50c9f0c560bf20b8e0b370aac0a4809f1098d092908d2086e080a07a6074206de067a061605b2054e04ea0486042203be0372033302f402c20290025e0246022e01d8018f013900d500640000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x2f80fc04001f40d806102a80d76018a0b8050026410a018ff07c83c41d00d806b82e00f10007e83d01d80db05e01f2000c105e02e016009903080840231004801400400110070022c00e003e81840bc0580280082500a803c812406a0300148023e41b80d506202d4132054cc60c2fc07603801a80d0066831013808c02e0132f80f907a82d410007d03601700790007c83a01b00d505c01f40ea035f106682801220880087903c41da0e6061028a5c0ae03f819c07c03001780a401dfe0f907883a01a00af0387c83d01780b504c8214069f20d806a82d41400990440063601a00c205c02c01440a004c824812208a00c0042000e106c03541a00cd0500182500a803400f40700290047883841840a204c824812208c0450043c41aa0cd06482300fa06102ee39061016808403ad806a830416a0a004c8220031b307982d78019808003e81840bc04f026811004000cf106482801220880428042f80fc04001f40f206c02e00f006baa0a404c8230110085022d3019807d030813c09a0440066a832416a0910440216f817807e03e010007f03e81e40e806c03400fc078038a603300d805c027813408800cfd07c83c41de0ec073039019c0c205e02d415c0a203e01ba000fd076035419a0bc05a81f3fc1b40c105f827012408ada06082fc15e09c049022bf41d80b505802a8118085d8050026412808f044021c031b00d005a8280132091044021c030010ff07e83e81f20ec05a81f30015c080037010407c03801800bc04c0200075801c008003081700b004f0107c836016a0a004c822010a018fd07d83bc1cc0e406102ec145fa0f905a826410a034f907903c41d40e9061028b1016a099048822010bdc0be05802bc11c08d0174001fa0f9076035417e0bc04f027012408a03e4001fa0f907a83bc1d80e606e03081780a203e70030010006102f01700a004101e00e0060020f906c035416a09904b0220031fe0fd07c83d01d80bc04f027012408a03e7e83e41e20e806802c00e1d80bc05a82c0154091042d3819c06e02f013c09a0460075302800cc06002000b8050026811008203801053019805c0280134088031fe06002000fe07602f013c0820380178082c00e004001840bc0580268083e01c008003f81e40d006102b8134070020,0x19e2197e192818c5186e17fd17a6174216de1688167015e61575150414bb1472140113ab135512f2124e11ea1193111610b3107410110fee0f640f0e0e9d0e470de30d9a0ce80c840bc60b620b0c0ab60a6009fd0980092a0893082f07cc0769072006ca0681062b059304fb046404010377032102cb026701cf017800ee008a0000) else (0xa403200f206802a8140092011002f702f817a0af04700baaa044012008a0278124060020008802aaa02280920110050026800c0040010406a0300148083b81da0be057823805dc00d806b83541840c005c028813809904a024812008a044008003110048013409203001000440112e05701fc09e03e01800bc04c00ef907983701ae0d50620153d81bc0d706a831812c0568003841b80d806782800c1fa0f106082f8140040fd07883041700990308084023ae0d505c02d414009904b0063d01b80d806a83081700a205002641280920450150031f20dc06a83081700b505102801320920450150031fa0f906082c01400990206783341600a0048822010f1804c016007002000c805000f0007e83b01c20d505a81f2000f907083701ae0d00678283e41e80e106e035418809402a68030815e0a2050024812208a0440043401600a0048822010a010f9070830413209604882200317008003c41dc0ec06802c010006e0360140061ec0de06c035c1840b8051028013209604902280ac0188802400a004901800bc02200c003c001820be05c02800810007e83d01b80a0048823811007c00870833c15e0a00488230021ae0c905c02d414009904380635c1920c205c02d41440a004c8248114018fd07c83d01d80dc06081f2900c803401840ae050024802000fb00a004c825811004101c80a7e41b00c104c825812208800c5540a4032011406802c014009e04d02480280115501140490148028013100480140092030010004400b4c06601f40d805b028013c09a00c8003f41f20e106a82ac0f95502900c804501a00b005002781340920110050022c00e004001f40c20580280134041dc0d105802bc1540a6043013c05c011e1068033c19a0bd05a82781380920460228099c20cd058028012208800855409402a011406801c00bc05200a0044001e20ec070833c15e070f106782bc1400910460043e41920c205e82e01520a20490228051fe0f906082e01600a004f8102000c105f02e01600610108046000f907883b01920910385f01f808003e81d00d805b01e4001c20de06a8340140060aa811004802280a004f018008002200a00458415009802c00e00600290120080032008003ff03f010007f03e81e80e806e02f017007d0007e83e81d80e006602ec0f80618003c41d80e706802c00e10007c83041560990200087b81bc0cf066831811c04e,0x1b381ac71a7e19fe19b2194e1905182d17c91758170216ac1655160c15a91546149513f1139b134512e1128a122611c3114610f0108d0ff50f440ed30e890e0b0db50d520cc80c720c010b9e0b3b0aa10a5509f10980092908820811079406fd06a7062705d0057a04fd049a043603df037b0324029701ff0175010400ad00560000)) else (if page < 20 then (0x6d030417e0af04e021f601700a004c825010e018be03e41ea0d504001f40d806102680f2a013006802c00d406002901000640280088003f41f20ec07303701960bc04381f3f01d80e006e83501a00cd062028411805c0264a410804d0248090028008002fe83e41e20e806c0354170078c005401f40e204902080e00520240100023c81e20ef072033c1840a2e006401840bc05c02c014009204602200800116106401600a004902301100116007001f40c20550280124082020a403200b0057028013c0920440045801c007d03881840aa0500100066000f107603ac1a00cf05801c3f41f20e106682d40f96007002000c2057028013c0400198003e41d00e106a82d41320788003c41d80e806782c00e1c00c0050827012008f0104001fa0fa07c83b016a07ca603300fa0610278134092005fd07c83b01b80d506081f2f81760b0057829811c02eb803c0100071036014009e02f8003f41f40f907083540f9f40ee07603ac1b60cd0557e83e41d80e106e02d40f94806401a00c20550280124022005a403200d0050024811007201900a802220090026812406002f008801ea010806802200e006002900a0030010005c0054024010006802801040700300148080022008e106f833c17409c049022a800c003e81840820380180083f41f20e106a8340140060fd07c830417c0b80580282a010806802200d406002900c8030010005fe070037c1b40ce04f018409f5e0a004c82441180870087f83f41f20ec07303901840b505101f3ac1a00cf066831011804cd006682c01400910438042900c8034016009a0490088017d01820b505482500690007c83d81b00d506082d40f16c09804b824811e08600b7e83e41d80e106e02f016a07ce006001f40c205802a81400820380180083541700a004c8258110018fa06082f81760b2057cb815c06e01f00c005e017003c6013005502480e0040019002e683241840b5051026412408a042c4012006102680c004001100444012004f02680c004001100446013005501c0080032016004554066024011406c02e015409a049018008002200aa403200d0055028012408c00888830010004101f00f0060020aa812e057022810c06e01f00c005e029007002a800c003e81e40820380180083e41ea0ea07303541840a2,0x1a1b19d2197c18fe187417f6175f16fb1698160e15b8152114bd144c13db136a130612bd124c11e81191113b10e41080102a0fd40f700f190ec30e6d0dfc0d7e0d1a0c900bec0b960b320adc0a8609fc0999094308c60870081a07b6076d070906b3065005c60570052704c3045f03ef038b032702c3021c01b8015400ba00560000) else (0xda06082f413c0920456402400d005802a81340920300100044011f20e106803081820b005102801320920488228030010f907083401840b505102801320920488228030010f906c03401840b5051028013209204882280300108003e41c20c105a82c0042019008df01f20f506a82000fa05c02680f33012007d02a813409203001000440110007883b01d00e106782c015f0007883b81d00be05802bc14c0700177403081700a9051028012409104500a0021aa0bc05c02d410a07501a5c010007103701a009a030008f4030416a0b005482200514806401a00b00550268124022008fd07883841b00cd05001838419e0c205802881400920488228110010b803c010007103701340600119402a00e204901c00c005202400cf6033c19a0c404601840ba0550266c02e01320940440104042011e6067032018e0c2044813c093f20d505e02d414809901a7c835416a0b204c80d3f41ea07903ac001f20e806a82d4132078a403200d006102c0124088029008d4029c144087014809ffc1fa0f107402bc0e1fa0dd0308177fc1f20f40740360170078e106a82e016a0a004c82200313506a01f40e805802a8134092014ec07483981c20dc06683201880a805281a009900077030417c0b805802bc14008e0177883a01c20c906082e01600a00380103f41c20c105c02c0140040c705b02b814e0a20136602400d805c02801340880300100044011e20e106683081440990490244114010a003000fa06102080f8060020a403200d006102a81340920088003e41820b50580280081f20e106082d4122061008f603841aa0cd0488214099d20d4064031418408402a81274015e091046022010e010f907083041320940440062800c0030810407c035014fe83841a00cd062023009910030812408203000880380180089402a00d004902080d40520118803401600a004602200a003001000440180088802400c204d02080c0022008aa808a0248064014009aa814105402280d005001c00a4040011006002bb01c20d5066831012204cc005402000d004101c00d40600290100022e20c005402000d004101c00c00520200046803341820a004882381115502500a804501a0082030014809003200abe03f00fa071030815406bf20d505e02e016a08501a70835c1840b805a82881400990490228110018,0x1a8c1a4319b91908186417c0174f16de166115fd157f14f5149f143b13e51374131e1294123011bf114f10ec108910330fea0fbb0f640ef30eaa0e610e320ddc0d790d080c710bf30b760b200ad70a4d09d0096c090808b1085b080507a2074c06f6069f064905d8057404dc0478042c0392033c02b2022701d1014400ed00970000))) else (if page < 23 then (if page < 22 then (0x4001f00f107603401900c505802a00e0068f10678334140091044021e000fd07883901b80d006102f01600a203e01c2200e105082640a00300088030011dc0d105802bc1540a604f021809e02e008d3819c07f037015c0a004f024803aaa039816c0ae054829c11408601b4001fa0f1070837819a0a00304001d80e106d834019a09904601800990007083781b80d004c8183c015c09004001c40a004f0178098040011ec070836c19e0cd04601332012007903401540a00490180080022005e106682d413a09904a7083681740a104c8248115c00c004001f40c205e02c015408203e0180083c01d80e006e033419009004482140a004cff07e83d01d80bc03081740ab2e05701fc06002f015009801dfb03f81f6d810c08401b7603701a00c405b0230098036f006002b810007f038814008202f0130082f80fc04001f40f407401e0097dc1e60b805a8250069bc0d0065031816c08e02700dbf019007d03c81a00aa04d0248104022008e106f835c17409c049022af00f804001fc0f2074034015c09310070828413204d02480c0022008b5009c049022810804d006802abf15541254b02d00e803c01c00545c0b403a00f00700151502d00e803c01c0057203501980c805a02100e804401e00e002bf81f40f6066032010804401e00e002a2809402a007003001500245812c05601b007802e0068a02500a803400e0054009aa0cd05a8264110085ec06e034019a0890428132500a803401240700300148016d482d806c01e8003f41f20d506682f00f9ec0de06b83241840a204c824811408402b4001fa0f407602fc17809e04e024811407c8003e41e80e805c02640c2059024ff83e41820b805782800812805a82640d003501800a4032008f906b830816a0a205002641240910450063e41aa0b50500264110018f906a82f016a09901a0096000fd07602f00f807903a81840bbfa0f106082f81600990206b83541840b805102641280920450220108018d706a82e0132094044021c0319e0cd0580244118088008003ec00fd070037410006102c014004110076037019e0cd02a814009804902280c0052020008fc83c41c20dc04c82440c129066032012006802e014009e04d024811006001100453019807d02a81340920119702b80dc03e01800bc04c025,0x1a1f1994193e18a6183517ab173a16c7166315e5158e150414ae142413db138512ee12641201119d117a114b10e8105e0ffa0fb10f4e0ec40e6e0dfd0d8c0d260d010cb70c6d0c230b9a0b1e0ac70a700a1909d0097a091608e4088d08030778070706b1064005b60560050a0499044303ac034902e6027501c3016d00bb00640000) else (0x3c419e0c205102801240910450220021e20e1050024411c0880087c835416a09904882200c2041010c001fa0f407003501980bc050027012208e04401f00c2010a703380dc06102b814009e0490077d03d81e80f306902cb581840b60510278138097049022810c036ce06601840a2049f106782bc12208c0440043c419a0b00488238110010e006002000fa06102a814009204101f00c00419a0c9058024411c0880084001e20e106c035c19e0a00304401e20e10610288132092045021409a0490180080022008a603300fa061028013408800ca603300fa055028013409200cd006782bc14009104602229c0ce02f016c0a004f026811801d5502980cc06102d4144099049024411406c02e014009a049006002aaa02d4132091045022009a049022802ac208402a8124048014006002000bc00cc04001b00c205c02c014009a0440100032000f1076037c1a00cf066831016008c0380133e41e60f106c02e016a09403c00d3e41e80f307883601700b504a01e0069e80e106c035419a0c904a0152000e106e03601a0099020808402348064015c0aa0500278124088008ce04f024011e0860278046aa032012008a03401540a004f02480c0040011005002000f8dc1b40c205d01fc0fa07b0217a02fc1780bb05c02d4148094a403200d00570280134092008002ec03081700a70510280132092045021c0310007e83c41c80e106683081780b005101f00e1c80d4066032018a0c2024fe83841b00d506202d4128054f806002000fa07903401600aa04101c00c0041700a004c825811007902c8126000f107703b01c20910386603200fa06802a81340920460088022000f107603a01c20cf057c001e20e106d036019e0ba04e026412408a0307883841a00cd04c824411c0888003c81e20ec07403901a00c2057828bd01c20d806a833416a08502a7f03e81ec0cc064021010407e02200e002b8019008003401840b805502480800220058003c41c20d806782e814009c04902280c1fe0fd07c83d81d00b805a81e38019808003881840aa04d02480800230007c83d81b00b805a81d40730007c83d81d00d505c02d4133f20f507002d816a08003e81b00a004901e00d80416007001fc0fa06102b8140092020c004001fc0fa07103401400820300178082980cc03881700aa04d024804680110060024010005002080f804001100470833416a09d04cfc83d41980b504001f40d80550268124078011c804801a00b005502801240600200088016900c8034015c0aa049023002000bc20d805a826412c0880208084023fa0d505c02d410a034,0x1d821d051caf1c3f1b801b0f1ac61a3c1a0019aa195418bd18671803174416e0167c162615b514da145a13e9135212ba124a11cd116a10f9108810320f710f0b0ea80e370dad0d150cbf0c5c0bc50b620b0b0a8e0a37099f093c08be085b07d2074806bd065a05dd0579051504710400037603120287024b01b4012a00b900490000)) else (if page < 24 then (0x3941aa099046022010b7106602d81680a204e024810e04901b006402969813801cba00a204f008803d8d016c036afc161048021c0a00490180083200d0058028013409202400a002000bac0b603f81e40efaa0cd06082741335f822009004381400920300107f83f41e80ec07303901840c105101f29011006401a00b005002480c0040011006001ec00e004001fc0f606f03081700a0020b0038010007f03081700ae050024e702d814409e04e022810c085024811c06d9c0b6024811c06c007c803401600aa05002480d4048011002e401a00b005502801240480140088017200d0058028012408802400a004400bfc0bf05d02d815c09ee7054829c1440920450213f41f40f907a03b01820bc03e6a02d013809504902100aa005e605b02b81520a7051027012408a04300da4010805502801240600240100050022005ff07e83341820ba04f027012408a03e7e83e41d80e606e03081820a204f027012408a03e5540a4044019009004501a00b005002480c00400110050023c41c20d8066830416a0a4051026412408c0457883841400910440214021f60ae055822a000f1070835419a0a004c8182c010007e83d01d80e005e02000c20580280134041c009004001fc0c2058028013c05e0200088022000c105e02e016007f01f80bfb81b60d7068033c19a08e0275f01f808003e81d00b8031f907083341820b504c824410e011e006601f40c20550268124082020008f0033010007d03081780b004f02681100190007883241820b804c824410e0490208042000e106a834019a0a004c81835c1aa0b80500264128088043ec02e016a0a004c82200aa015002ff83c41d80e806082bc0e1e20e806783341600af0385c010007f03e81c40d005001800bff41f60e6072037c1840bf051027012408af106a83341820b605a81f006d7c07083741aa08003e81d00d803cf406c03541a40cd04a0152aa044012008a028012408e03001000440155501c00cc048022810006c03081700b005002680c00400110055540a68228108044012005001800a0044001b40c105e02e015e0a004e0248115c20da06a82f01740a004f0248114085aa814e067024411e08a03701780a004f023002a980cc02e013c09a04401ec001fa0f407602f00c205d026d54048823c11404f007802b8019808003601840aa0500268124040005f406e036c1ae0d504c82500a9c00c005702000fe06e03081600a004f02080c005e0200077e83b01a00cf06682e813c09c049023011404c,0x1c7e1c351b9d1b781b391b141aae1a3119f519b9195318d6183e17c0174f16c5167c15ff1582150514bc1466140313a01316128c120f116b10aa10130fbd0f8e0f2a0e850dee0d8a0d270cd00c600be30b590ace0a6a0a070997094108eb087a07f0078d071c06c60639056b04eb046d03f0035602ff029b024201b8015500970000) else (if page < 25 then (0xbb05802bc14c08e03f81c40dffc0df06d035819c09ec005702000dc04101f00e006002f014808001c007d806a02e016809e04e026412c08a0440210031410420110052014008802000b48034015c0aa0500278134092008c8034015c0aa05002481100480140088016e208402200a402800c0040017c81e20eb07203081600af053028811c02ecf06682bc1400910445540a0822810805502480d402200a0044d419006802a814009203801800a4048008003d2019006802a8140092027004001f2012006802a814009e0490180044018008003fe83841a00cd04a821409990090034015c0aa05002480c0040011002f8838413209104402140217807c01fc0f20760340184092038a003000fe04101a80a40415502520c804501a00b0050027813409200a00452019006802c014409a0490230023c41c20d10270132200e1050826409a04901800a4023fa0f107083601aa0d00500182000f107083701b00a00288124023fc0f707903bc1ac0b6fe07b83c81cc0d605b6c035c1aa0a004c822010e01800ac001e20ee074038419a0b0b605a01040720299a02d00fa07901a80a40290007883b01d00bf05e02c01480a204602280e12904801400600110070030011fa0f907603841aa0c103e44012005002780bc02200c0044001c20dc06c035c1740a004e0248114060f806402000f207403401600aa05002681240700088003841b00d006682fc1740a004e0248114060a403200d00580278124022008003ea02d01380950420053f019008003e81a00c205802a813409203500880222009003081240820110060022bf03c41c20c2051026412408c0450042000fd07603841aa0bc03c81d406bc00c804001fc0d006102e01600a004f024802000f4808803200da06802c0140092030010004400f960bf05702ac14408a8003f41d80ea07303901b80d806a83081780a204a0153fc1fa0f907883a81cc0e406102f014407cb0832012006802c0140092020008801f501980b403a01700b0055028013c09a04401c00d4029550220090045014005e02000880280110006082fc1780b804f010007f6106401a00b005002481100116007001fc0fa06102c014009e020d406601f40c205dce05701fc0e206fc6a0da06102e80fe07d03d81980c8042bc03e010007d03c81a00c203500cff83f41d80e607203541840c105e02880f90007c83d81b00d505c01f40ea035be03f01f20d806a831012808003e81e80d806102a00f38019007d03081780b005002481180880200046402100d0057028012408802400a0030010005,0x1d301ccd1c841be01b491ae51a7419ea198618fc18b31833179b172a1693163d15b3155d14ec149513fb138a134e12dd127a120911c01177110710b01074101d0f850f210ecb0e670ddc0d380ca00c2f0be60b420ade0a5e09ed094908b1086807b6072c06ae05fd057d051904b50444040803cc034c02db025101e0012e00970000) else (0x1fa0f106082e014009103880465208402a8134048019006002000b5f822009002800c004000c003dc025c0ae04001c40dc06802800c005e0260077603341780b0055029010b0007e03e41d00d806a82e016808003e81b00b803c01c00d4048014ce04001fc0e206c03401840a004f02300c001d6407202d00e806c03300f00700150007e83d01cc0e4066830814409e04902280f99809c0480234109e40ba05b02d0167e40ba05b02cc065d40b305702ae84122061010d540050018009de0bf055822be417204101cfc83d40fa075f107781bfd01aa0c205f02f01700b505802bc12e094049022806802ea40440190090034013c09604902200c002200c0047f83e41e20e806c03081700b505802880f0070d706a83081700a2050026412408a0440063c01c008003f81c40d806102c013c060020ee067830817c0b505802bc14a09204500bb601ae0c205c02d41440a004c8244114018d006783081600a205002481220880086e03401840c10510274122010a003000f206102080f8060019bc03e010007903a01240520198003f41ee0f305c02d40f8034b0038010006102a8134092020b0038010006102f015409a049b003800fa071030817809a020e106b835419e0cd0500183a41980c8062821009a049f907083041320940438063c41d80e806782bc122070f1070828012208e0460223c41c20c105f02f01700a0d404e026012a08402a8066500a803400a404c011002c9814c06601b00b804e006a203100c805402601140094a06501a80b404c025810be41c20dc0680304132060e106a82d414009d0467202d01500a50448093e41e20e506a8310149fa0e1050027412808cfd07883a01a00c103875036819c0cb061012ba81b40cc0658308095cc0b6054029c10c026e4066032018a0840226702b813c08f043003b5816c09e04b821802da809c04c0254108014f806002e416c0a804c7c03001720b605a02a3f41c209d04c8216aa052019008503401540a004f02480a40150007883b01be0dc068033c19a0c405801c00990007883b01c20df067824411e070,0x17c9176616f5168f15f715a114c8143113c1132912ed12b112751246121711e511b611871158113610780fd30f3c0eb20e280d9e0d140c970c340bd00b6c0b080aa40a4009dc0986093008da0884082e07d80782072b06d4067d062605d00587053e04f504ac0463041a03d10388033f02f602ad0264021b01d20196010900710000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0x15f81f20f107403841400880380043601700a2050026411008700c00578419e0cd06082f413c09c04902280995502820a804801a007002901000440140088003841b00d006082e01600a004902280c0040fd07603841ba0b0057829013c092046022aaa05c4150090034014007002900880280115502e20a804c01a00b003801800a40400190050022aa04441500980340160070030014808003200a0044001fa0f407602fc1780a104e024811407c80037c1b40c105c02c01400920450102aa04a02300a804c01a00b004901c00c005202000c80280115502500a80340124070030014805c014008aa817105402400d005002480c005202000880280116007001f40f20610268124041d80dc06a834019a0ca042f583701a00cf06682300997c07e02000fa07a0308134079550220090026812406002f00880280093203401457e078833c19a0b0044021c021550220090045018409202f0100044015550220090045018409202f0100044014008f107683981ae0d506983081455f8220090027812405e0110040017c419a0910440184082021a7838010007d03081780aa050024f8030015c080038818409e04101f00bc04c020ff07e83e41cc0dc06102f014407cafc0cf06682a411c08800852419c07f037015c0a004f024803aaa032012008a034016009e04d02480c002200e0057e83c41c20d50680280132060b802000fe071034013c09a030008c400a004d018008002200e0045e01f007d03c81a00c205501c57e08802400a004f017802000b5f81e20cf057822010a010a804c01a00b003501800a40400190040016aa0464114084026811006a02400c802801155029a08a042011006a01900600280114c06601840b605002781340896809803e81600aa03801a80900400190047e038010007d03601840aa05002480d40415502f20a804c01a00b005502480e005202000c8028011f00a804001f40f206802a81240700300148090011f00a804001e40ec06802c01240700300148016a013006802c015406a0300148080032008f405e02d41640a404c80d3e015008003e81e40d005801a80c0052008aa80270078028009e20cd0578280122088043d381e20ef06701780a004f023003bf41aa0d0066831011804c88836017009904b022010804401a8090018008002fe83cc1d80e105a829012807c01a4001f20f107403601a00c205c02c01440780387e83e41d00e105a82640f1d80da05a82c015409e0490244114085ec070833c19a0af055827813809204501338019808003601840b80580280134092020002d202500c805401a00b005002480c0052024004001e000fd07883701a00c206082f01600a203e01c38019008003081600ae0550278134092008,0x1f0d1e9a1e2a1dad1d201c881bfe1b711aca1a231998191a185917cc172516c1166b161515b11531150f14a91429139c133912c6127011ff116810f8109f102e0f870f240eb30e4f0deb0d850d2c0ca20c150b950b310aa70a1d096908c5082e07a4074e06c40685062f05be056804c3045303bb036502e8025e01c70122008a0000) else (0x3e41e20ec068033c15e0910387e83e41e20ee06802c00e128054029c14408703400c00520240046802c012208e046022009e00f003e102bc1440a004c824812208c04502100215f81e20c2051028013209204502200c2051024d54067032010a06e03401780aa050027812405201100550018008003f81dc0be04101c0082520c802c01400920460220023e41aa0c104c824411008500c55406702c015c0a004f024411008502780bc02000aaa80e0066032011406102a814009e04d02480900400190060028010005f9079835c1aa0c604b015b8019008003401840aa04d02480800117d04001fc0fa071034014006002fafc55405402401140680280124060029013008002200a00357e2aa050415009004501a00c205002481040600290100044014008b0057829811c07f03881bc0575f8aa80e0064024011408003e81a00c205502801240600200056d83601ae0d5067822410e056f403c01d40e406a03301900a804201a008bf012008003e81e80d805c02800f00600110070030011e20e106c033c1820bd0500248114060ee06f034019e089043813abf15502920a804802280d00610280124082030014808002200a00457e07883341840a2050026412408a00855409483601aa0c8050026412c08a04402100d0061028013c09a0490120028010005fd07c83c41d00d505c02640f15501800a804502000da0680280104070030014808002200aaa80c00540228100068028010407803801800a4040011006002bfc1fa0f407883b01780a104f024811407cafc554070032012008a04001a00c205c02c0140092030010002a000ee06082f81700b0057829808002eec06e03541a00cd0428132aa0440120050018009c0400110050022f00fd07a835410007903401600711102a8124048019006002000bfa0f107083701a00c205e02c014407c0387702f81600af05500b8052027003fe83c41c20dd05802bc14809e0490230115de0ec070837c19c0cd06203041600a404e023c118086042813001df20e90348126000e106e83541820b8057828013c09c049022a9810007083601aa0d006602800fa04f02681100190007e03841a00cc050027c11e07d0300136000fd07883a01a00b0037d540b8832015006802c014009203801800a4014008aa8148094032015006802c014009203801800a40140089482180ae049013006401c008003d54023809c014004aa814905402280d005002481040520190088028011550190098034015409a04901c00c00400190088028011fa0e106082f81700b00505540b882a00d005001c00c00520200088028011f20f107603a01c20c905801c2c015e0a004f82441180880084001fe0fd07c83a81d00e606c035c1840a203c7001fc0fa07103081700a004f02480a40416007001fc0fa06102e014009e020f106a833419209103e81840bbf20f107403401920c206082881320780387c830017209904802000d005002080c00520200088023f41f20e806c035418209903c7c836018209904a0244110018,0x226221ff21a9212b20bb20311f971ee31e721e0e1dab1d041c1c1bc61b491ad81a17193c18d9180b17a8171e166d15f0159a14bf143f133012cd120c113e10b40fe60f680f120e920e210dbd0d330cc30c390b610b320a9a09f5096a0913086c07b807470708066105ad055704bd045a03f7035f02d502640201017700c600630000)) else (if page < 29 then (0x7e834019e0cd06202e813c09c0490228099c00df06781840bf5502900c803401600a004900b8054014008bc05001f00c004001fc0f206802f816008203801044015c0a804801fc0d003001780a4040011004001e520ae03700c005e02a013003abf15502520cc064024011406c034014009e04d02480c002200a0045f01f808003e81e80b804d01e5000fe07d02080f80700300104001f20f1070835c19e0a00307c83cc1bc0d806b835418c0569704a015c0a803f81a006002f0148044010007f907883a01c20cf05781c2aa032015008a034015409e04902080a40320110050022000ec070836c1b00d0066828011804c8003e41e20da06082e014009204782280810007c83c41c20cf06682e41600a004881c00c0010aa814806401a00aa050027812403200a0047c83841b80d50678304140060afc55408802400a004f024811c05e00a0047bc1e3820bf03f80fe000da06082f015e0a004e0248114040a003000fa07102080e00410007c83d81d40e807303841aa0c205101e23009803c815407002000c802000bd80e106783341780b0057829013c09c049023011404c8003c41dc0ec074038419e0b0b801fc0fa071034014006002f8003841820bc05c02c013c04001fd54054022810806802a81340700300148064014008ae05401b80d005001f00bc052020008802000f55019007f03e81a00c2055028013c0920200050022000f1074033c15e0910440042000f1074034019e0b00578236aa0584150098034016009203801800a40400190050023a01700a9047821c0515f82200f907803a01cc0e406f033c19a0c606103041780ae05502a4144092048823811408703c01c40a00300178080010005e006602000fa06c03081600a004d024808000be00e006f82000fe07103601840b005001800bc041f80f907a839c1a80b403ed540a403200d005802a814009e0490050022aa013c0920470050012e012e05702000e206e034014006002f014803800ff607f03d81980c8042011007803800aff07e83e41e20ef061030417e0a203e77833817e08f043003a9a0ae05400f807002f014809801c008b003800fe07d030815c0a002000cdf81fc08003f81f40dc06603201780ae04201f008803801900b802ac00e004001fc0c205c02b80800330007883a019a0910384001e40f1076039019e0cd058021c0e1b00b8050026412c08500c6d03581a80d302b8157fc17e0bb05c82d015009801c7e83e41ea0e606e034019e0cd061028811804caa814e06701fc0e2061028013c04e00a0026f02f813e099048821fc41dc0e806682440e1e20cd050024411c088e006401840ae055028013c09a04901000238019008003081700b0050027812408c0440100023681740a104c824812208a,0x1f4b1ec11e851df81d531cae1c4a1b6f1b0b1aa71a4319e0194818f2183e17c017351690160315a0151314fd14ce145013f9136e12fd124c11e811841113106c0fd50f2e0eca0e660db20d690bd80b410a9d0a4709ba096e08c9084c07cf07860708069705be054d05030485042f03e6038302ec025f021601cd018400fa00560000) else (0x2000ff07883ac1d00b00387f83f41f20e606a830814409d03e50018007103081040780380107f83e41e20ec07383040e10007f83e41e20e806c03541840b805802880f0070b003800fe06102c013c0920410105001f20f107403601ae0d5060026410007c03c01040700300148082bf15502820a804802280a004901c00c00520200050023601840b8051027c13209604a024812208afd07c83c41cc0dc06a827810a07c8003e41e20ec073834019e0b0fd07c83c41a00b004081bfe41e20e906783341840bb05c02d41620a204a00d2c00e003f81f40c205502801240410007c83c41d00d806b03401840b805b02d414407803857e048021c10804d02480c004802000a0044010005f906a82e0140099043808402bb00b8050026410e05500c005400b0007e83d01d80e006602d413209503e0173001720a804c80e7f41f20f5077039819e0cd06102c015e0a40510232e20e004001840b0057028013c0419809003e81840a004d02200c00400110045540b083200d005802a814009e0490050022aa03801980c804001b00d006102a814009a049010002b200d006102a8140092035012004400b5406a01d00c205502681240294c07883b40b805002681100195502900c804281a00aa04f026812405200a94813409203500c802000b5502900f907883a4114058027813409200a0045f01f808003e81e80b804d01adc00fe07d038813c092029a403200e2061024811005201900452019007103081600920440148023c419a0c7048821c0215009803401840b003501480640280110047a03b01d00e506a8216500a803881240700290120066c204d0248090028008002d402600f205802480c005202000c8050010005d4050826012a08402a8066aa0520190068030815409e04900500236014009904b022006a015002ff83e41e20e806782440e14d06402a00d00580280124070029004001e200f10708308144099049022810a04d02480a40400110045f01f808003e81d00b802bb403e815409a03801a8090032008002f00320100068030815c0a004f0248080011d20b6054029c10c0268003e41820be05a82c01410007e83bc1d80e606e030816a0a203e53019807102e0134088011aa809104682280140049702b80dc03e017809801d0007c83d81e80f106a83240f1d00e705c02c01520a204902281100288003fc1820bc04f82440810007883b81d00cf06682c2aa030012008a040014009e04101f00f00400110050023c419e0be057829813e02e8003841820bc05c02c0072021aa808f045004401e00a,0x1d261ccf1c5f1bfb1ba51b001a8f19b619021878180817a4174e16aa1639158714e0147d140d1382134612a2123111a7111a10660fe90f850f210e940e3d0da30d3f0ce80c770c060bbd0b330aea0a860a2f0998094208c2085f0809077e06bf066805eb0561051804c1044303ec03a0034902e50268021101ba010600b0004c0000))) else (if page < 32 then (if page < 31 then (0x2220e006c035c1aa0c005b022010e07f028013c09203601480822210006402d81600a805001a00a004001b00c0032008b0038016c07d02c014009a04101b0046bf82d806d2805b02d015007902480d80600290046602d809204501b0017f41e80ec06e02f016c07e03e00daaa03c81e20ef07203401800b604882200fa04101b00c004c020003e402a00d0058028012408c03501800a4033c00b605402600fe04f024810406c0290120080032007f107082d814009104401fc09204101f80d405202000c802800f6007002d80fe05002781240820360100066ec16c0a804802100fe068028012408203f0148082d413209504802100aa05002480c00480200088016fa10107c83c416c0a004401fc0fa050024810407e0300100062aa04401f20f106782d815e08f02480d80600200088022800fe06002d810004101f80f007002f8003c41d80e8070836019e0b6050018008203f9a03a01700b405802a411007401e00e006a014be03f010007f03e81d00c205bae04801fc0a004901800bc04c025008801eaa04a411405502480a40320110050016aa044012008a030812405e019008802ad8130097049023c02d5502f20a804801a00a00380148044014008a804201a008803501800a403200c002d540a4032015009004501a00c2055028012407002901000440155502900c8054024011406802c014009204701c00c00520200088028011c20c906102d41440a004c825812408a00c5540bc82a00d0058028012408803801800a4014008bc03e010207f03c81d00d005801c7a02f016a0990428104073fa0fb07303901c20d806102d414409c04c82481140880438062aa033016a09904a82280d805c02a814009a00c0050022aa044416a09904a82280aa04d00600280115501800a804802000d004101e00a404001900880280116006e835419a08003e81840b0050010520190079028012408802900ce783341840c10510264124091045021e000f906082d41320910204a015003501800a404c0190047c02a010007903a01a00b003801800a4048008ae05400f807003001780a404c00e0068022920c005402000d004101c00a4040008a404a01900a8034016009204401c00a4010007afc11004801840920410148032aa04a411408602b812405e02900c80380155006802a81240700300148064022008002d402100d005502480e006002900a00300100059482d00fa05501c00d40480198003841b00d006082f01700af050027012408a030554088024011406102780c00400110050022bf044012006102680c0040008d5064830416a09904882200311104c8184082019e004801f40f206102c0134060020008802340182099048822010a010fd07c83c41920b504c81e2000ff07883a01820b005782980e002eaa812805401a009204701c00c005200a0045801fa0f1074038016c0af04881c00c2058028010406c020a403200b00500278124088008003cc81040720198003fc1f20f4074035c132078,0x21ee212220701ff21fcd1f4f1f061e961dbb1d311c801bb51b2a1a8619e21916186217e4174c16b4165015c6154614c6147d13f0137312a511bd1133108c101b0fc50efa0e460db90d050c870c230ba60b4f0aeb0a5409ca094c08b4084e07c1073706a0063c0597050a04a404410404037a032402ce025001c30104009300640000) else (0x76037019a0c405b023009c04c01b7e83c41820b80500103801820b604c80d8051c20d905b02640f2036e1066830416c0a004c80d80216c0a004c814409a04901b78830816c0a20500264124091045013806c010aa80c805402400d005802a81340920380148044014008f107082d816a0a004c810006df00f1070833416c0a804c02000f206802c015409203801b00c0040008bc03e01e20e106682d816a08003c81a00b005502480e006d1005b02b815009003f81a006c0300148080022008003ec835416c07902601240820360107883701aa0d006402d815006802c014009804901c00d80600200047883701aa0c805b02a010e06802c014009804901c00d80600200040016aa050419009803401600a004901c008003200a0047883701aa0c805b02a012206802c014009804901c00d8060008a0035416c079030814409804902080d805202000c8042aa0504150098034016009203801800a40400190050022800f1068033c19a0b604882000e004101e00e005202000c8042d80f204101c80da800f106a83341820b605a81fc08203e01c00d8060020aa816106402600d0058028012407002000c802801155029011806402600d0058028012407002000c8054014008a0038419a0c005b02c0100079038010407003601800834016c0af050024411804e01b0042aa032015009803401600ae05002480e00600290100064014008be03f016c079030813406c0358803c41d00cd05b02c0120070030812406c0300100023f01c00c004001fc0fa066032018409a0490210104070030011008001a00a8003e41d00d505b0104072036014fc83c41c00cc05b02000fa06102c01240700360148082f810007c83a01ae0d505c02000fa07803601700797c0a403e41e20c105b026412208c04001f40b80580280134092036014804000ff20f1074038019e0c805b026012208003e81840b804901c00d8052020f107703a016c0910308144092036f907883a41c00b604802000b803601800800335502c20a804c016007003501800a40400190050023f41f60f407303681840bc05c02d414409e04e02481140349483f81f20f107503981c20c005b02b814206e01b00a40230007e83e41e80f107503601840b805a82880f807801a5001fc0c005b02b80f20360148082800fe06002d815c07901c00d80412808003e41e40f107603a01c80d406082fc1700b605a02c01500a104e02400d003601800a40232807c83c41d20c105f82d81500a103e01a006c0290044001fa0f907602fc1780b5050824811407c9403f41f20b6054026410a06802080d8011fa0f905c02d81600a002000dbc41a20cf06402d80fa06802c015406c0089403e41dc0ec06082d816808703800d805c02100c4001e20cf06682c015e070f905c02d814009901b00d4042015002db028406c021008dc41c20b60540280120068030014009203601800a404e0180088032500e106002d816809903400d80520088883e41e20e905b02440fe07c03080d8053a00cf058028013e0910460042c00e004001840b805802481040232805b02d015006802080d8052008fd07883981c80d506103041440a1049024411407cfd07c83d416c03601a5001fa0bd05b01c40c203601480828010007c835419a0b603e01c40c20360148082c00e006e034019a0b605802440fe058028013c06c020,0x25ff258f254624fd24b4245123fb236422b0224d216820a91ff71f871eaf1dca1d231c581ba61af21a2619ea1938189117d0171e16ae15e0157c14ca13d8136712b612111111102c0fbc0f250e7e0dc00d010c4f0bde0b6d0a39098708fc0871080e078406df0688060b05cf04f6047803ed038a031902a8020401bb014a00b20000)) else (if page < 33 then (0x55408c026011407902480e004001900a002a200cc05b014006c030010004401c008fd07883b81d00e106802c3601700b604c825811003601a805400bf20f105b02a406dc00c005b01f40f2050026812406c02901070030016c07d028013409203801b00c00400198003c41d00b605802600e0058028012407003601a80c0040019002cd01a80b605a01f407003601a80900331008003c41d80e805b02c012005001b00c0040008f907003641a80c805b026410006102781340920360047c83c41d80e807082440e15502300980450184092038010006402800a8003fc1e20e805b02c014c07001f80d805d5501a80cc05b02280e206101b009003200a0040016c20fe07c83dc1e608003f81b80bc03ef106082d813204c01b0043c419a0c105b026406c010f907883801980b603e81840b004902080e006c0290107c83c41d00b805b02640f006102f813c06df20d506082e016c08501b00d2f814e08003f01e40f107403981c80ce05b02c012007f03a01c00d805002300f006c02900880300100078003c41d80e805b026012207003080e006c0350100016800c005b01f40e20360148080033e20ed05b02400aa04901b00c0040011b604c01840b204901b74039816c0b005702a41100360140012000e106e03601a007f02f813fb01b80d006202d810a04c01b7e83841700b605800d8042019008d202300c805b026012006802a814006c0300100053f41f20f1074035c1aa0b803c55406402280d0058028013409203500c802800b1005b02b80a004f01b008002200c0045b02600b004d02480e006c0350100016d00e804401e00e006a02400a0030010005b604c825406c015002eb030816c0a204e025c12408f045021806dfc0ce06002d815c08002f014008c03c01c00d801dfa0b805b026410a07903a815406da80b6026812408a0368804001e20e805b01c00a0036018008002200e0047e83b01d00e505b029010a04d024811406d4807e83401900b604881a00b005002780d80115502220c804c01a00b005002480e004001900500233016c055024811406dfc0d8050026412c08804202000fe07a03b01b80bc04401a8090018008002f8838416c099044021406c010f107083441800b6040018409203c01c00db200d0058028013409203500c802000be20cf05b02200c204101b0087c419e0b6050022006c010f606f035c18c0b604b01580a8036aa812e05701b807c030017805c014004c105b02840c2036010c6016c09802c00e006c02000b0022900d606402d80d0061028012406c008003d241e20e0066830416c09803f81e40c2055028012406c020f1070030416c09903f81e40c205502480da900ec07003401900b604c824411808003c81840aa04c02480d8052020008d801e20e005b028013208003f81840aa04901b00436419a0c105b028013207d03c81a009804001b00475816c07f030817c06dd80dc06a833416c08c027013008a036,0x215320c620481ff21f751f391eaf1e181d3f1cc11c1c1b6b1b151a8819fd195618d81882182c177b16f1168e1540148e141d13a0135712da1276121311a310fe109b10010f830f060e7c0e330da90d050c950c4c0ba70b1d0a8509de099508a3084007b6073906d6068006100590054704d6044b038c0302020f016a00c6007d0000) else (if page < 34 then (0xa603e41c20d806a83401980bc05b02a01480a004a02440c0050026812408803801b00d00480200067083541920b6054028012206802480d80600108003e416c0b50580280080036d506482d80aa04901b6002a010006802080d40600290100022aa033011408403601700aa050026811006a00a0045b02700fe07d03d810406c021008d841800a804001a008203801800a4040008f805402000f206802c015406a0300148022000f907883a01c20d506802d80f807001b7883501920c105b01a4092036f906a03301820b905b01f40b8058028011006c019f1064830416c069030815409e04901b0067e41e20d5064830416a0789403e41e20d006402d8122061027812407003600c801e500f1068032016c098048818409e04901c00d803200794032015009803401600a004902300e005202000c802000f28078834016c061028013c0920360108066aa04001e20e8068030414009104501c009e040008002b5016c07d03c81d406d1005b02400c205001b00a403200cf1070830416c0b504c810006dfc0fa07b0330134092045021008803c01c0054001e20bc05b02d40c205d02680daaa033011407d02a814009a02900c8028010005f106882d80f206102680da220b605402600f206802c00d8040011f1070034416c09103c818409a0368003f41d80d505a81840ba04df105b02a406d0007f83681820b805802701320920450103fc1820ba05b027813809204501f0098036b4e16007002d813c08003f81840b005001d00d8041f80e004802000fa07403081700b00500180080022008aa809904a822806a0150057a02f01700b6052025006c0348883c41c00d006682d811808003e81a00b0050026012406c02000c8022aa04001fa0f807603801900bc04c02000f807903401840a004901c008003200a00470030416c04901b0027f01c00cc05e02e016c08003c81240820360107082d81420360108063f01f00dd05b02000d806802a8124082036b4e0bb05b016806c01ecc06401b00d005c02c01340920440088022000e106802e016c0b0044010006c010f107083441900b603e81a00b005502680d80110107c03c41c20b603401600aa04d01b4001e40f107303901c20c20578288122070f107303901aa0c105b027813807c01b4001e20b605802bc0e004e02600da000f106682d81600af038013806de20dc06a834016c08502600da200d00580280122088042814006002000600238416c0a101b0084033c20dc06c035c1aa0d0062028012e0940300153c41c20dc06c035c19e0a00305a705b01fc0fa07b01b007a000e106b83541820bc05802bc14009204502140c0040e106682d81600a004380d80211008003c41d00b605802400e204901b00800110007883a01c20cd05f82f01600a40450217bc1d80bf05e02c014808c04555409702b811408603700f805e029007002bc41c20d505b02d40f8036,0x20d01f8f1ef81e941e4b1dce1d271cb71c2c1ba21b171ab41a1019861930187e17cc170d168215ce1585151414b1141b13aa131012ba123c11cc1168113910ae10240f7d0ecc0e730e100d2a0c1b0bd20b3b0af20a680a1c09920914087d07ff077406f70686061505b2051a04d1043a03d7037e02cc026901d1014600e300560000) else (0x5002200fe07c83c41d00cf05b02c00fa070030814009804101b00c0040008b604881c00d204d02480f006c020008d8016c070034812406c020008c401e20b6058814006c020008802220100074033c16c07803801840a004001b00d004001100455407c83541820b805b022806c0340050012d80e0069027812406c020008d802000f9076038019a0b605a81780b005001b0082c00ff078835c1700b605a81a40a004902080d80416007002f416c0b502c014009a036008ff03c41de0d806682e016c0af04a023011007801b00d0031f20f406a83341840be05c02d41600af051026412409104500d005c018b6034812406c0350100046aa058419807d030813c09a049018008002200a00467830416c09103801a40b004901c00d8041f20f1070033016c07f03e81840b004901c00d8052020f907603541820b6030817409a036b003e41d80e607003341820b604f02700bc05802800d8041fe0e806a82e016c09904b022010808003e81e00d805c02200f006c0350120030010005f907603541820b603e01840ba0368003e41aa0cd06082d80f8036a6033016c07d030813c092036002f082d80d204901b46016c09802a812407003601a80800110007c83bc1d80e106a834019e0cd0460180099fa0f9074034016c0b003800da900b6052023011005002480d806a01900b805400f6c09104780d801e007fe078030016c08003881b00a004101e00d806002f0105a706d02d813c09c04902280b403600f7c83d41cc0cd06102f016a0b0057829014408cf907402d816a0b004380d8051f20f107082d81620a004381f40aa04f02480d8023fa0f9074038416c0b503c00d8031f20e807082d814008703800d80214006002fc10007f02080f00700308003e41d00e106a830416a078b605a02100fa055024810406c0290088017b41a00b0050024410e010f9074038416c07001b004401e007f107082d811804101b008403b4e07c83c41de0e1068033816c0af05001fc0a004902300d801df20f105e02d816a0a002000da5c10007882f016c0ae05001fc0dc036013003a000e106c034016c0a0030017c09e036f907882d814003901b0066d81520a701b009e680b403501980c805a02100fc07803801a809004401e00e0050015980b604801f40aa04901b00c0040011f907a03841aa0c405d02781280920450153a01840b805482901440920488228051fa0e105b02440aa04902280da9c0e106f833816c06e027813408c0360075540888228108044012005001800a00470837416c05d02a00db841be0b602f813c06df20f105e02d814006101b0084023e20e106a832416c0a004881a0092036008db01e40d204901b7c82d806c031008f083541920b605802a0140091034012406c0309483841aa0c905b02c01500a004c024409c04901b00d0060011,0x20071f141e971e331dc21d031c761c131b6e1ac91a4b198d18a8185217ab1721167016001541142813b8135412e312a712291191112e108910400f8f0f0f0e780e150d710d010c910c200bbc0b320adc0a6c0a09093d08da084207c4076e0732065905dc055204d5047203e70367031e02d5026501db019f016300cc0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2238 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (10102+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 10102 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 10102 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 10102 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 10102 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 10102 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 10102 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 10102 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 10102 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 10102 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 10102 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 10102 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 10102 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 10102 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 10102 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 10102 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 10102 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 10102 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 10102 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 10102 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 10102 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 10102 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 10102 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 10102 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 10102 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 10102 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 10102 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 10102 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 10102 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 10102 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 10102 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 10102 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 10102 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 10102 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 10102 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 62, refAt (2176+i.val) < 10102 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2238) : refAt (i) < 10102 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_17 : i < 1088
  · by_cases hp0_8 : i < 512
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases hp8_12 : i < 768
      · by_cases hp8_10 : i < 640
        · by_cases hp8_9 : i < 576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases hp12_14 : i < 896
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases hp15_16 : i < 1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases hp17_26 : i < 1664
    · by_cases hp17_21 : i < 1344
      · by_cases hp17_19 : i < 1216
        · by_cases hp17_18 : i < 1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases hp26_30 : i < 1920
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10102, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2238) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10102, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2238
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d100e9827740c26061d00d580fa6157a0ab281c7c179c1c6605de8106c172c1ef20ac102e2817440b8e05dd02f682f34181210628104c172c0b8e065d032d84302017b008d02e4817640dd6114f02f38441c0bd60dad02e88172c0b8e05dd02f7802f40a0604fb02f4817b403f2065b02e983fec07e60771088b81ef40b9a038f01958404c1d1a07c7036281ae4223e0bd1051a838dc041100bd82f7802340b9205d903758453c0bce110702f5836b40ba205cb02e38177407d2031f019580cbc202605cd00ca811fc03f2012501588174c0ee2111703de83a340f8e06d9036a81b140d7205d5088f82f44146a039b031e802f403fe0e3701048188c0cb6008f02f682f2c03ca0a8a8104c07e40ba6110702f5836b4011a05c903758171c0b9605dd02e881dc414ca05d708258006c0baa01ff031e841dc229e05e7015880494032a10b307bc8082419a20e31010682ff41c6a05e0823fc1764011a05c90197817340656031f03758453c0bce110702f5836b40bd20e19023f80e6c0f6e02a9037341ede229e05e70883817ac1b5a008d02e4817a41c3205df00b1843140ba6019502e58171c0bda072b044c82a8c1f4a09d902f1812cc0bae05e100108039c0342072f80508306a0dcf114f02f38177c02c610c502e9802340b92032f02e680654202610b30883817ac0b960f790560817140b8e066100d383f041a0e01d100508338c103201e100f4807ac04f205d7035d8280c0bc610eb05b08039c0c62011f0474817fc06aa06e380128011a08ff10c502e98453c0bce008d02e480cbc0b9a019508098441c0bd606ff03818175c0bda00a108ae40fa60bde008d02e4817640dd6114f02f38441c0bd60dad02e28176c0b9e0fa1051580e5c128a05ed02eb81b740db606fb072a80aa407d205cd00ca80fcc03f201f300fb802840bd204a104ec8386419b605e105b88177c1f8201bb00d38016400a201db055b810260542028e81f9c17240ba205cb02e38177414d605d281f4c02340b9206eb08a78441c0bd60dad02e88172c0b8e05dd07fd81d6403f202e102f4812840307034500a9c1abc17b1008d88a78179c220e05eb06d6817140bb605cf00b58060c1f2e006900318015400ba05d902e680da41ff601f900f9807dc0bd2110b028181bb41ffa06dd036d81bfc0df604a104a2817b413b205d7066d8178420b2008d02f783954156e02a9014780a840f1205e3020d8135c11ce0383048440236229e05e700c1801a40bb2006302e683fec03f205e90883817ac1b5a06ed028183e5c221606dd04ec8178409420cdb002e81c0417f6036904a28015402d6110502ed8173c0ba205cb02e3817742186037f01c08245c09da061102ea8206c09b20007040781054102605e5046782ddc0c3a0153004640e0e0bd204a102e6817ac0ba205dd00d1806b4034e05e302ef8129c096a0401077b81d9c09b20bd9038d81aac0e2e0315038f80d0607e603b680c1c453c0bce016b0883817ac220a05c502e583de4158205c704bc836b40ba205dd08b18175c22de01f902e9835640d6a036102e68445c032a018302ec81bfc0dce113d053282b5c0cde0a0303ea8178c096204bb02f680cfe056e02f580d1842f20307114f02f38458c22de01f906ac81734032a05dd02e38172c0ba2110702f5836b40ba605d7035a80d84222e107700b5844141ef20ac102e280aec030605e104bd8083403be07ed01a183da413ba038302f7817940baa04c904e682c740407065b02f64060e22de114f02f380aec22c601f906ac81734032a110702f58175c0ba60361083b805ac220a0dad02e88172c0b8e05dd019f8083403be07ed01a180e0c0baa047f03ea8060c0bbe0b1b07bd82974035205e302f6807fc05ea05ef03358215c0da6113c80c1c441c0bd60dad08a78179c02d6116302eb845bc03f20d5902e680654067e01df015d81fb408fe034301c181754041a05d3083b8441403060f7b052e806a40bda01ff039783dca0307110702f58458c0bae116f00fc8174c06c2114f02f3805ac1ab205cd019f8077c06860dad00ca80aec0fda047f03ea80e0c0baa01d3073e8049c009a05dd02e38172c0ba206b5088b841dc220a05c507bc82b0412f20341033582064227a0e37000f81b4c0da206e700238080c0f8e07b7033e819e4030605e304f182f3c0bda062f031582b7422850183822281e04074203e901f78047c0306040902f24080e0b8a05c702e583de415820819030181754041a10770882825e40ba205dd088f82f5c146a0aeb0569824040bde02030104818bc0cb60db702f68178c08860d4681a0c175c0ba60361035a81a3c0cde0a03033a80d040bc606d3052c411fe0bba05c702e5817440ba606b501b08445c20ee06cf048c845a4227a0341023f82b5a070705dd02e38172c0ba205d302eb81ad406c21117083b81b8c0f7a113d03db82b5c0cde07d508b4811fa068705e7025c812c40bc609e302f640cfe22de114f02f380aec0bba05c702e581744220e05eb06d6807e40ba6116302eb81ad406c2111706ac8173420ee016b0882817141ef20ac104bc8306412e20c2d0497817540bbe060d040c81b8c0f7a034303db819bc067e038303f6811fc227e07d4823fc177c0bce06dd038382b7c035a05ec81c1c17740ba2110702f58458c0bae116f00fc8174c0b960f7905608453c0bce016b02e28171c1b5a06b501b08445c12f20c1902ea8441412e205df061681834125e081903de819bc0dc60343019f8269411ea0e810318818d405761077010f8079c0412047f058683b5c0faa097d005b80e0c0bdd0ed788a78441c0bd605d102ee83b5c22e70b1502f6426960dc606b504d281bfc227d116f88b18453c0bce016b0883817ac220a05c502e583de4158205c704bc836b40bd2116f02f0845dc03be117508b9845e41f8e097102ef445ce0bd205eb02ec8140c22e511798883817ac1b5a05c502e583de4158205c704bc8453c0bce016b02f4845dc03be117508b781784079e114902f683a9c03ce11050328845e422f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d9004681724065e05cd00ca8404c0656031f0883817ac017a04f70375842cc1b5a0f7902e2817440b9605c702ee807e4024a05d3083b81dc4222e07bd074681f1c14ca06d9036a8186c0d7205d508258447c17a205d701cd818f40be2001b071b81a14182e037b045a818440412020d015b80e3c1a8a05e1010082734041e0213010f8011c011e) (ReplayFast.packedGroup 1 0x40301950883817ac1b5a05d102ee821b40e2e04db0253812ac095205e302eb8008401ce072e8047c453c0bce))))
def a0 : List (Nat × Nat) := [(70,0xb6034812406c011), (71,0x5c02d81420710348124080036), (94,0x3f81700b60348124080036), (169,0x1fc0bf05d02d815c08f), (193,0x1fc0ef05f82e816c08f), (256,0x2000ff07503981c80cc05c02d80d206102e014009e04d02480d8052019), (257,0xfc05b01c40da036), (260,0xff06082e816c09e04e01c40da036), (378,0x1f80e004802000fa07403081600aa0500180080022008), (415,0x1f80e004801f40e807103081600aa0500180080022008), (416,0xf507603701aa0cd065025411804c), (417,0x5801f20f507002d816a07102800d8040019), (449,0x2000f507603a017e0ba05c02d81600a004601f40f0070030817406c018), (455,0x70033016c08003e81b00b005002480d8040005), (500,0x12c05a02b00e806c01e00e005c014006), (505,0x3a01700b605000d8050010), (516,0xb083f810007f03d01b80bc03e), (881,0x11804c02540b0055010006402c008), (883,0x7883301820bc05c02d814208003e81a4092036), (987,0x2000bf05e02d81600a104f02700f8070034812406c019), (1234,0x7c839819a0c206082d415e0a90510250118034), (2233,0xfc07c83d41c00b605a82000d805002480f006c020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41502f1838140bc9008f8883817ac1b5a008d02e4817a41c3205df02e583de4158205c502e3817c4102e114f08598008c0bce05d102ee8034400ca05cd03ac80da4175e101902f08023c1dbe106b06be4023e220e05eb06d68453c0bce105902ef803ac0c1210c502e98185c0be605cb07bc82b040b8a05c7075882e54197e115102f1837240bd90023804681724229e05e70883817ac1b5a05cb07bc82b040b8a05c702ec842cc0dd6008f01b380d7c06da036901bb8174c0bae05cd00fc807cc0c2a019502f4838640bbe01630011817bc025e05f102f98006c0c12103b00758205c1a620d2f041080114104a0829002c8014419ca0b6302f681cac12ce04a104ec8244c1caa0cdb02f08047c03760d2d007d8179406060ab3012182af40c961039004c8191c0cc6028b011fc1334047d012f8011817bc220e05eb06d681764011e036702e9807e406ee008d02e4817a41c3205df08a78179c06d205cd00ca807dc03e6035f02eb80db40dd605cb07bc82b040b8a05db02e78171c19c608190344804bc0bc209d901e78457c0dba072b03b98016400a20ce502f68336c08fa0399016e8194c05520ab702ea8395405960d5d015bc01c404df026f0748404be0b8a05c702e583de41582081906718008c0bde110702f5836b40bb2008f01b38174c03f203770046817240bd20e1902ef8453c0bce036902e68065406be05d701b6842cc037600ff0097817540c7602070038800241e5e0151044580f3c22be0ce5086d404be004605ef08a78179c220e05eb06d681764011e036702e9807e406ee008d02e4817a41c3205df00b180da40b9a019500fb807cc06be05d701b6817140bb605cf02e88171c056e01a7015483f0403b600590672809e4025e005101c4c2adc1d81012f80978259a056f05d901bb817240bd20e1902ef81bac0bce05d102e58171c0bba05ed039581c0c09420479023981db417160bd500978259c063e032b042683ad41081012f837581cac09420703034480e2418820345033880b820047110702f5836b40bb2008f01b38174c03f203770046817240bd20e1901af8175c0c2a036902e680db40dd6114f08598179c0b960f790560817141d4e05e1015b83be408ea04c7036e81cac0ee605ed00978178c00460233026e8103c0bca002d067180834070205d501bf81fd405a302d104ba40e060bea063b00048367c00fd002d82ef8172c1ef20ac102e28171c0be60609007580e5a0047114f02f38441c0bd60dad02ec8023c06ce05d300fc80ddc011a05c902f4838640bbe02b7077c81cac0bda01a701af8175c0ca60639038983a9c0bc20163030a80da40b9a036d0375842cc0b960f7905608171400460e1101bf80e0419d6002d06718006c06f70609004bc03ac2071002d82e9817540c7605d702f68194c0bbe061502e2817d401fe020d0004801fc1e560e21004d809b41062092d03e882164012e0265001681874003202d98333833c20047110702f581764011e036702e9807e40bd2008d02e4836b41d4e05e1015b83be40e5605ed00978178c06be05d7032980ddc08ea077301eb81b7c0dba06d902638453c0bce0e1902ef8058c06d205cd00ca8185406da06eb08598172c1ef20ac102e28171c07321013016c840ec1f8207a906718206405520023007f813bc10c601bd01d18300a056f110702f5836b40bb2008f01bb80d9c0ba601f90046817240dd605e9077f8453c0bce0e1902ef8058c06d205cd00ca817440bba02b703b682604017a0c1102f640ade220e05eb02ec8023c06ce05d300fc817a406ee008d02e481bac1b5a05d102e58171c0bba02b702f681cac0e0604a10745838941b860966815bc441c0bd605d9004780d9c0ba601f902f4802340b920dad07538178406ee0e1902ef80d7c0bae061501b48173406da06eb08a7842cc0b960f79056081714025e05e301bd803ac19c605f5010683254056e05d5031d8002400fe0d9f02f2811fe0992040182078137206f7110702f581764011e036702e9807e40bd2008d02e4836b41d4e05e100978178c06ee0e1902ef80da40b9a035f02eb8453c216605e702e583de4158205c502e380dec19c605f3030480e5e1a5e115081bdc441c0bd605d9004780d9c0ba601f902f4802340b920dad075381784229e05e701bb838640bbe016301b481734032a035f02eb8185406da06eb0859817d401fe020d064a80adc0baa063b0004801fc02560d9f008f81794069f04c9074740ade0dd60ba7023d80dfc11be06cb036e80d3c05a207f48106c17a400e20077078581752025f114f02f38441c0bd60dad02ec8023c06ce05d300fc80ddc011a05c902f4838640bbe016301b481734032a035f02eb8185406da10b302e583de4158205c508738039c107e0e9f0097808061e0a0ce2805ec177c06d205cd02e8817740eda098102f68178c01ce10e88047c02340b9205d903758453c216605e70883817ac1b5a05cb07bc82b040b8a05d102e381774017a04f7004783e841456039704a280fcc122e0a9f02f68175c0dba070100fc817540bd20eff031d843141c320ea702508244c1df205df02f082dc409da066100d38136c09b2098100cb8178c01ce10f502f9819a417c60deb06718047c0eb20071009583cbc0b99008f8883817ac0bb200bd027b802340b9206eb08a7842cc0bce0dad02e583de4158205c502e380cbc202605cd00ca8023c0bd20eff0862838641d4e05d302ef8178416e2020d036e81bfc0e060ba7077c8175c0bda05d5030a80284034e063b0838834ac0402081902f18084e096a0eb48106c453c0bce110702f5836b4011e05d9005e813dc011a05c902f4838641d4e0b7102f08177c218a05d3037583bfc065e05cd00ca80cac063e10b302e583de4158205c502e88171c0bba039b03db8069c041a086d01008136c09b20ef9023a83374080206d9036f81dcc0bc610eb059c80b64219e00e706718206401fe0863008f80094030301810401408360e5204a1024e813b405aa04db038c83102040305df08a7808040bcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c502e3817c4102e10b3001182ebc01320de9026b8178c149a04af02eb800b40bd9012f80478441c0bd60dad0046817240bd20e1902ef803ac0c12114f02f38058c218a05d3030b8172c1ef20ac102e28171c0be2081702f9842cc004605d102ee817340eb2036905d7802641afa0753041481794030e09e4804cc453c0bce01630883817ac0836) (ReplayFast.packedGroup 0 0x16c17240bd20e1902ef81824229e05e700b1843140ba6061702e583de41582))))
def a1 : List (Nat × Nat) := [(17,0xb60348124080036), (22,0x10007c83a01820b805b02640f0070034813c0920360100064020005), (71,0x2000c105b02800e006902480d8042005), (75,0x5a01d009a04901e00e006a02400a0030010005), (94,0xf907a83a81cc0cc06082e416c05c02c0140092036), (151,0x4001820b605001c00d204f02480d8030005), (192,0x14906a01f40e805802a8134092014), (256,0x15502900c802c014009e0490220028010004), (262,0x4001fe0e806082d816007001b00a404e007), (265,0x1f20ec07403941aa085), (287,0x17607c835c0f007703901980ac036), (311,0x5f415c06e01f00bc04c00e), (347,0xbe82b80dc03e01780a401c007), (360,0x7703b41a20be057828412202e), (364,0xb203d8168074036019807803800a), (423,0x10007f83e41e80f106b8354192078), (445,0x2d00e804d02480f00700350120050010005), (448,0x54015c09e04901c00bc0520260120064010007), (452,0x5f01f808003f81f40cc06402e0134084035011007803800a), (512,0x8003e41ec0f4074035c1aa078), (575,0x8003fc1f20f4074035c1aa078)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110702f58027c0b9a041b02f18453c0bce019700168008c1b5a008d02f4807e4015a03f300358171c0ba205c902e5817740ba6077103de804940f8e111f015d8175415a605ef088b81b540dd20e8d00e88279c034a011f86a3817b201cb107900148106c0bc500b182e58171c0bda04b304484027e004605e900fc8174c0bba05c702e581744220e05eb06d6802340b9200ad088b81ad40bae064d03b881ba40f7a0e8d08258453c0bce03f300358025405760645001683de4158205c5004f8006c01a600df00728419c1eb6030d026b808cc096605ec8056c02340b9205c702e5817740ba201f902e981dc40046114f02f380aec0c8a012500168441c0bd60f7905608171406de0cdf01b0817340bae0a1300ca801940c9a00d3006f804c400861067000d8338c10320689035b8451a012b008d02e48171c0b9605dd02e8817a403f205d303b881ba40046114f02f380aec024a01f100fa800b4220e05eb06d683de4158205c502ed8173c07e607bd088b83a340f8e006b02ea8186c0d6a104b088f82bcc0d02068502eb82b4c0c9a05ef0279817b40cb60d2902f1802641a8a05e106a482734015a00b1010a8085c04f60efb004f8173408360a43083c808cc130207d7004a8244404d2065700d5804560cce0ab8804cc196c004601f902e9817740b8e05cb02e88441c0bd60dad004681724222e06b502eb819340ee207bd037483a341ef20ac103e382bcc0d0a104b035b8186c229e05e701f9801ac0576012502ef80e3c0c1200eb00d380654022a115702e6400b60046008d0883817ac1b5a002d028180ddc072a05e900fc80fca005b008d02e481bac229e10b300118179c220e05eb06d68172c1ef20ac102e2817440b8e05dd00168338c1032008f00fc818fc0bd210c5070c8177c02c6009901af80db406d205d702e681854032a006504858078422be05ed02f081cac1e0e00ff07b68244c0baa05ef003880a2c1e5e06bf0815837ba0133110702f5836b4011a05c902e28171c0b960f790560800b41032008f00fc817a41c32068903758008c229e05e702e881774023e07590338817340132019508908019403c205ed039581c0c037901e180fc817a40046114f02f38441c20b605ea808fc441c0bd60dad0046817240b8a05c702e583de41582002d040c8023c03f205e9070c81a2419c605f503758008c229e05e7008f81b640daa06bf0250827640bc201e101bf81b9c05c2039d05c48388a06ff110702f5836b4229e05e70011802340b9206eb02e28171c0b960f790560800b41032008f00fc81b640daa06bf00f08338c0bd209d902f0803fc122604a1070c8177c216605d102ee817b4051605ef00dd80c0c0bc604af04218410409b603678399831320607016300c68039c13d20cbe8145c3bfc1df2020f83b682faa03c305e902e881774056a02b902f7817b41dfe0ef9060f4047e220e05eb06d6802340b9205c502e38172c1ef20ac1001682064011e01f902f481a240dd6002308a78179c0ba20099008f806f40e0605ed015c8171c0ba2110702f5836b4011a05c90375817140b960f790560800b4103206890047807e40bd20099008f806f40e0605ed001181bfc188a0e1908a78179c03c20195003283f0203c305c702e88441c0bd60dad0046817240dd605c502e583de41582002d040c81a24011e01f902f480264023e01bd0381817b409420cdb0671817740fee05e1007f80b841712114f02f3838640bbe016302e6841641bda088b06a58178a037b0c4101ce4047e0b8a05c702e8802340b9205cb0375817741ef20ac10016820640d1207f702f080b841712114f02f38441c0bd60dad0047807e40bd20e1902ef8058c03ee01f30671817d4004605db02e7818e40dba072b01ce817b4018206af015c81944034e0c9101bf817bc0376011f00328017c00ae05cd055b837b41aba05e30097c09e40f11011f82f6819440bce02b9031f8362c03ce027903ec8036c04c605cd004e83114097608dc804cc441c0bd60dad0046817240b8a05c702e583de41582002d040c8023c03f205e9070c8008c229e05e701c8802640e5605ed015c81b9a013305c502e38172c1ef20ac1001682064011a05c901958338c0bea05d1018f8441c0bd60dad0047807e4229e05e7019781734032a002300358029c22be0be302f080e440bd20e1902ef8058c0d1206eb08598244c0dc2061f004c8175c20ae10d102f18039c1c0a011f07018179403d202b508b5817ba0133110702f5836b4011a05c902e28171c0b960f790560800b41032008f00fc817a40dd604a1066d8453c0bce032f02e6806540046006b00538457c0bc210c5031f8338c2166061507b6817bc174e020d02ea83cbc00120e748047c1bac0ba205cb02e3817740ba6077101b381f8a005b008d02e481bac229e10b300118179c220e05eb06d68172c1ef20ac102e2817440b8e05dd02f88205c005a01f9009281914057605d307fd844f420ee077101b381eec14d607bd02e68175c1d1a0e37036c80e2c063e032b003581754032a064d004f8006c2076004102ef8083c03c200df06a28456401b605e100db806ec037a087d04e6817940cb602090264817b409be04f08016c008c011a05c908a78179c0bd210c502e98023c0726032f003581734032a00a708af800b40bc1008f82f48172c1ef20ac102e28171c0be208170046817240dd6110702f5836b4011e05e104ec80f3c225d008f80478441c0bd60dad0046817240bd20e1902ef8453c0bce012f00ca84484005a035f01b4840ec0bad002d88a78179c032a05e908628174c0c2e110702f5836b4011a05c9070c8177c2166002d081d8175c0dfe10d1004c8090c21ca10ea8121c453c0bce019502ef803ac0c1201630883817ac0b960f790560817140b8e0de902f18103c0bca00fb00db827aa0133110702f5836b4011a05c902f4838640bbe060908a78179c02c610c502e98185c0dd610b302e583de4158205c502e88171c0bba04d70687812e407ae0de902f1400b6220e05eb06d6802340059) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b502eb81b540db2041b02f180394046200b08072c07c403de110702f58027c0b9a0423020d817a403f205d302ee8171c0b9605d106d6802340b9200ad088b81adc0d7205e303c281dc40dd207bd07468412c01de114f02f38065c1ef20ac103e382bcc0d0a06b502eb803940daa06d9004a81ffc1d96017b02ef8068c034a03b704fb817b203e3) (ReplayFast.packedGroup 0 0x72c1dc40f7a012503e38447c057605d50569817bc222e))))
def a2 : List (Nat × Nat) := [(22,0xc105b01a4092036), (71,0x7c83a01820b6048821406c028), (74,0x4041e00b805b01a4092036), (76,0x1fe0d506602e016c07d03881a4092036), (79,0x1e00b6034812406c019), (86,0x1720b603881a4092036), (88,0x1fe0f907602f016c09e04e01f00ea036), (114,0x7c83c01d00d906103001700b6054828813c09c04c824812208a03881a40c204902080d8050020), (138,0x3d81a80cc06402d0108074033011007803800a), (143,0x1fe0f907303701840bc05b02880f8036), (151,0x17d07002000fa06102f01540a0049), (222,0x2000f107603a01820bc05c02c01480a20500230114070), (240,0x1980b603e81a40b004901c00d8052020), (263,0x3fc1fa0f907603a81cc0e4061030414407c), (289,0x1b20cc06402d80d205c027812406c0240100064010005), (325,0x2000ff07e83e41e20ec07403901840c105802880f8070), (385,0x1c00c804001840bc055026812408c008), (435,0x1fc0fb07b83bc1ac0b6)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c702ee8019419ca0dcd02e6401fe0bde114f02f38178c0346018d0011819440572009508628174c0c7e01f902e3817140b960f790560824c4011a05c90377800b4220e05eb06d6817440bba015d00dd801fc1c32068d070480f4c09f2009902f88205c1352006b03d382dac014e087d02e681d6414450099866d80f4c0d1a072d00c68057403b601ed03778338c103200ff004c8027c05ba0b6d0339827d41559009f85c480f140291009980ae81bbc0606077902dd82db40a9e0148803fc453c0bce018d00d1806ec004602b900ae8076c04f201eb032880254218a05d3031f807dc03e601f902e3817140b960f790560824c4011a05c90377800b4220e05eb06d68176c0b9e05d102ee8177c16c2115103068182c19c600ff018181de407ae07eb08a4801ac1aba0b2305b5401e60046065108a78179c0572009508628174c0c7e01f700f9807e40b8e05c502e583de4158209310046817240dde110702f5836b40bb605cf02e881774013e05ef007281d6400f205e100ae806ec02aa005f002b82dec1a9a0ab702eb831140bbe061500d381984013201e700708050404e601db003f845440fae0d5d00c38338c103204f903958179400e2068905ff81374094205d5026181d9a0133114f02f38008c012a008d02e48172c0bba05c702e8803940eb2015506a68177c034e10c502e98441c0bd60b7b02eb81854188a05db00fb817140b9e005700f98027c0bde005f055b8019400f205e100dd805740ca202b9001683de415820a1f043e83d7c016e00af00f78076c197e0111004c8357404e2027708a8820040f9a0819055d804cc05d60ab5088e40266229e05e7003c8178402ba0023004a802340b9205cb02ee8171c0ba200e503ac805541a9a05df00d38027c0bde01bb015c8176c218a05d300fb817140b9e005700f98017c156e110702f582dec188a05d7030a800b4143e087d032883d7c016e01ef00ed8061c0bca01f90377836b41ef20ac1027c81cac095e04dd02508130c099a0cdb03b380a4c1d6a029f004c407be0bbe114f02f38178402ba0023032880ae4012a10c502e9818fc03f205c702e28172c1ef20ac10498802340b9206ef0883817ac1b5a01e300f5807b404f2007f08a88357419c604f9007f801dc0bf20d1705364055600f205e102e5817740b8e008d02e48174401ca0759004f817bc0046065108a78179c0572009508628174c0c7e01f700f981bbc005a110702f5836b41ef20ac102e28176c0b9e0155004e8311406ca00a70449812e405de09f103c7805ec03ce01eb013c8035410fa00b50059802dc22ca05df05ac83574118201b7830582ada02f705e700ae83b941b16077700d681794080a03f880aac453c0bce05e100dd8057400460651015c80254218a05d3031f807e4011a05c90377800b4220e05eb06d68172c1ef20ac102e28171c01a6089500f380554034e0ef502ef804341c120b6d066d82e3a00f305cb02ee8171c011a05c902e8803940eb2009f02f78008c0ca2114f02f380ae4012a10c502e9818fc03ee01f300fc81bbc005a110702f5836b40b8a05db02e78406c079e114900bd8177c02c601b70088801e401a60fc50092c050416c5007988a78179c013e00e500db8061c0bca010d0883817ac1b5a008d0011800b4012a10c502e9807e4057205cb02ee8171c0b9205d103ac8406c02f605df03308058c024a03cf0328818fc0b8a0f790560824c40dde009d003c8311406ca0b15044980bbc0eea0a8f018082dbc05be0817043e80b2c10660a2e80dbc441c0bd60dad00468008c005a009508628174c03f2114f02f380ae40b9605dd02e3817240ba20759080d805ec0bbe066100d38058c0ca2063f07e080274188a036500e882c5405de077500f382dbc10fa00d480bdc172c0bba05c702e4817440eb210c502e9818fc0dde0f790560817140d1a0e0906ab82e94151a0cdb040b82b5c0baa087d003882abc188a08a88092c453c0bce0023004a8406c057210c502e9818fc03f2008d02e481bbc005a110702f5836b40b960f790560817140b8e01950053807840d1a0e0906ab82e94151a0cdb040b8175410fa0c7a8072c027c0bde0ad902a58453c0bce0023015c815340ca20539004a843140ba601f902a18171c0b8a05cb07bc82b0412620509031f8145c011a05c903778395c005a05230286814fc220e05eb06d6815040a8e05d102ee814740a2605cd00ca80194014e051500f08034c0a3e072d070c81a341c1203d300f38037c01c604f9066d814c420ce004302a483bd40a5e05e1065a811c408ee051902ea821f41302085302908265c0a8a0ce3040b8006c0bee0995000f8355c1d7202bf028d8175c0a4a0535028782e6c0ef2067902938142c0a520fbb02888069c035a052d029d80ee4101603af01df81c5c0a56053d01f18232c07ca05370056c14cc0a0d009f801180254218a05d3031f807e4005a008d02e48453c0bce110702f5836b41d4e04f502f0838641f86015d02ef8027c0b9a006508394027e220e05eb06d680254218a05d300fc802340b9204f5070c8177c0cc2114f02f38069c00460fc30753817840ca202b9031f8171c0b8a05cb07bc82b04126206ef0016829340bae0615004f81f5c04da0273013b801fc143e11510671801c400ee1064804fc453c0bce110702f5836b4012a10c502e9807e4011a05c9027a838640bbe01a707538178402ba06ef077f8008c057205cb07bc82b040b8a05d102e3817741e0204dd02f2821b4030e01b703948076c1d6a01eb004cc45441031009580168008c011a05c908a78179c220e05eb06d68172c1ef20ac102e88171c0bba05e900fc80494057605d3037481dc4015a03f303de8445c1d1a07c7004a801ac0baa06b7035a8447c15e60681034282b4c0bde009f02e680c64064a00e5026b8136418f204c90257817940bda0187032d802641a8a05e1076a8273201cb110702f5836b4011a05e900fc802b407e605c9004f81734064a031900168453c0bce002300358171c0ba205cb02ee803940ba5) (ReplayFast.packedGroup 2 0xe588628174c0c7e01f90046817240dde002d0883817ac1b5a05cb07bc82b040b8a05d102e3817740d1a0e0905d28336c0baa087d004c82dac01aa01130071803940eb20d5705468261201cb114f02f38008c0572009508628174c011a05c90883817ac1b5a05cd005383eea013305c907bc817440b96))
def a3 : List (Nat × Nat) := [(60,0x3601aa0b603e81a4092036), (63,0x7f035016c07d034813c092036), (74,0xf005b01a4092036), (76,0x78833416c06102080d8042010), (79,0x2aa05381de09104782280dc05e028013c08c00a), (86,0x8003fc1fc0fd07e03e81f00f707a03c01de0ee07603ac1d40e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c80638310052), (114,0x7f03c41c00cf06682d810007d03481840b80550248104078036), (146,0xa083300fa061028013408800c), (189,0xb003dc1e80e006c035416c09704a02000fe07d027812406c020), (219,0x1fc0fa07b033019009a042011007801a00a)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x116703358206405e20a2303018185c16ad029b82e5817740b8e05d103ac817141ef20ac102e9824c4004e05df00b18069c0cc20d0705ac82d8c19c602938090808ce0c5a02158300801f203ef06ef077a81784079e0ba5023e832d4058e05df07dc81b7c1ef602de8071c17640ca205ef015a843140ba6063f043e8035403ce00e3077a8178403ee05df00fcc058c124d01f782ea8172c0bba05c702e6817440eb206ef08628174c1ef20ac102e281a341c120cdb00f8805ac1aae0a8d0841407ce00e20e9080f8c17340ba205cb02e3817740efa0b1302f181794155e02ef0548407860bb202b508628174c0c7e05c702e28172c1ef20ac104988009c21e20ef502f0801fc0dde03cf08a4817b41f8209b905d280384011b091f02ea401fe0ba605d9031f8171c0b8a05cb07bc82b041262002702e4805ac1379002782e583de4158205c502ed8173c0b8e110702f5836b4229e05e70046817240046002d004a843140dde05d30498807e403e601f7031f8009c032e007f02e680194014e023302f780ad403e205e101e7808542292040f020c817b40bca01e107dd826e403720e0905d2806ac01be029b066d821f41c3a07a28121c00bc156d0233804a843140ba60023003f81734014e114f02f380194004e019700fc802340b9206ef00168441c0bd60dad02e88171c0bba04f5077f8386403c205ed03958223c148e04a1023a81db4046607070455826b41d2e0bc3035e81b8410ee02d3016a80b3c0d1603eb05bc408ce0bd604f5048981bbc1dfe10c502f38172c1ef20ac102e2817440b8e05dd02eb80dd420a604db040c8102c10da0eb50212407c6012a10c502e98008c00fe05cd00538453c0bce006500138065c0c7e01f902e3817140b960f790560824c4005a008d02e48441c0bd60dad015a83bd403ce0fb504dc8034c0bae05ed031b818ac096204f903958138c1eda0e1904898291404860ce2803fc009c012a10c502e9807e40b8e05c502e583de4158209310011802340b92114f02f38441c0bd60dad020d8108c082a05e302f2807c400d6021502f0805741c0a05df070c813e409ea007f02f640856012a10c502e9807e4011a05c903778441c0bd60dad075380f3c00fe114902f6407c6004e110702f5810540bca041b02f18108c0b9605dd02e3802340b9205d103ac8453c0bce019702e283de41582009508628174c12620023080c823941bea05e102ef801e61c0a006d06804009e012a10c502e9807e4011a05c90377800b40046114f02f38441c0bd60dad02e88172c0b8e05dd003c817b409f2072b070c8128403e205e304f8812bc1f8604dd038d8009c1dfe086d0276813a409d60efd075a82754120e066b01ba8382c10e50027804a843140ba601f90883817ac00f205ed027c802340b9206ef06d681cac094201f102f1812bc09ba071b001183f0c13e20cdb04ec83864005a114f02f3817440b9605c702ee8009c1896071503998120413aa0843048381ec406ea06db0384810bc0eb2010d8700836440d35002788a78179c012a110702f5836b4218a05d300fc802340b9206ef003c817b409f2072b04ec817840bde01bb001180ad403e205e30257813741f8609f102508336c1c3205df0447805b40c7e01f700f98171c0b8a05cb07bc82b041262002d02e881774098604cd0086822140baa0767075a820640c1200eb00138173406ea01950863804460f4e063306834009e218a05d302e28171c0b960f790560820640c2e05eb02f6813e4095e04dd02668179c0bde02b507e1818fc0bb605cf052683bcc0bae01e7014d8208c004e01d5014680a4c089200b5071381ec2021b110702f5836b4012a007902f6813e403e205e3025781374099a04c308a78179c218a05d300fc802340b9206ef0395827640bc205ef00dd8008c056a04a1038d83f0c19b60e1902ef8223c02da01f700f98171c0b8a05cb07bc82b041262002d02ed8173c0ba205dd00328017c00ae0ce502e681d6416f605d7030a81934042a023300ed80444021a029f036d818340d1208430335820641c4e02ff081140a7e0b9605dd02e3817240ba2075902f081bbc1ef20ac102e280b841712103303b3826bc1d6a0ad68119c1d64095e0cdb0395813e417160449036d8250c0f620875038e83bb41bee0480810ac17bc056a0cdb02f681cac218a05d302e4817140bb605cf02e88172c0b8e05dd00f380a84143e0293043e8389c0ece0843075a81b6c1bed01f1804a8441c0bd60dad08628174c03f2008d02e481bbc00f205ed027c81cac13b205e1070c8177c122605c702e28172c1ef20ac104988008c229e05e702e881774031a01f10032801b419ca05cd06808179402aa0a9b02f78175c03761007030a80c0c01fe0ce300fac00a41d6101f18883817ac1b5a009508628174c03f2008d02e4801e40bda04f9070c8177c01ce114f02f380684031a06ef0395827640bc2088f00b68244c0046063f02e3817140b960f790560824c4005a05d102ee838140bca015502f780ad41dea01e700f5825dc111205d701b281d5a02ab04f90395812841dfe047506c7401e6012a10c502e9807e4011a05c903778008c229e05e70883817ac1b5a05d102ee801e40bc6018d003f813d41c32015500f08311406ca0cd480aac01e40bc6110702f5836b4012a10c502e9807e4011a05c9003f813d41c3205df007381984229e05e707538178402ba01a300c68008c057205c702e28172c1ef20ac1049881bbc0ba205dd0032833940b9a07590435834040bca0f01047d82a6c19ba0cdf02eb8306c21ea02ed033481a24062e085d017081aa416720b8906488218c08f600e5836c8128200ff05e3001180254218a05d3031f807dc03e601f90046817240dde002d08a78179c220e05eb06d6817140bb605cf02e88172c0b8e05dd02f7801fc0bc203cf08a4803940bbe015500328406c03df075902e64055601ce066100b18068c031a0651015c82dac19820b55005a809e40c160113855b8357201cb114f02f38068c00460651015c803940129) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d07eb81bbc01c605ed027c81cac096204d7026d8330c0942041506264038e0b9605dd02e3843140ba605d902f780784014e05cd02e881d640dde0c4501b2802741fae02b5031f817141ef20ac104988009c0ca200e300fb8078c03ce01e900f580354016600b7014d81a341c1203d305d2811e408e605e103b58057422ca05e307168108c1326) (ReplayFast.packedGroup 1 0x2b9827c822841e1a0a4d014fc206403ef09c502f14038e218a05d302ec817bc03c200a702e68311406ca))))
def a4 : List (Nat × Nat) := [(19,0x5b01a4092036), (60,0x7003200c205802b81540a004f0268124082008), (63,0x1800b6054024010006102480e006c020), (70,0x2aa04a016c0ae05402280d003801b00a4014008), (113,0x1fc0f907883a01c00c005b02440e006102c012406c020), (114,0x4001e20ee07402c014a070), (134,0x6d02e81600af04e02641240910460228110010), (136,0x3801980c004001840b8058028013409204101c00c0040005), (137,0x5f01f808003f81f40cc064030813408403c011007803800a), (170,0x7f83f41f20f107403601ae0c205802880f0070), (240,0x1f20f107403801800b603f81c00c205802480e006c020), (247,0xc205b0288124091045022406c018), (248,0xb0038019a0b805b02d411008003f81f40c205002480d8040018), (249,0x9702b80dc03e01780a401c007), (250,0xb0815409a04901a8090010005), (251,0x5201a80c805b01a00c205002480d8022005), (252,0x16007002000fa06102c0134092020), (266,0x12805401a008e0300148090010007), (281,0x12805401a008e0300148034010007), (289,0x3f81f40f6066032015c08402200e006402e00a), (329,0x14809402a00d005802801240880300148034010007), (333,0x29814809403801980b605a82a013209104001f40c205802480d8060020), (335,0xaa814806a032016c08a04201a00c205002480d802200a), (348,0x15502900fd07c83c41d00b605a826411407803401840a004901b00d002200a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdca8071c43140ba605d900138171c0b8a05cb07bc82b0412620f8b00a8804fc037605df00b1817240dde00e3027c81cac22a204a106718206419b600ff03448027c05c1027f82e5817740b8e006502e68174400d205c903ac8406c0bc2009902ef8058c00d602b502e283de4158210c502e9824c4004e0b7b054d8178c0bca100700f4831d201c705d903288177c0cc201a7015a8174c0c7e05c702e28172c1ef20ac104988009c0bb605cf02eb83e2c188a00e1009f809b410de115101318357419c6022f0141809fc01fe0ab7032a801d410710039805c817bc0b8e05c502e583de4158210c502e9824c4004e05030376800e40bc6018d00718173406d2006d01bb8177c20ba072d03ee805ac12ca09d902f681784037603978716807a40f1103778376801b42016018d08098140c0b8e05c502e583de4158210c502e9824c4004e05d102ee8058c01ce037702f680dfc022e07dd06c380f5c079605c902f08181c070701bb05d840dfe0bda066100b1806340dda050300f4809d4200e0f7b047f828ac0bad03778376801b406d2018d08098140c0b8e05c502e583de4158210c502e9824c4004e072b04b2827640b92100702f08244c1da1006d8809801b40552095d02f64038e0bc6018d080981bb40a0605c702e28172c1ef20ac108628174c12620027003180194224205c905158386401c605d702ef8185402c601a10073843a40bda072b0489828b402560143001ec221c00f50039805c8404c0dda050302f7843140ba6002702e583de4158205c502e3800e40b9a01950031801940b920a2b070c8175c0bbe016301b0800f4055205ed039581c0c095e09d104218259c122609d9047c8111c10ce103f02f08175419c60375807f80dbe0c760f6e81b0c069c22aa072b02f6400f60a0605c9070c8177c02c606ed05158175c2242019500138172c1ef20ac102e28171c007a06dd036f80e641caa036106718205c207e03d703ed40d860b920e1902ef8058c0dda05c702e28172c1ef20ac108628174c1262002700a58178421b603d706134052e0b9210c502e98172c1ef20ac102e28171c079e091b03b980b740baa0cdb08a28048e123e063b003882112007b0503070c8177c02c6019503768171c0b8a05cb07bc82b04218a05d304988009c007900e38281838640bbe01630376828ac0bae019502e3817140b960f790560843140ba60931001383e840f9605ed036e80aa4034e003d848982764207e05e106138338a0073101303768140c0bde10c502e983de40ba205cb02e3817740836036900718018c00ca0039001e817241b9a0fa1079881f2c0bbe05ed02eb818dc055201a703308185419e900e381b48106c202606ed02e3817140b960f790560843140ba609310013817440bba00bb02e48373411b2075900f08177c02da03d7054c80c3c1bda05e502eb80bcc10320187030a82fca01770369020d8404c0dda050302f7843140ba6110504b2823dc00aa005d048a817b40dba06db037f81c040df60e5501548128413b205d705fd8336c0bc208e70847806ec1212028f014c81e6c070604d6805cc17bc0b8e05c502e583de4158210c502e9824c40bb605d102ee8038c0326012300ca80634032e018702e68178c0bca017b02e4844140352050303768360c06d204d7026c817b4094e0cdd025a8132c099a02a9038b8238c0cae04a104ec841b419b60473038f8178403be029500a7809ac0baa01bb06c58001c1eb2028d00d3806ac029600bb005c82afc194d01a982e4844140b9a05ef02e3817140b960f790560843140ba609310013817440bba05d9015a8377c137a0d85062d8311413e204b90177817b40f1e0a2f05678132c10fa00b3005b81b94035203050335819ec0cee034d036380c360d8a0a528182c1b940bba05d10471812e4218a05d302e583de4158205c502f9823741d6a0ce3036381d9c05db0db303b440b2e0bc605cd033c80c14080a0ad700f2c23f407ed01a98177812e412e60cd3044981a7c19b1017b82f1817340b8e05c502e583de4158210c502e9824c4004e05d102ee807840bb2063f015a805ec19be036300f2405ee004e10c502e3817140b960f7905608174c126205cd02f1817740ba201e102ec80ad40596063f03ac827c419a605ed0192805ec013a0c45025c80bbc1126078f03ba82a3c080a0acf02658205c15ae0b9b01fc8238c17fe08dd02ef806a4089a0717036381c340e16087b0245811cc1ee202d580388175202f705d9015a843140ba6063f02e68171c0b8a05cb07bc82b04126200270506843c4137205d7007080374097202ef044982aac123e073f003d81e3c02f60ce3040c817540bf2062d02f080b3e14360d348165c174c0bb2063f052683f0c03cb0a0d02eb407860eb2036901978334a01c705ef02e3817140b960f790560843140ba6093100138038c0a0606ed00f0838640bbe01630165818e40dba06df0395817b405520fc100d380e3c06da01d106718078c03ca01e900f680b3c079e0773066d811f40baa063b05dd801c405a70a81003e40b3e1c3205df00b18171c0b8a05cb07bc82b04218a05d304988009c0ba205dd02f0806ec126600ff03bc80f5c0ee60cdb004f837e4111502cb8281807841c3205df00b181bb40b8e05c502e583de4158210c502e9824c4004e091304ec817840376093300f4823cc03b202bf88aa806840bc501e183768140c0b8e05c502e583de4158210c502e9824c4004e05c90882805ac03c205ed03958276420da05e100ef8049c037601d908aa8178c1d5601a103ee8177a03c305c900b58172c1ef20ac102e28171c055201e102ef8069c0cc20b9680f0c172402d605c702e28172c1ef20ac108628174c1262072d07e38276403be0c1302f04038e0bde05c702e28172c1ef20ac108628174c1262002702ec818fc03c20fd7004e83114014e05cd00718172402d60ddf06e780ae40bda0a2f043e81b94057605df07e382e9403be0ef502f040aee0b920a1500ef83dea0573016b00138172c1ef20ac102e28171c0571) (ReplayFast.packedGroup 2 0x5c702e28172c1ef20ac108628174c1262002702e8817740172003902ec801a40c7e02b500328017c00ae006b004c817240b9a05df037781d6402c6101b02f0806ec04fe05d707c5831140c2a01e30070804ac197e05e300718193410de041b02f6821f409f2072b0447812bc10d604a10864813740ec205e5026181d9c1d6a066b040c80dde05fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x850802fc174c0bb2063f02e3817140b960f790560824c4004e05cd00ca8029c1fb600d2802bc1764218a05d30395841a40b920069003f831141fae00a7089c400e60bde) (ReplayFast.packedGroup 0 0xb9883480cc40ab6))))
def a5 : List (Nat × Nat) := [(28,0x1fc0f907883a01c00b60380184092036), (30,0x14c094033015006802e014009a04401c00a4048008), (43,0x7e83e41e20e8070830016c0800380184092036), (47,0x1800b6054026010006102480f006c020), (54,0x1f20c105b02c013208103f818406c021), (92,0x3e41e20e8070834013209104401c00c2019), (93,0x7f03e41e20e806a830416c09903801a00c20360108060022008), (145,0xaa80ae05402280dc06801f00e005e0290070028010007), (165,0x8003c41d00cf05b02c014008c03801a007c03801b0040010007), (189,0x7c83c41d00e006c035c16c09103f81e00c205402480d8040018), (212,0x1fc0f907883a01c00d806b83541800b604801e00c205002480d8040018), (240,0x3e41ae0d506103041440990490244114018), (242,0x3d01b00d506902e014009904a02140a8018), (319,0x3e41e20e005b02d40fe061024810406c021), (348,0x2900fd07c83c41d00b605a82640f006102480d8068011), (349,0x7002d812007d03081600a004d02080d8060008), (351,0xf9076030416c07c030817409a036), (357,0x7b83d01b00d705c02d812e094044815006c018), (359,0xafc110078833c15e08804281840920410180038018008), (361,0x9704a015c0a803701a007c03001780a404c008), (362,0x16c0ae01b00a404e007), (374,0x7903c41dc0e6072030817c0b605802bc1540a805100b8052007), (386,0x3e41e40f107403981aa0be05b02d415e09904280d806802e), (390,0x3e41aa0bc05a82ac132034), (432,0xf907883541820b6030817409a036), (439,0x32015006802c014009204601a80bc052019), (442,0x6402a00d0058028013c09203501780a4032007), (443,0xaa812906c035c1aa0c8050026411408804382100d0061028013c09a0490120028010005), (447,0xa483f01f20f1070030416c0a004c82000fe06102a8134092036), (449,0x38019808003f81f40c2058027813408800c), (459,0x15501c00c804001f40d006102f01600aa0500278124014008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x112d06718205c0be606170555827cc01c2014b017980d8c0bae064d0014810940892047502ea821f4187600d702f080aac079a10ec823ac17140b8e05cb07bc82b040b921105000983a040bce050108628174c0bb20fc302f7817440bba06e50733817841876034901a6811e408e600b704c08035c055e02ab026e817b413960433039980fe408c2044d82018312a0893061f03e881984125605ec8212c19ec0d0a0ea88182c1404218a05d302ec83f0c220a05c702e28172c1ef20ac104988009c010200dd07c982864123e073f003d82aac11aa0363058b80bbc13b605d5030d8338c10320acf01578294c00ee00d7005b821c40e360304805dc17640b92110502f38171c0b8a05cb07bc82b04218a05d304988009c0b9a00610053835e4017605e3020c8020411aa0f390211c02fc01b1041982e4844140bce050102e3817140b960f790560843140ba6093104bd825c40bc205df062a81efc0e86072d03688452a017705cd02e4844140b8e05c502e583de4158210c502e9824c4004e01910790835bc19c6097b02f08399c1fd1003f82e484414007205e70280817bc0b8e05c502e583de4158210c502e9824c4004e06ed03a18177c02ce003f04b880204024e00bb02e681eb40bae040b08998178c01ce104f00c88364c022d040b82e68009c033210ca805dc1724220a003902f3814040dda074302ef8171c0b8a05cb07bc82b04218a05d30498817bc007e097100408059c004e05d102ee8107c06660369005d8178c08160a2b03fc828e4128a05d7036e81c040df60f7d03cd8128409ae04d90253812d40e360767062582f64159206ab023080fc607e203148205c44140b8e05c502e583de4158205d304988009c1f860f8b050c801ec07d706ff054b402ee06d2033302e4844140a0206ed03a18177c0b8e05c502e583de4158210c502e9824c412e2012700408009c14e2104f02f68364c146e0a6307c58063c1a19003f82e48179c0a0206ed03a18177c0c0e016708828171c0b8a05cb07bc82b04218a05d304988009c0676003f02f18039c017605cd01b480f9407d60ce3040c844b40026013d0541817b41f460a3681f5c0da4083e033b02f8817cc15560817006683a0c13fa0a2b038082f4a07cb05cd020f81724220a05cb07bc82b040b8a05c700408004c225a0ce3040b817cc0c2e0edd040f402ee067605c9028081bb40e8605df03038059c220a05c702e28172c1ef20ac108628174c126200270890829d41e4205d7067181eb4225a0c3e801fc179c06760501037681d0c0bbe05c908828171c0b8a05cb07bc82b04218a05d304988009c0ba205dd020b800fc1b2603d503f981b740e8e0435005d8173400c20a7507298175c0baa07ad004083b141ab500bb83fc816a41b0d003f819d814040dda074302ef81724220a10c502e98009c0b960f790560817140b8e003f036e802ec0b9a036907418052c1556080508b84052e0b92060700b3844140b8e05c502e583de41582093100408004c225a0ce3040b817cc0c2e00eb076f8207a0177033b02e48181c02ce110502e3817140b960f7905608174c126200270030829d41efa05d7000981eb4225a0ec50671400fe0b920501037681d0c0bbe016708828171c0b8a05cb07bc82b04218a05d304988009c13b205e1009d81984007e0e7302e6829d400af07ad02eb400fe027606ed0280827640bc2033b03a18177c218a05d301b48015c007e00ba809dc30f40bd900bb81b481bb40a0209d902f081284082e033b02e481d0c0bbe060700b3844140b8e05c502e583de4158210c502e9824c4004e06610739802e40be2112d007f82064002602eb082b823f4029e026b0510828640f36079f0473819c409ae04d9064f8129c0e36095d082a402e60c0e016704988338c102e05f3030b803ac1dbe082908888335c172a013a802bc172402ce110502e3817140b960f790560824c4004e0d4108968338c102e0617076f82fca007305ef02e3817140b960f790560843140ba609310013800e40a020057037681d0c0bbe00b902e48052c067601cb08858018c0dba070303f38173401760d9302f6842940bc5014b8862814040dda074302ef8052c0b92110502e3817140b960f7905608174c1262002704c8807740bc6079708278364a03bb026b0040844140dda050102e3817140b960f790560843140ba6093100138105c06c201dd02eb81eb4100a079b02e680db41b060333026b81e7c0bda02a9053940776004e0a2b089980ccc032610ca80a5c1724220a05c702e28172c1ef20ac102e9824c4004e05b102d2801a4142a079700408178c22660f8a805cc00e40a020057037681d0c0bbe016302f78171c0b8a05cb07bc82b04218a05d304988009c0ba205dd083480cdc0dbe072b02f680aa4034e00b900a5818fc0b4a056d061581734032a00a7071c83f8403ba0e6f00dd821f4078b094102f04052e004e05c702e28172c1ef20ac108628174c126200b9083481cac0bda06df036e80cdc07b20501037681d0c0bbe0163051581fe40f96039902eb8173406da0e55030a806541a56103b02f18338c0296110508848181c225a0f7d000a4052e0dda05cb07bc82b040b8a05c7086d8052c0bc100b9883481b7c0dba033701ec81bb40a0205cb07bc82b040b8a05d102e3817742216113706158205c0b9a006508908436c073205e1072a8052a00af003907bc817440b9605c702ee8176400ae006f0034801941afe01ef02e44015e0bb2003902f780ad400ae05ed032881404218a05d302e88177400be041f005c802a41f860fd702f18038c0b9210c502e9817640c7e05c702e28172c1ef20ac104988009c02d60ddf088d828bc0e8603af8372821f201c70501037780f641a1d00b9805c843140bb2005702f68194400be041f02e9818fc0a0205c702e28172c1ef20ac104988009c0ba205dd0506801fc203e00d302eb838640eb2033100a08236c14ee05df05418178a017310c502ec8015c0bda0651002f8174c0ba205cb02e381774014e007f080f81d640171) (ReplayFast.packedGroup 2 0x3902f3817bc007e00bb020f817240b8e05c502e583de4158210c502e9824c40be205f303018185c1eaa00ef040f8353c102e002b0014817840bae07bf023b80d8c19b6047107d8827f20297003902f3817bc007e00bb020f817640b92110502808171c0b8a05cb07bc82b04218a05d304988009c1f860305020c83e5c178205df00b38181c0026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f02ec81724220a003902f381404218a05d302e583de4158205c502ea821f408ea0ce308968270400e205df00458120607a2047b866d81dca08eb05d500408052c0bc6) (ReplayFast.packedGroup 0 0x117))))
def a6 : List (Nat × Nat) := [(28,0xfe07c83c41d00b60380184092036), (31,0x1fc0f907883a01820b604801c0092036), (43,0x2500b605a02a00d003601800a4032008), (69,0x12e09484401fc0f907883a016c0ae04801c0092036), (92,0x55407c83541980c805c028013209004501b00d004f02681240600290108044014006), (93,0x7c83c41d00c005b026012007f0380180092036), (113,0x3e41e20e807083601840b805102440f0070), (157,0x7c83b01c20d506082d80f8036), (165,0x1fc0f907883a01aa0b604801c0092036), (238,0x8883e41e20e807083541820b603f818409a04902000d8040011), (386,0x11107c83c41d00e106a830016c09903f812406c011), (471,0x1fc0f105b02c408203f), (482,0xe105b02bc140091046013806c010), (498,0x12907c83a01c20b805b028012007002a81400880360148060018008), (501,0x3e41aa0c105a8264068025), (504,0xf506e83601aa0b8050026412c018), (517,0x11105b02a013007902480d8040011), (524,0x8803e41e20e806a82d8120070030012406c020), (529,0x14006002040fe04101e00e0060020), (530,0x6c029c14009904380d402a005), (548,0x12908003e41c20d505b02ac09a03c01b00c004800c), (550,0x3f81ee0f2073037c1a60b6), (573,0x2000f107403400e006f), (576,0x4001e20e807083340e006f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9102648172407b206ef08628174c0c8605c702e28172c1ef20ac104988009c0ba205dd0890813a4178a0a5f0721817840bc604ed875f826dc0bd904e9819c84484004e0501001f8084402be012b026f8197409d20083004881324027e05c901ec81bbc218a05d303218171c0b8a05cb07bc82b04126205d102ee81de409da066b040c812cc1c8607db030b83b1413e60609008b8178c0db606d7000f800dc033a10fe8276c172407b206ef08628174c0c8600270344819c4090a107b02f680a9c1d7e0ba30275c1784128205d48242c43140ba6064302e38336c090a020b015980a9c0bb205ed03818421412cd04e982e480f640dde10c502e98190c0b8e0c470472826a419b60ad70105819c4056602a702ec817b40e06108704b34137e0b9203d90377843140ba6002702e583de4158205c502e88171c0bba05df03968311c0d1a08e504d480b740ef20ad703398289c077605e301e0832140bc1015f82e480f640dde016500af8177c0bc2072d062381a3411ca09a9016e81fc415ad04dd833980eea0673003f0070808440b9203d9037781404218a05d303218009c066e0331019c817640b9a00a701598034c0942064d0319817b40bae09df06d28177c09b701650105413260b9205c702e28172c1ef20ac108628174c1262002700b4816f40992006f019b80cc40bb205cd005381e8c032a0e7b0833413260b7a02b100b48172407b206ef08628174c0c86002707bc817440b9605c702ee813240b9a0dcd03ac8177c14be0951032e8132e181e020a8264c0ac402d205c903218171c0b8a05cb07bc82b041262002700ca83af4023204b302f981a24078a0ce3016e81754228a06010263c07fc19f104b382e583de4158205c502e88171c0bba066b040c8422c1ee903c582e48172c1ef20ac102e2817cc0d120ce304a082f82007f05c901ec81bbc218a05d303218171c0b8a05cb07bc82b041262002700a58022c007e112102de8247c155605d506718206421c6068901e24052e07b2050108628174c0c8605c702e28172c1ef20ac104988009c0ba205dd019b80cc4067205d902e683e2c014e02b3048f8235415560d6702ea8034c103200df07ed82634033a018b00cc8178c0bca04b9026e8130c099608e3075a82c9a007f05c901ec81bbc218a05d303218171c0b8a05cb07bc82b041262002702e881774011607ad0890800fc0bae091f052d82aac0bda05d5030d820640e5604b1083d825440ce6066f042d834440ecd008b82e4817440b9605c702ee81734083e0a77046c80da41f25003f82e480f640a0210c502e98190c0b8e05c502e583de4158209310013817440bba1121048f81cfc1e120aab02ea8338c1032095102fc81a240ef2094102f08057c03fa0ebf010e8368c0292019d0891400e60bde05c702e28172c1ef20ac108628174c1262002702e881774007205e70280800fc0dde0e19083480f640bbe06df039381ca40e56077302f68022c185605cd00a5812cc10d202dd089b844840ef20817056b8247c0e7e05f902ea818040bfa094103b3811e41ea205e1052a8056c22520157008c83214031605e3025ac379c0bc904b382e6814040b8e05c502e583de4158210c502e9824c4004e05d102ee80cdc067205d9031f8029c0942091f06b38037c1fb605d504c68062c03320767023c8178c0bca04ab82618393a029705d102ee8172c0b8e05e7083481b7c1ef20c2b02e681cac0bda10c502e9803840296033702ec812860c7e02ab03288029c00ce00d280a5c05440256009102e8817740b9605c702f3841a40dbe0f790615817340a0203d903b98336c0e5605ed036e838640bbe06ef02e282b04218a05d304988009c10d202dd089b81de41b4e0817056b84514029605e30073806441d8e011b02f0818041cce112480a5c2b5c0bce05d102e38243c0fa603c302f082f8c2225008b801c8179c007e10690395817b40dbe06390280838640bbe03d90377817bc0b8e05c502e583de4158210c502e9824c40ba205dd08828059c0c0e008b004080384027e026d05418178c029602ab032883f0c094205cd054381d6406620437021a8285c21e602668250c41a40e5605ed0328817bc05560501070c8177c0c0e1105036f81b2c07b206ef08628174c0b960f790560817140b8e006103f481f64205a0337043e803040166112d07408285c102e049d833d80d32029705e7083481cac0bda0501070c8177c0116013f05418178c082e009101ec81dcc19b606dd03778171c0b8a05cb07bc82b04218a05d3049881764066e0a2b03fc80e640fca074702eb817341caa0435072983b140baa0ce30896807ca01171105083481b740dde050102e3817140b960f790560843140ba6093100138022c0bb20337051581fe40bae07ad02e64022e0a020e1902ef8181c02ce1105083481cac0bda06ef02e3817140b960f790560843140ba60931001380aac0ca20f8b050c8022c0b9a006100538284401a60e6f019b802ee01820e988045c41a40e5605ed036e81b640a020e1902ef8171c0b8a05cb07bc82b04218a05d304988009c0ba205dd020f80d8c14a600e302f1815e41595003f801c8179c0a0205ef02e3817140b960f790560843140ba609310013817440bba05c9001f817640176041f00a58178c01160f9301b1812740baa087d048f83f5c014e0d0d026b80f940bda04a9025b81d0c07a202ab032881dcc1dc60cdb04f68178402c20e8707cb81e0c2276093d0886837cc15ad049d88628174c004e05c702e28172c1ef20ac1049883e4c083e05d902e4844140a0205d102ee81b941cce074302f08177c02c203e5015783f5c031e09bd055583fc41f2e0061040c81d54114903e582ef80d8c083e0d0d026b817b40cc202ab032882c220117014b02f1817bc0072003f005d817640b92110502f3814040b8e05c502e583de4158210c502e9824c40102008b03728399c0e8605e102ef825ec02c2060705628039c00c203e5000980d8c225a05d706718185409170029023ac17cc103d008b8048802040115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d102ee819ac0c0e057b032e8160c0c860931001381734083e0a8702bf81f0c027e082d0555835f406da0ed8801fc14040b8e05c502e583de4158210c502e9824c40ba205dd02e480f64007e012b019c8057c09be04e902e68107c11a60759053b81a2416fa05d70335820640cfe06150754827ca09d30501001f804ac0672015f026f808440106) (ReplayFast.packedGroup 1 0x6730617007580ce422420e43052d8178c027e0417074a813a6086e07e4819cc17140b8e05cb07bc82b04103200eb08628174c0c2e))))
def a7 : List (Nat × Nat) := [(28,0x7f03e41e20e805b01c0092036), (31,0x1f20f1074038416c07f038812406c010), (69,0x12807c83841a00b605802800d00360148060020008), (93,0x8003e41820b5058028008203f), (165,0x9403e41e20e807082d814209103f81c4092036), (175,0x4001e20e807082d8140071028812406c010), (412,0x2aa03e41e20e106602d81500a0048822811008403881a00c004d02480d80600290088028010005), (482,0xe105b02bc140085024811c06c010), (498,0x4001f20e8070833016c0b504c81fc0f0055024810406c011), (570,0x4a408802400a0030010005), (578,0x2e00f107782d81600a405002300fe07103601a00a0036), (581,0x9481540880350120030010005), (590,0x5f02c015e0aa047022410e02e), (592,0xa0030014207f03e8104052019), (597,0x8003e41e60ea07403981c20d706a8308144078), (601,0xe105b02c0140084024811406c010), (602,0x7c83cc1aa0c605b02580ac036), (611,0xb804b815c08003f81c40d005001800bc04c00e), (612,0x1700a404b82300f107082d80fe071030812406c010), (613,0x2e00ce05702000fe07103601a00a0030), (621,0x17004001c40dc06c0340134092030), (622,0x76034019a0ca046022410a04c), (623,0xa404001e20e807082d8140050026012406c010), (628,0xf907883841b00d505002440c005d), (629,0xe105b028012208c02700d805c010), (630,0x2e00f907083541a00b605001fc0e2060027812406c029)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb02888084404f6079b026b813640a2a0cdd071781cc40bc6026306258281403620c38828ac4314004e05d3030a8171c0b8a05cb07bc82b0412620211003e809ec0b9a041f03298140411ce026300e482f041f2a051383038177a0a23065b08628174c004e0ebf0242839240bc1050f82ec843140ba6024d02eb8185402e602a700ee80c14003a003f00b7814040c8605c702e28172c1ef20ac104988009c00c6112103d6835cc01360ebf05d1820fc0bc205d502f180f34165a0417072d81d1c0dba04b7821a8394a049b03050280809340bb203e58376828aa049b0173015380774060a001d001f805bc0a0210c502e98190c0b8e05c502e583de4158209310013801a400c205cd01f2816841fae0f4f06b983afc174605e102ea80f0c165a05e505f881b640dba018901268294c21b103e580ee800fc00c205cd01b18107c02e6065101538196c02de050108628174c0c86002702e88177413b604d702f1812a4096e03e501e881cb416960b27021e817540a1b0de30474405ce03ba0305001f805bc0a0205c702e28172c1ef20ac108628174c1262002702f681cac02e609df03838267c12ae05df0893811040bc60061058781734027e014307d180f94103205bf04bf405ce0bda072b00ee80c14003a003f0280843140ba6064300138175c0a1202110070805cc0bb20069003080acc188a064d02e68035c083e0f5d0530817841a7a05de80b9c43140ba6064302f681424027e009b02eb81cac02de050102e3817140b960f790560824c4004e013b03818178c2216041d0030831140c9a05b702d381734083e036905308135c0bbe0b0f02da83fc402e60858820ec1c0c0a12012b00418175c0a0205c702e28172c1ef20ac108628174c1262002707fe81fe4014a05cd07908064400420ce30022817fc13120121020e81f042049050982eb8171c0b8a05cb07bc82b04218a05d304988009c1f1607ad0402817641ffa037102e640776060a001d001f814040b8e05c502e583de4158210c502e9824c4004e04ed0040807740bda050b02eb83e2c100a00a507fe8176203bb0501001f8007409da008102e2843140ba6064302e38172c1ef20ac104988009c02de0d6501828196c054e0ebf010582e8c0bc20cdb02ea80f340dca0b2d062381b640dba104f02ef8178c082e050902eb83e2c100a00a502ec807741aed05098040814040b8e05c502e583de4158210c502e9824c4004e1127050c83f0c14a609bd0205844ca060b001d001f805bc0a0210c502e98190c0b8e05c502e583de415820931001383e5c1aca04ed0040814240b9a03330182817641f2605e301598142c209e0ba3075f81754165a05e08284c1404007e001d07cb813b401ba008108628174c0c8605c702e28172c1ef20ac104988009c0f5a05d70285841440a12033302054142e0a0210c502e98190c0bda072b00ac414260b8e05c502e583de4158210c502e9824c40c8600270280800fc003a04ed004081eb40bae00dd00b783594054e0ebf082882e8c0bc2113302ea8178c209e0b2c8276c05bc0b8e05c502e583de4158210c502e9824c422ea108880acc17b40b960f790560817140b8e09df03838267c12ae05df02208178c0297065d04c540076007e016f0280843140ba6064300138172c1ef20ac102e28171c0dde03d9000e83e5c066e033100a5817640b9a021100708029c056604a106e3817b4025b0da5010540076007e057702c38160c0dde016f0280843140ba6064302e3817140b960f790560824c4004e015902ef8311c025a0ce3040b817cc0c0604ed02f0803ec0bc600ef000e8179408260a6102f683afc04220219063882aac1cba055302b1827f40b9900fb820b810c40fc9001d807d8185c0c0605f300b78171c0b8a05cb07bc82b0412620027007780614160a0c0105ef80864003a05d7075f817341a1a05ec8276c177c0d1a072d01ec814040b8e05c502e583de4158210c502e9824c4004e05d102ee8452c15fa05e303ac8173422420f208096c14040dde015902ef8311c19b6072d001f815dc02de10c502e98190c0b8e05c502e583de4158209310013817c410320a2702f1813b40bca010304c4804ac025a01570284829bc1cd205d48284c17840a0f0005057a413b60aee058301ec805bc0a0210c502e98009c0b960f79056081714082603c3022f817840b020df280acc00fc0aee058301ec81bbc02de050108628174c0c86002702e583de4158205c502e88171c0bba057b00ac81d640b9a1121027981794082603c303f28117c0bc2057f02c0807f409f60ce3040c803fc000a0df300a48178c043a04ec827dc190c01d60aab027bc04fc1d2904f382e68174c004e05cb07bc82b040b8a018b019c8338c09e30aab00958269a07870501073640ce60b9a05c702e28172c1ef20ac102e9824c4004e010300c5804641ede0fcb06cd8175c14ea05d880acc00fc0b0603d9037781404218a05d303218171c0b8a05cb07bc82b0412620027019c817cc0d120ce306598451409e205cd020f8117c114a058102eb8185402b204ef05af80f0c0baa04a30038807fc0dba007d00488449209df05e1007f807f4111501598278817340672041f04528171c0b8a05cb07bc82b04218a05d304988009c043a015100ac83e2c09dd04f1819c81a24196605c502e583de4158205f30671845140aee058301ec81bbc02de050108628174c0c8605c704988009c224204f107598247c1e12061b02ea80b1c058605e100fe813cc0fca045f06d8816040bda0149027ac08741d7d04f382f08009c0842041306198350c0bc904f1819c81a240c0e057701ec81bbc02de10c502e98190c0b8e05c502e583de4158209310013808440102012b009f8285c00c204ef02108105c14c605e28277c1764067206890659815ec0b0603d90377805bc0a0210c502e98190c004e05cb02e381f940e8e045f02bf81ac4161e0a7f02f180e640fa609b70459817b41c8e05d4819cc15ec0b0610c502e98190c0b8e05c502e583de415820931001380ce41031) (ReplayFast.packedGroup 2 0x61002d8014c0422013f01368173404160ebf05d18107c19b601fb02f081754079a0969037282cb41b4a0e8902ef8181c03660ec1086983b22003b05ef001c805cc049a05d7032980a9c0cb601dd018280074007e016f0280843140ba6064302e3817140b960f790560824c4004e05d903768143c0b9a041f03fc8257406d206dd036a81b6c0e02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8104f7815bc2111001d88628174c0072064302f78171c0b8a05cb07bc82b041262002702ed8173c0a02003f00b780c1403ba0173032d80a9c049a05d7000e801a41f16) (ReplayFast.packedGroup 0 0xfe188a))))
def a8 : List (Nat × Nat) := [(14,0x7f03e41e20e807082d8092036), (31,0x25210007883a016c0b405802a00fa071024810406c0290120080022008), (125,0x7c83c41c20d50668280122060), (150,0x17008003f41e20e806802c010007103601a00a0030), (165,0x554066024011407102e015409a049018008002200a), (172,0x2000f9076038416c0b504801f00e204901b00c0040011), (412,0x8003e41c20c805b02c015009802b814009203801b00c0022007), (481,0x3e41e20e106b833c140060), (498,0x4001f20f106082d4140040), (526,0x7e83e41e20e106082d81680a003001540a004902000d8060011), (603,0x8003841ba0da06a83041780af0500248114040), (630,0x4402000f107402d812007102480d8040011), (631,0x53819c0b603f81c40bc04d02480d801c007), (632,0x32015006802c013409203801800a4022005), (633,0x8003e41c20c805b02c015009802b814009a04901c00d8060011), (634,0x53c0fe07d038813c092029), (635,0x4a419807102e0134088011), (637,0x330150071034017009a04901c00a4022005), (643,0x29c0ce03f81b80ae0500278124022007), (644,0x4a01fa0f907882d81680a002480d8060011), (645,0x7c83c41c20b605a82400f807102480d8040011), (646,0x1f20f505a82000fe07d03881b00d005c02800f006002f), (649,0xcc05b00d802200d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169028a833040bc604af03bb81794081e065d0395800fc218a05d303218172c1ef20ac102e28171c19b601ff02ea81b941b4a0e89016d8433409da1041006e83e1417160b9700ca8173406d201a8801fc17bc0072001d02f380ac402d210c502e98190c004e003f02f6807740a1e021d02ef82c6c0bc605150288806ec0bc20517028c8299c03fe0da50372817520a33050f00b4843140ba6064302e3817140b960f790560824c4004e0211010b836540a120f8507e18449a0a2f05e7028781cac02d210c502e98190c079e10cd02768020401ba050907c28449c218e0a4d03f6817320a2b10c502e98190c0b8e05c502e583de41582093100138087c03be0a6708ba8422403fb01fd06d280f3c0bc1021d800e8179c007e05ed02f7800e403ba050f0158805a4218a05d303218171c0b8a05cb07bc82b0412620027028a8087c03be01e308ba84224043a03d30317804b20a2b001d02f3800e4007e05ef02f6807740a2a05e300c68143c0e5602b100b4817440bba051100dd817840792051700e881bb40e0601a5077583a24112e04e2828bc179c1982018d02f681cac218a05d303218009c0b960f790560817140b8e05d907c6806940a2e0f8504bb83e1c09c5051780c6805a40c860931006e804c41bbe0a8902bb83aea0a2b05ed0287843140ba6064307c182a9c01c207070284414460bde001d02f3800e40562016903bb817940bda072b00e981d2c03aa019300ca8065c0bc6115500bd806a20a1f110b003481c0c0bb1050182f383e0c09af074b02f1408760bda072b02f38171c0b8a05cb07bc82b04218a05d304988009c0a12007b025881c1c2242110b08938138c116e05cd07d183f5c148a05e3040c83c34164101dd82f380ac402d210c502e98190c0b8e05c502e583de4158209310013817240dde01dd02f0807f409ae020b010880874043e0501089081734200e037102f183f0c1f41050180b48190c0e7e0aab07064135e0b92016902e3817140b960f790560843140ba609310013817440bba062f032e8177c07a608e506e681de40b9a112100ca83acc0256102880eec17240dde016908628174c0c8605c702e28172c1ef20ac104988009c0ba205dd01e78332c04f60da503ac81de40baa05cd089080654123e0da300488082c0cba05df0346826a405ba081708a2838a2007f05ef001c800740bce02b100b48171c0b8a05cb07bc82b04218a05d304988009c007e05c9037780774043605e1026b8175c04fe10fa810dc17240bce02b100b4843140ba6064302e3817140b960f790560824c4004e01bb075f808440436021f03c48178c0a02112100ca8437407ae0da28280c17240b8e05c502e583de4158210c502e9824c4004e05d102ee817341b9a075902ef8274c1532081907c5837b40bb101dd82e481bbc0bce02b100b4843140ba6064302e3817140b960f790560824c4004e05d102ee807740bb20a2b02eb8135c0bc201bb075f80844043e07ad065e817341b9a05de826bc17240dde10c502e98190c0ba205cb02e381774079e0ccb013d81d640baa05cd05d181216042207ac80eec17240dde05e70158805a4218a05d303218171c0b8a05cb07bc82b041262002702e88177403ba05b702d3807ec0bc203cf066581d6404f605cd02ea84484032a03cb86d182e8a04f703cf0377838ec123501fb82f380ac402d205c702e28172c1ef20ac108628174c12620027074e838fc1d7e05e502f18087c081e0f6900bd407760ca205c902f380ac402d210c502e98190c004e0f7902e88172c0b8e05dd05888017c0baa0dcd03ac838f40bbe05e100d383632014b021f075f400fe0bde0039000e8179c0562016908628174c0c860027001f81b3c0dda06e5088581764162205d4801fc00740bce003902f780774014a0069001f402960bde0039000e807740bae065308628174c0c2a05e70158802940cb6016903218171c0b8a05cb07bc82b041262002702ec807ec22160063002a801740daa06db038081c0c0b9a0bfb01b48423c128a0e55026b80f2c0bc6041b0473809a404f6026d0135809dc1d7e0485003e817841d1205df03038069c0272001300758346a0797065b0158805a40b8e05c502e583de4158210c502e9824c4004e018d047f809ec1d7e048502f08128c07960f9e826bc43140ba60615001c8196c0bde001d02f380ac402d2064302e3817140b960f790560824c4004e0577026b8178c09b3018d047f83b3404da027506828338a09af058702e680da40ca6065b02f780ac40ba205cb02e381774083601e1026c8239c0bca05850134806e4054702a30148407ee0bb205ef001c8007403ba05d7032d8179c0562016908628174c0c8605c702e28172c1ef20ac104988009c0ba205dd00fd8178c049a0577026b817340ff20369020d81d6403c20935037d825141bda05e5035582064030e0e9d05ec80e3c18da05e0826bc15dc02d210c502e98190c0b8e05c502e583de415820931001381574224207ad00ca83adc060b0083009583f42049b065308628174c0c2a065b02f380ac402d2064302e3817140b960f790560824c4004e0d6502768082c1d7e01df0040809ac19b605e1058981eb400f6079b0744817940b9a037102ef8069c1f7d01fb82eb8179c0efa0d2900f18142203bb10fb032d8179c0562016908628174c0c860027003481944162a01dd002f80d8c154201fb02f182dac133a01a304f3802741fae021f00f4809e40572076f0105407ee00d210c502e983f0c149a0587003f407760bce0169032d801a40ca20b1508628174c0c8605c702e28172c1ef20ac104988009c06be0e9902b7816dc0b4e00c106ed8377c09ae07d902f18106c0b9900a582f3805a4218a05d303218009c0b960f790560817140b8e06d3036e81cb4221605df058d8181c0bc600a50893819441f860a110728805ce017600da8052c179c0dba110b039681b4c218a05d302eb800fc0bb207cb03fc802940b9a019507e0400fe218a05d302eb818540b8e05c502e583de4158209310013800fc1f15) (ReplayFast.packedGroup 2 0x1a502bb8178415120eba828ac174c004e0707038183e140bae05d9007082862043b05d3025783e0c08860aa70070824ec0e0e0f8b02ec407fe0bde0039000e8179c0562016908628174c0c8605c702e28172c1ef20ac104988009c0a2a07770288833040bca01bb02f18178403ba0a6706b2836540b0e0563082040776003a05e702f7800e40562))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdcf062283d2a0a33097702ec4145e003a05e700c68177c0bde00390158805a4218a05d303218171c0b8a05cb07bc82b04126201e7006e804c40a2201d108ba842240376) (ReplayFast.packedGroup 0 0x51b82e98190c0b8e05c502e583de4158209310013815bc0b4e))))
def a9 : List (Nat × Nat) := [(31,0x10007f03e41e20e805b0280092036), (82,0x5840fe07d038813c092029), (185,0x14008003e41820b5058028010004101e00e0060020), (238,0x2000fe07e83e41e20e806782d80de04d02480d8040011), (253,0x7c83c41d00e006402d812207f03e81e00e204f024810406c020), (254,0x4001fa0f107402d816009103f81c40de036), (255,0x10007f03f41f20f107402d80f804d02480d8040011), (269,0xf9078838016c0a003f81f40e204f02480d8042010), (270,0x4001fa0f9076035419a0b605401f00e206803080d8040008), (294,0x10007c83c41d00e006a82d816009003f81f40e204901b00d4040011), (317,0x8003c41d00cf0578280122010), (337,0xbe83f810007f03d01d80bc03e), (386,0xaa812906402600d0058028012407002000c8054014008), (485,0x55406402a010007f03e81c40d0058028012407003001780a4014008), (578,0xb882a00d003501800a4032008), (619,0x2c00e006a02d810006102f014006c020), (620,0x15501f80c805402000fa06c03401840aa05002480d40600290120044014008), (640,0x58028010007c838019a0b604001f00e205e02800d8052020), (647,0xfd07c83c416c0a003080d8042011), (648,0x5801fc0f907883a016c07c02f012406c020), (650,0x1fa0bd05b02a00e206102480d8040011), (651,0x5042000fe07c83c41d80e805b01f00aa04c02480d8040011), (652,0x14006002d810003601a80c0052020), (653,0x1e20c105b02d015007103081540a004902080d8040011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b300b482c440baa05c3005381734083e0fd70054819440cb605c702e28172c1ef20ac10498805ec007e05dd02e4835941bbe0dcf075f8082c0e8a05e10141802dc199e021700fe80bbc05d2029e810bc17240baa10c502e583de4158205c502e88177419ba04a9013481da404d60dba80fec1e3c0eb60355056781674035306fd0674405060bb20651032d8009c218a05c702e28172c1ef20ac102e9824c40566003f031f8179c02d2005f058a80d8c034a00a707eb805040b920dcf00fe8376c0bc602ef020d82a6413fa031503c78205c0596100e80a0c17640ca202b302f38017c004e05c702e28172c1ef20ac102e9824c4007e036300b48196c162a063f05888175402f605d102ee81d6402820745005b8086411ba097d038280b0c0435014182e5817740b8e05d103ac8179c02d20f79056081714042e01e700a083afc1dca01f102f08178c0bbe02ef00d382d640eea0e9503dc40696004e05d908628174c0c7e02b300b482c440baa0651002f8171c0b8a05cb07bc82b04126205d102ee801fc1ca20a0b04f781d641d7e062d030b8178414220d35040c405ee0c7e10f6801fc174c0bb20039831f806a2003b05ef02e3817140b960f790560843140ba609310013800e40c86001d02f380ac4007e0503027c817640bda01a500bd806a60bae0c450506405ee035210c5001f8140c003a05e702f7800e4056204f902f6817640ca201a5002f8126c091a01fd018c80c940b9605dd02e3817440eb2002700b48174c0c860b11032d812640b8a0f790560824c4162a0363015e802dc16d600d501c28178c02f601e70070804c4028206f1017780a6c0eb60a9d00f840af60b9605dd02e3817440eb205d508628174c0c8605c507bc82b0412620027010c81a240436097d016f8158411b9021b82e28172c1ef20ac102f98338c0cd202b100b48009c0ba205c708a280b1c0bc20be30679408660cd60819015e8185c068e075f03648187c1bf60a23030181f4203fb002702f3805a40bb205d3032180ac4162205d503288017c0cb605c702e28172c1ef20ac10498817740b920d6504de8377c1b0a0ebf0622802740e8a05e1058a802dc199e01dd07a08294c06aa081902f180bc40c2e0bce80eec1a7c13ae097c80d4c17bc004e003f027c817b40072001d02f3805a40a0605d908628174c0c8602b100d282c440baa0651002f8196c0932048d024d8171c0b8a05cb07bc82b04126205d102ee807740b920d6504de83ce41bbe0d85075f8082c188a009d07eb81d140bc200b701418333c03fa075506ed8178c12be02ef020d8294c035209fd018a81a94206a097c80fec13e40bda050302ec8194415320f6300fdc1e2c0bc501dd80d2817440b9605c702ee81d6412a2051702c3815dc18da01fb02f0406960bce05d102e58171c0bba006b003480194043605c907f981732007f001d02f3800fc034a006b080981762034b003f02f7800e4003a05e70158805a4218a05d303218171c0b8a05cb07bc82b041262002700ee817240dde021902f681cac03fa02db010e80f4c0bc604a301eb8082c0c5e0633032e8069403c601e7003d83e140a2205d704ea812c41f4a0365047c8138c0d42047902e68017c014e039a823cc175c0ba205cb02e381774065e031902ec83ecc01aa0479043e414460ba607ad028c811de065e05cc80d2c00740bce018d02e480f4c0d1a05ed039581bbc0bde00390158805a4218a05d102e58171c0bba051100e8806ec034a05e101dc8357c08ee03c103b682db412760759002f40f5e003a05e70013843140b8e05c502e583de4158205d30498800e40bde003f00ee808640bda072b02e480b6c043a05e300c681bbc07a604a3034680ac402d205d102ee8085c043e0f8502888330403a201bb00d28178409c60d5f023b81db205b701fd03958179c0562016908628174c0c86002702e583de4158205c502ef8197405b605e300bd812bc04160217010f83e14177d01fd8377807f205b7065d0377805a41d9e0cc101eb8087c0259021982e481bbc0bce02b100b4843140ba6064300138172c1ef20ac102e2817440b8e05dd032d808640bbe02db03be82e1c1d9e021f040c80f5c0ef20ebf05d181a2405be05e1028dc0b1c0ba902db82f3843140ba605cb07bc82b040b8a05c702f1805ec071e0fc1040c83f0c0bb2032f01b68173405af00a1082b408660cb606ef02f380ac402d210c502e98190c004e072d034680f4c09460cdb010580864043e0ee502f1805ec03a201a700ff405ee0bce019300bd407fe0e5a05e700b48171c0b8a05cb07bc82b04218a05d30498807441e6e08d1056a80e841d7501dd801f817bc0072001d02f380ac402d210c502e98190c0b8e05c502e583de4158209310013807740bda065b00ff81bbc0b0e0577016d80b5c0a2e072d02bd8128c19b6020b010c8087c1dca05e300bd83cdc1d760573056a4145e0aee0587032d8179c0562016908628174c0c86002702e583de4158205c502ef82c6c0c0e01a700bd80e3c03a20ce30256c077c049b01e905f4405ee0bce019500cb8061c02f605e480ffc196c0bce02b100b4843140ba6064302e3817140b960f790560824c4004e0d65027683afc1746020b00ef817840baa0cdb077281b940bc6024d07448175c0bbe01a706b180744149a104c80eec17bc0072001d02f380ac402d210c502e98190c0b8e05c502e583de4158209310013807fc0cb6058906b283afc1746020b02f08175419b601dd037283a240bbd01ff8862800e4003a05e7028a81cac007e05ef0158805a40ba6064302e3817140b960f790560824c4004e01ff02ef808740bc6018d028b812b409c60a4500e88087c03be01e908ba842240aee03d304e28369419c60c250105412b60bc6018d08628174c0c8605c702e28172c1ef20ac104988009c096204a502568175c0a32051b028e80cbc1a4205cc828ec1bb40bae072b08628174c0c8605c702e28172c1ef20ac104988009c09da008103d6820140b9a036d054980c9c1f51051b80b4843140a35) (ReplayFast.packedGroup 2 0xf790560817140ba205c702ee82804148208a502f28178c18c20818810cc107c014e00a9019881d64199a0a87046c81d1c126e045f052080c3c114a057f02c481ab405ca066b063e82bf4089501fd88628174c0bb200a702e6805040566063f0013817440b9605c702ee805a4162205d500fe8160c0662075904a8407f6004e05d908628174c0c7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x923072540b7e0bb20651006e809ac0e8a0283013381e2c221d02db80b782b040cd6081902fa82fb4059a0617030183784106e0a4906ee40af60b9205cd020f8009c0b96) (ReplayFast.packedGroup 0 0x189c0c7406260b7302288119405be0af90629818340bbe))))
def a10 : List (Nat × Nat) := [(14,0x3f81f20f107402d8092036), (28,0x30016c0b405402000d004101b00a4040008), (31,0xc005b02d015008003400d8040008), (160,0x3e41e20ee07003401900c005b02c00fe07d038812406c020), (189,0xc005402000d004101a80a4040008), (210,0x3c41800b603f81f40e206102480e006c020), (212,0x1e40bd05b02d4166032), (238,0x1dc0e006002f817a0af050824005c020), (253,0x2f80fc06a02d810007d03d01b0078036), (254,0x1f20f107703981c80d0064030016c0b003f81f40e206102480e406c020), (255,0x1600a403c41c00d5068033416c08c04001f40e2058026012406c020), (267,0xfc07c83d41e20e607202f816c0b504802000fa07a036014007803601800b8040008), (268,0x8003f81f20f107083401840b5058028813209204882280fa0710300104072029), (269,0x16c0af04f027012208f04281fc0e206c030812406c030), (294,0xb0844019006802c01400920300100044018007), (350,0x3e41c20c805c02d816a0a004802200a004901b00c0040018), (363,0x1f20d506082e016c08501c80d8052019), (365,0x15f819e0c205802bc1500a2049024011408403f81c40de06c0340124078030014808002200a), (367,0x2220fc07083741800b604001fc0fa06f03600d8060020), (393,0x4001f80ec07083601a00cf06103001700b605a82c015e0a4051028413809904a024811408804302000fe07d03781b00c005002480d80600290100060022008), (571,0x1820b6050824406c018), (598,0x58419006802c01400920300100044018007), (648,0x14009402d81500a104882000d003601a80c0040008), (653,0x19e0b6048823c06c02e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d10827817bc003a046b0236811bc08d2014100248107c0ca205c702e28172c1ef20ac104988009c0bba016b00b38058408ca05e1048e8175410fa00d5006e839dc19c605f3051281e541905013d8013843140b8e05c502e583de4158205d30498800fc0bde001d0235811b408de046900a08086400920363020f817640ca2017b031f817440bba02ef025c81dd41856013d016f80b6c0626104f088d80f44063a046505e08067402ce0161057780ee40bc20ae301df83b9c093d019d88628174c0bb2063f02e28172c1ef20ac100138171c126202190328817bc003a046b0236811bc08d201410024817440bba003f01b1812e402f602ef03ba830ac027a02df016d80c4c223603d1020f80c7408ca0ae504de83f5c0f1e0acf06258100c08a20ac901ff81784073e019c818ec171c0b8a05cb07bc82b04218a05d304988009c031a016b03cb82c1c213208188189c15f4150d02df879c8156c150d02db809e817440bba05cb02e3817bc003a046b0236811bc08d20141010c801241ef20027086281714158205d30498800fc06c604b902ec805ec05de077506158107c0ca2063f04af80cc405b6078f07eb835e401a502db82f78007408d6046d0237811a4028202190024804f4004e10c502e3817140b960f7905608174c1262003f02ee80d8c0ba2095f01988176402f60a51020f80bbc097203f9039d8238c11de077506158194418960403020282e1411260ae3033981bf40cd6081901aa803d40d9a0c93070b80f440bc2046500ae806761ece0e86809ec17440bba05cb02e3817bc003a046b0236811bc08d20141010c801241ef20027086281714158205d30498800fc06c604b902ec805ec05de077506158107c0ca2063f021b810c40bbe066100b38181c01be00a707eb81e3c159e089f00ce80374027a074503e1821f4016600b7007581b940ed207670361836cc19c5019d85b28314c0fc100df831f83712009305d903288009c218a05d302e3817140b960f790560824c402f6003f031f8176c0b9e05d102ee81734014e0f2900698037c01c2027307ed8247c1556007b039f8359c1e12019100ce8062c033205d50671820640c5e0619003a801240bc605e5037280bdc097202db016f810dc173a02fb81338096604b6025906eb40b7e0dca095301fc80e8c07c6011d047181d9c07b6049e816dc1cac0e0e0433059b8139c18420723042440866004e10c502e3817140b960f7905608174c1262003f00a0817640c7e001d0234811bc08da046b02e8817740bda072b04ea812c40e0e04e3010c8277c12ae043f02ef8178c109a00e7016d81734014e01a500c88056c1fb605e103d28247410f902db830782aa401ce002702e98171c0b8a05cb07bc82b04126205d900bd800fc0c7e05d102ee8107c06c608a1018e819ac15860ff5017d806940f56031503ac83cec17d902198013843140b8e05c502e583de4158205d30498800fc0bda04b103958007408de07070271811ac08d205dd02e882754109605d900bd8050408da05ef02f382914043203630450819ac050602df03ac80b6c079e03d302f08177c1db60e9d06f281d6c0bca05e3037b83804175502df82f3817440bba05cb02e38009c218a05c507bc82b040ba60931001f8176402f605ed0450819ac0506081901b1812c40e56046f03838138c148a09d5031f811b40b92007f05f683edc1b820b2107eb8077c032e018702f1807541f5e05e50177806ec0382071d039082a3c0f3205e0816dc17140b8e05cb07bc82b040bda08a1040c817440bba066b01b1812c40e56046f03838138c0bce0a450235811a413aa084b02368009c0dde0dfd038e8228c113e0e01039c81d6c14a20edb02f182c841351028387bc817440b9605c702ee805ac02ba016302e4817840bbe06ef03ac8355a043305e700a0843140ba605d9031f800740bde05c702e28172c1ef20ac104988009c0b9a00a707db8065421e20fdb077a807440f4a05e101ee837fc10f9014188628174c0bb2063f000e811a408de046d0235817bc0b8e05c502e583de41582093100138125c092a04910159800fc02f6014102f6812c40e0e04e3010c8179c02d20a45014181734014e10f103f640a0e0bda04b103838138c0bce0a4504ea8171c0b8a05cb07bc82b040ba609310013817440bba08a1033582064050605df010e833bc0bc60b2102e480c641351028381b1817b40bce0a4500b481c1c0b8e05c502e583de4158209310013817440bba065d0075818241bca05e3055380bbc08360447009c82134027a0f25017d83bba0433002702e3817140b960f7905608174c1262003f02f6812c40e0e04e302ee8174413aa084b02ec805ec13be09570220810fc0bbe05e304268197402ca00e7034a8183c155201a502e68107c06c608a10571819ac158601fd879e827f2034b00a700c883ca4022d01418013843140b8e05c502e583de4158205d30498817640bde02b3001f8007409120495024b818fc08de046d032d81944028201fd07288282c13de01a5006f8038404e60ebf03168185c123e073f06b38178419c6081902ea801dc043205cd002182634033a018b02f18179409720b2501e1811440bbe046500b2806cc08660ef101058099c064202c701418217a043310c502e983de40b8a05d102e58171c0bba021700b2805bc0bbe0a3102e44085e01ba0ac1049883bc406620759084b407f60bde001d02368125c092a048900a0817640ca2065b0013843140ba605c702e28172c1ef20ac1049880acc02f6003f0248818fc08d2046f0235817440bba00a9005381734083e01fd010c8172402de0b1106b2817541d7e020b02f080b6c0cd208a1035d80ba40626066d01b28037405be074504b482bb4016e02830194826ec042e06fd046e40d9605d2066902e4805bc083e0491024a8125c08de05c702e28172c1ef20ac108628174c126205d102ee83a8c1b760f6102ef82bbc1d360ae5063f82caa062705c902e68107c0bb2063f02e3817140b960f790560824c40ba205dd015e80ca40625) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46900a0808640092041f02ec81944004e10c502e3817140b960f7905608174c1262003f031f8413c223603d105858067405b606e5048e8127c0bc20cdb082482d141c7e097b0743837cc19c60465009383d9c01de0b490189c2b240bc902db82ec8172c1ef20ac102e28171c0baa087d04c383062033b10c502e9817640c7e013d02f1808642236) (ReplayFast.packedGroup 0 0x18ec185c17b9019d809e8178c0bde001d0235811b408de))))
def a11 : List (Nat × Nat) := [(36,0x10007c83c41cc0e407083201800b604c02000fe07d038012406c020), (111,0x15501800a804502000d005002080f0070029010004401800a), (158,0x3f81f20f107083541800b6040012406c020), (160,0xfe07c83c41800b6038812406c020), (206,0xfe07c83c41c20dc06002d812008002480d8040011), (210,0x1900c005402000d005502801240880410148080032008), (254,0xaa80d806602e016a0a004c822810e06c02e01540a004d00c0030014008), (267,0x2bf05041c20d006102c01500a204c82481140850280124070030014808001800a), (268,0x1fc0f9078830016c08003e012406c020), (300,0x7a01fc0fa07b03c01d40cc06402a0108068022), (321,0x7882d81320870308144092036), (365,0xfe06002d815c09004001400780360180080022008), (367,0xaa80f907883841b80c0054026410006802080f005202000c8044014008), (381,0x17c07e03d010007f03e81e00ea06c03301900b805402100f0068022), (393,0xe106f82e816c09c04902280ac036), (398,0x19006802c01540a00490148050022005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x457058f826dc15e2041f02f18177c1b3205cc80cbc1cac0f9200d5015580cdc1ff90141837f80cb4087e0a2b01558267a01ab07c90273810cc087200bf888d8178a0093001d0234811bc08da046b02f78171c0b8a05cb07bc82b04218a05d304988009c0ba205dd02ec818fc02820049015a80aac017e05e702f681cac01b209d5025881c1c133e09df04ab8212c087e05df02f1821340d2a0197048e82f0c070e02ed006a80c8414fa042100c882cac0b99032182ef8179c0b8e046f048e82f0c05da016701e68115c01ce06950236811ac218a05d300138172c1ef20ac102e2817440bba06ef00ce80b140642088d04f6811c40f5e0b1f0335820640e7206870210813540c2e0acd05ed82f7c0eb60551064b40bb608ae05d102e58171c0bba05c9037780b140642088d05be81e1c0f5d019782ec80aac0bda072b0013843140b8e05c502e583de4158205d304988036413aa05d102ee80ad40bce070704cf810fc109a095702f18277c0bbe00bf031f8178401aa05c9019081bbc07b20b310774822e412a202c303ac80b740b9a068900538390a01b305d902e98175c1f1600e1062d403560bda072b02f3843140ba605d9031f8009c0b960f790560817140bbe0607006a8086419c60197006c817cc01d605cd022083d34138e05d6810cc05840bda05d3031f8171c0b8a05cb07bc82b04126200270002803fc1a760081009383e2c1312095702f140366218a05d902f3817b40e5605df006a8181c02c205d3031f8009c0b960f790560817140b8e0ce3030b803ac032e05cd00538281c142200d9009f82e32032f05c502e583de415820ce302f98171c102e05e701ec817b40e5605d908628174c1262002702e881774083e033103ac82a1c18a2043f02f183994032e05d706358316a032f041f079f8275201ab060700b0817b40ba6063f02e3817140b960f790560824c4004e05d102ee825c40102012707c5824cc13aa070704cf8255c0842084b021f8178c109a0e5d05a281a540b9a0817057180d8c1e7609fc8024c43140ba605d9031f817bc0b8e05c502e583de415820931010c801240bce019700b5803540bbe01a701768178406cb116106c540bb60bba001d023481744218a05d9010c81944009205e7002f8009c0b8e05c502e583de4158205d30498800fc032e00d502ef82ecc0bc602ef00bd80d8c02d60661058a841d40836078f05678238c113e0141031f811bc08d605ef04f6806741bbe02db076981d140dca06c30075802cc016e02ed0671406760dde03cf024f40356009205e700cb805ac004e10c502e3817140b960f7905608174c1262003f02ec808640ca2005f01b1805040c7e001d0237817bc0ba205dd00ce81784063a05d5043e80b6c01aa075900f38038403e2032980538247a063b06e507cd40676009205e700cb805ac004e10c502e3817140b960f7905608174c1262003f02ec808640ca2005f01b1805ec0282063f000e811a408de046d0235817bc0ba205dd074e838fc0bca05e3020780bbc09720a5105cd81cec113e019d079c80b6c1e320e87037281b0c0ece01df0059802dc068e01f101a581da40cee02c1803b8205a033b072d02f3805ac0b8e05c502e583de4158210c502e9824c40ba205dd037781d6407a60aaf024f819ac1032076707bf8180c207901978862817640432065100248179c00be014102e9818fc003a046f0236817bc0b8e05c502e583de4158209310013817240dde019d00cb8106c082a05e302f283794034601b902ef8075c15c201e9043e83aac2135019d82e5817740b8e10c502ec819440bce005f02e8817240eb206ef0013817141ef20ac102e9824c4007e036300bd811a408de046d0235806740bc602ef025c80b040bbe016305ac841d40f1e0acf044f8238c063a05e101e782782063b016300d3806ec1b1608c900f4818241c56011c8160c009c218a05c702e28172c1ef20ac102e9824c4007e05d900bd8178c14a204b90177817740ba205c903ac81bbc0bce063f039680f4c17360b6d05578127c0e76066b066d827b40ece02830160819fc0bc205d50449806541705019d82e481bbc218a05d903288179c00be002702e98171c0b8a05cb07bc82b041262017b001f837940bbe072d01e981a34093e013d07eb806740bc2015d071f406760b9605dd02e3817440b920759037780d8c1ef20d570238827b415ae076b017482d3a027b05cb02ee8171c218a005f02e8817240eb205d302ec818fc0b8a0f790560824c4004e0f29006983aac01c205e1048f82dbc0ba90049810c8009c218a05c702e28172c1ef20ac102e9824c4007e014102ec818fc003a04690237811b408d605ef02e8817740092041f009e8178c033a05c9046980f6406620a77034481a34014e0e4302ef40676027a05e30013843140b8e05c502e583de4158205d30498800fc0bde001d0235811b408de046900a08086400920363020f817640ca2063f02e881774063a104f088d80f44033a09bd016d83f5c0dca091d024f8178408e6076705a2825ec0ed60ce3009381e3c01de0b49026181792033b002708628171c0b8a05cb07bc82b040ba60931001f817bc003a046b0236811bc08d20141010c801240bb2063f009e8178c063a111b0585806740852104f01b18107c0ca2017b02e88177402d6016102f082cac123a05d5043e8035401ba0d79073b83f5c19c6081702f9803bc18ee02f1077382d441c2d031d820f843140ba205cb02e38177407b2033103ac8069402d6016700b08117c0bbe05e1039683204165101a582e5817740b8e05d103ac8009c0b8a0f7905608174c1262003f02ec80c74114a089d02ab80692063b05cb02ee8171c0ba207590013817141ef20ac102e9824c4007e036302ec820640c2e0603007782ea4034a02df860082a6c0bc9019d809e8178c004e10c502e3817140b960f7905608174c1262003f02f78007408d6046d0237811a402820219002480d8c083e05d90328817440bba02df00ce80cc40eb20a8706fa82294061e018d040c80bc40639) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaa302ef833840bc606af04468390c03de0b7c80cbc1bb40e560141025881bfc06be05d102e58171c0bba110500cb8212c109a032306cb82e4c145605d5006781acc056a02ed82e28171c0b960f790560843140ba6093100138247c0102110501768178415e2000700b0841f205db069508828171c0b8a05cb07bc82b04218a05d304988009c079a) (ReplayFast.packedGroup 1 0x33e0ba205dd00a08065c0b9203d9019b8365c1456063f015980ad4055600cf059d82cc4136e))))
def a12 : List (Nat × Nat) := [(36,0x7f03e41e20c005b012406c020), (95,0x1a80cc05b02400fa04901b00c0040011), (103,0x55408003f41f20f407883b01cc0e407083201820bc05c02d816a0b0054024811408103f81a00920360148080014008), (106,0x2000fd07d03d01d80e105e02d812004901b00c0040011), (108,0xc005b02d015007f03400d8040008), (158,0x1e20c806002d8118080030815409203c01c00d8040010), (206,0x4001e20ee076033c122070), (210,0x7c83601900c005b02a014009904882000aa05002480d8040011), (268,0x4001d80e106402d815007c027813409204101b0080022007), (352,0x155014e08a04300a404e00a), (367,0x3e41900c205b02d41440a004c824812208a04201a00a004902200d804801800a0030010005), (374,0x2000fd07c83c41c20de06402d814009f04e018009203801b00bc040011), (398,0x2000f1067833415e070), (404,0x15502500a804501a008202f0148064014008), (434,0x2aa038019807f03e81840b805002781340920300100044014008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32102f080584121a0b4500938338c102e0c85019140c860b9210c502e98007408de004903768005c1456063f02f18413c019e05ed088d80f440bde035f037f817140b960f7905608009c0b8e0931074c83954071605cd020f82c2c0642049f066d80aac08da046b02e881774123a05d504f6812a4065a016b00b381d1c0f060c3501e181164077e06f50378817941c260b75026280a3405320a19046e80d64144a06d701dd40cb612620e4106718205c0be60323830b83d94196d032182e4843140ba6063f02e3817140b960f790560824c4004e02a702d783c6c0ba900178067817b4009206ff03768007408d2046f0236811ac0bde05c702e28172c1ef20ac108628174c1262002702e881774066e033302e481734220a0017025c812a40ed605e304718446c032203d100268178413da049f00b780a9c160e05d5040c81b0c032f06bb067b4013602c2090d009383972002f0049019b81724220a0333037f80d7c003a046d0862801340bbe072d08628007408da004901af81bfc066e033302e484414009a05df02e680cb4064600cf02f681bb40bde05c702e28172c1ef20ac102e9824c4004e05dd00cb8005c01aa0431037b81bd40bc607b3073280644071605e10690821f40166047d066780d62002f019708628007408da004901af81bfc066e033302e484414009a05df01e881734065a03230067817b40dda046f02f78171c0b8a05cb07bc82b040ba60931001380e14068e001701cd822cc0e2203b9039e818340d1e0011040c80204024e0617007a82aac13861110800bc17240b8e05c502e583de4158205d304988009c014e038b005a802bc002e069b037c80c841ecd034780b78058405db091d02f04005e0bbe05c702e28172c1ef20ac102e9824c4004e05db02e7817440bba061103888233c0772073d0409818340d1e080f040c8206c0c2e0aab007a82fec002e081e80cbc4314003a046d002480d7c0dfe0337019981724220a004d02ef80f440b9a032d01918033c0bda06ed0234811bc08d605ef02e3817140b960f7905608174c12620027017680e14078e07b300cb80e2c0d3600b302018020412f605e1023e834241ec2034681e3c431408da035f037f80cdc066605c90882801340bbe03d101968171c0b8a05cb07bc82b040ba6093101bc822cc0806008104bd8178408fa09bb01d583d84078d04038862811b406be06ff019b80ccc0b92110500268177c07a205cd0196811bc08d605c702e28172c1ef20ac102e9824c4004e05d102ee81eb407f20819030b82aac080600ab020b8268c082a02f9021581b240dae0359039b8227c0ece09c88215c17240b8a05c702e583de41582081903018177c15d20ad502f080e8402c211110486410560eea0acf01dc80ec60762089e8201c177c0b9a05dd02f182894195e03ff83ba80ed207f31047035d80f5e0cea03548026c17340b9205c702e28172c1ef20ac102e9824c4004e05d102ee8059c12e2004d00408049c0f5a003b035d81dec06aa05e3017b8410a00770ac10498825c4024e00810335820640c2e09a70555800ec1dc10385802480cdc0b921105019981734065a03230067817b40dfe035f03768007408d2046f0236817bc0b8e05c502e583de4158210c502e9824c4004e05d102ee817541776038b01cd82f640de20385004081eb40eb60359030d81aec0cd6081903018007c191a0ee104158177c07420a3c81c2c012406be06ed037f8007408de05c502e583de41582002708628174c0b8e093102f78033c0bda033702e480ccc0b9a110502ea82eec0716039b0153811a408da046b02e88177418320d5504bd825c407b605e1024f80e1413d9038b805380e1e1af20e6e81c2c177c066e05c9088280ccc0b9a0323037f80d7c004e05cb07bc82b040b8a05c702ee82f6419c20351019082064070a05e3051283ab4147a079c81c2c177c0b9a05c702e28172c1ef20ac102e9824c4004e041708a5811940dae045101ac8179403160d328190c2124208d02ed802480cdc0b921105019981734065a03230067817b40dfe035f03768007408d2046f0235817bc0b8e05c502e583de4158210c502e9824c4004e045b006a8065c07360e4501bc81bc40baa02a7024f8336c05da016702ef810c40bc60191069081d6c06230359035d83ab205db05d502e48171c0b8a05cb07bc82b040ba609310013830641c82008106718205c0f5a05f3030b8180c0eb60db7000f8178c1dc202b382188177a054f02a700b7835941745019782e481bb40bde10c502e98172c1ef20ac102e2817440bba038b0053835e41cde087d005981b041332035103b381da4093e059701a5403560b9205cb02e381a6c0f220429005f4033e009206ff000e811a408de046d0235817440b9605c702ee81cac09620197006780cdc065a05c904268441401a900cf800e811b408de004900cb812c40e5606ff01af81bb408d2046b07bc817440b9605c702ee8365c145600cf02e480f6403de084d05518139c0b3e0433021581d240de206f303ad80d641a16058b036b830ac191901ef821f83322019f10c502e98007408de00490376828ac0c7e05ef01af8365c1caa046d00cb811ac08d200cf025881cac0dfe05c702e28172c1ef20ac10498807bc0d26043f05ec8267c0ca205b902cf815c4123a05e100b08243401ba07d902e68202405ca077480f7c17440b9605c702ee8213415460571006a4065e096206ff01af81bb4218a05d302e583de4158205c502e88171c0bba0697034880c8c17260d970515817540d5e06ab0359818fc032e01ef004e8029c0b9a041f045080c44062a081903ac80bbc05e2061702f182f3c07b6016b022f407be0646069102e3817140b960f790560843140ba6093100138247c05da008102b68354a032f10c502e9818fc0b8e05c502e583de4158209310013817440bba05c905be80f640eb202dd02e6818340d1200a7040c812cc1e9a09bf00a0c007c0ee900cf825881cac0dfe035f03768171c0b8a05cb07bc82b04218a05d304988009c019d) (ReplayFast.packedGroup 2 0x2e5033582ed40895032182f780124003a046f03768005c1d320e5508628174c1456063f0067817b40dfe05c702e28172c1ef20ac104988009c0b92038b02e680c8405de04b9065b82b5c1e8203868190c17140b960f7905608009c218a05d302e3824c40bde00cf02f680124003a046f03768005c1d320e550515818fc0b92038b02e6811b40bc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfdb03d682aac0322081901c2c280c0bc50359831f8107c0eb203230787829dc10320f0303ec80cb601c20aaa8191c1d64083e0a2902aa81d1c194a0d810466822940ad6) (ReplayFast.packedGroup 0 0x387889081f6401c2))))
def a13 : List (Nat × Nat) := [(11,0x1fc0f9078838416c0b5050812406c020), (29,0xafc0c806102a014409204802281080680268124060029010006402200a), (38,0xaa80c804802280d0055027812406002000c8044014008), (103,0x1fc0fd07c83c41c20b605a812406c020), (106,0x7083741740b604f027012007d02480d8060020), (160,0x7a02e016a08d01a006402a005), (203,0x3b019a0bc05a82c0154085), (247,0xfd07083401840c10510274122010), (339,0x155015009003f81f40e206802480c005e0290100044014008), (345,0x1c20dd06a82d8098036), (374,0x10007883b01c20b605781c009c036), (392,0x7a03501780b805a82c814209804a8154068019), (400,0x1fc0f9078838416c0b5048012406c020), (401,0x8003f01f20e106803081820b505102801320920488228082011), (406,0xa082a00d004901c00c0052005), (419,0x2000f1076038416c0af028812406c011), (428,0x55408003f01f20e106803081820b505402881400990490244114080034012408203e01e00a404000a), (450,0xf905e02e016c0b5042815006c034), (451,0x2aa03e41e20bc05c02d816a0a80500260114080034012408203e01e00d80600290100064014008), (453,0x155015009003f81f40d004101f00c005202000c8044014008), (472,0xf907903c41d20db066832c1840a2), (491,0x7a03141780b805a829010a034), (508,0x7a03b01b80d005e02e016c0b5042813006c034), (511,0x3d01d80dc06803341880b805a8250098034)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d0237805740bc20f9b02ea817bc06be0bbb02e88177408d6072d000b8067413da04a9066d81a3402d603dd02e6806540b8e05c502e583de4158210c502e9824c419c2088d0335820640fb60eb906ab80c7c0656067905ec81bd40de2075b000f83abc191a04b500dc8386c20c2033c81bec13140519033d82548268c026f03e705ba4005e0bce05cd00ca81bb408de046d02e3817140b960f790560843140ba60931001381724220a016b000b8175c06be06ff005a802041ade00a7089080e6c1f4e06a7019e81a74026e02a902ef8069c1f6d013780138179c032a10c502e9811b40b921105005a8049c149601df00b5811bc0b8e05c502e583de4158209310396845b4038a01bb07db8178407920137085b402d60b92016b00ca8171c0b8a05cb07bc82b040ba6093100138435c00830dbb05cc818b40f6a007c800bc24c401420f6f081382e62001305c702e28172c1ef20ac108628174c1262002702e881774002e05d7000481724220a004102e6802840f5a008300408453412f6097102f18177c18aa0431084c819ac10320bed0301834cc021e0f4c8020c00240b92110508628174c002e05d7030a801240dda001d0237811b40bde05c702e28172c1ef20ac104988009c0ba205dd020f80ccc06d200b503fc82574128a06c7037d817b4008203cd01ed80f44090e05e102ef8446c121a05e3004083df400fa02e3065b80c54102e06ab0038801dc15ee0bd88171c2b04217602eb033583b841031004182f78007408de0049000b800240b921105020f80ccc06d200b5023680b8c008100b582e48171c0b8a05cb07bc82b04218a05d304988009c1f160c4500408038412f6097102f08177c0e5a00b505308374c0bda03798658839541cdd004181b480ccc083e05c90882843140ba605d7030a81bb40b8e05c502e583de41582093102e8817740ff20041036e81b6c0e020315070a842ec0cd60819061883b840bbe0e630218835ac08cd02e3802480da40666041f000481724220a001702eb81bb4003a046f02e3817140b960f790560843140ba609310013844840f5a0d790040825ec12e205e102ef80b8c0ff2094506bb81c041af60f5301be8175205c7072d0199817bc0b22058f048e8298410fa0e6f02f6402d60b9205cb07bc82b040b8a05c702d783554123a05d48020c0da40666041f02e4844140dda05c702e28172c1ef20ac108628174c1262002702e8817740ff2095d04a2835dc0e0206fb02f681aac02d600d5023382b24137605e505b9817840ec60bec8004c005c009206ed000e811bc218a05d302e88172c0b8e05dd01ec80cdc0012041f01b481d6400360c45089081fe4128a0d770853825340dba06db037d81aac0b0602e305ec80d141661001b837680cdc0bae036903cf8172c0bba05c702e881d64083e03d908628174c0c2a05c507bc82b041262001b00408026c0082094d06c0842ec10b200b50335820640cfe09f305048177a016b041f02e5817740b8e05d103ac8360406d2033701ec81bb411b205c507bc82b04218a05d30498837b41d4605e302ef8318c046205ec8020c02040b9605dd02e3817440eb205c507bc82b04218a05d30498801041d8a081907518317a008305cb02ee8171c0ba2075901b48107c066e03d902ef81cb41fee0e070346815541cc60e60800dc175c0b8e05c502e583de4158205d304988009c1f1608050853400260092033701ec843140ba6001702eb818540dda001d02378171c0b8a05cb07bc82b041262002702e8817740b9a11210004819ac1032001b005a83e2c0f5a0805048f8189c096607db02ea820740db6068b00208419c0842035983a38394a016b05cd000d844840b8e05c502e583de4158210c502e9824c401060ec508a68419c0bbe00fb02f1400260092033702e68448407b210c502e98005c0bae061503768007408de05ef02e3817140b960f790560824c40be60ce3005a80e1c0bda03bf02f18105c06b2019500c58117408be0d7702f2810d415920451026981bec0bc2039908468395406f205d50048818ec00e2000904b740d660bc605c502e583de4158205f3067180cdc0b9a11210376811a408de046d02e3843140ba609310013817440bba0359036e81cb40e4e039902ef8260406f2008300958256400860e7b01d1c17fc18ad037982f181a24066e03d903768171c0b8a05cb07bc82b04218a05d304988009c100a091f05e280b740baa066f033980b0c06f2111881acc178c0d12033702e68448407b206ed0237811b40b8e05c502e583de4158210c502e9824c4004e00f704028247c078e0bc5016e81754073209450337819cc058606fb02698446201ef05c502e583de4158205f3067181734004e008300958256400860e7b02ff8046c01ee03a301ac40f1e07b210c502e9818540b8e05c502e583de4158209310013820141d66091f016e82cc4068a05d481dfc06441a55038782e28172c1ef20ac102f98338c066e05cd089080f640dda04690237811b408d605c708628174c1262002702e8817740e560703051b8259c09aa04d301c38178c222a019108a68020c02520f2681c3c10cc0fa604e705d08119a016b0049019b81734224203d9000b8175c0b8e05c502e583de4158210c502e9824c4004e0f8b0041845340bc600b5039580c86187a00cf82d9826da016b05e308628174c002e002702e3817140b960f790560824c41f16026d00708175c0c9a063f02f98338c00920337089081bb4003a046f0235817bc0ba205dd02f680aac1cde087d005a8030401660f6b0337819cc019e06dd01c681c040642035985078177a06430417019b81984064207e504fd8254a06430417019b81bb4086e0dab05ce81f5c05860c0701fb828ec0e6a07668067c17b40bc6026d03e980e7409a609530218810dc0bbe0ec108478006617f600190305820d2002f004903768007408de05ef02e3817140b960f790560843140ba609310013817440bba035f037f8033c0bda0017051583a640c7e02ab032883954064203d901ac80e1c0b99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd210699838e4010605e306718075c1c36004300e0817940066038781f18130c081e0406819ec17bc001205e701548058c0bbe0169002481bb4003a046f00ae817841f3605d502e6806540b8e05c502e583de4158210c502e9824c4004e05d701af81bfc1776033d01cd8029c0ca20fdb006d40cf6009205d7037f800240bce016302ef805a40dda) (ReplayFast.packedGroup 1 0xce0ba205dd00ae81784003a046b02378058c0bbe072d00b480124002e019d04f681734032a05c702e28172c1ef20ac108628174c12620027019e802840f5a))))
def a14 : List (Nat × Nat) := [(4,0x7f03e41e20e105b012406c020), (11,0x7c83c41d20e006082d813009003f812406c020), (12,0x5a609482700b804d01e00d4040019), (13,0x10007c83c41c20c105b02d013209102480e006c020), (25,0x7f03e41e20e005b026010007f03e81840b805102480d8060020), (32,0x554088032015009004501a00b005002480c00520200088034014008), (90,0x4401900b605402400c204901b00c0040019), (103,0xfd07c83841aa0d006082800fa041), (123,0x4a41d80e106a832016c09804882140b004901c00d8040008), (155,0x7d03d81e80f306c8354164095), (369,0xafc0d50610288132095049024011404d02480d40600240100044014008), (400,0xfd07c83b01c20d50680304140041), (428,0x10007083601a00c105e02bc14009c04902280c0040), (444,0x14007883841820bc05c02800fe07d02080e0060020), (446,0x2fc0fe07c83dc1e608003f81b80bc03e), (451,0x3e41e60de06b835412c056), (465,0x2900c803401600a204d024805c010007), (479,0x2d013007d02a81240700350120080032008), (483,0x9404001e20ec07082fc16c0b0050024411804901c00d806a019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96d044f81d9c0d860dbf01a4822cc0d0603e103bf8133c07f902a78235817440bba0677033e812d418de089e80a6c106c19c60819007f800140d1e02eb01cf80534002303f501db80ecc1301000182e28171c0bce02a9001784174220a002702368172c1ef20ac106ed8178c17de041b08628174c12620d65039681bb408de0495024480a9c1d7e065b04a580d44125e0011047a836ec19c608190306818b40c620605000080bac073e007d05fd8423c1a2a026d060240d460bc205e305f78106c0bce02a9082e800bc06d210c502e98009c0b960f790560817140ba205c700ef8020404d60b1302f2803cc1032068f082b80bac073e1099032983454059b01ad0080c2f9c180900f382f8832b4102e0a49016681d7c177208b28039c087c002e0049082e84414001205e700178007408de046d02f78171c0b8a05cb07bc82b04218a05d304988009c0baa0c19004080374024e03050671827140bc60073015383e0a00e700170024800240bce001d02368172c1ef20ac1082e817140b8e002f010f843140ba6093102ea83064024e002702f784414010203050671827140bc60bef020d8180c0c2e05f3040b8053c052a01df01b481bb408d2046f0235801cc0636109f015482c4c0bca02ff007981784177a01bb00038081c1b16014900d68042c02020351088881dfc206e04cf026682e1410c20a7f01cd40d4603760e5505ec81a641362028d0266825aa01e705e503968385c074e04b48039c005c001205e7000e811b40b960f7905608012420ba05c502e3800bc043e10c502e9824c40baa0c1900938009c0bde1105004080c1419c609c502f18106c1bc2007303018185c0be60817048f80a5403be072d01b481bb408de046b02ed82fdc0ba205dd0890827f405de02f3028483e2c222205ed03fc8251401e602a9058981bec1caa05e505ec81a5c0d660c0d01a280bfc129205e102618385a068b01bb019ec081c051d0305803883d5c00f901f780138172c1ef20ac102e2817d40cf20ce304b1807da043f0017002484174220a072d00048179c005e036903768007408de046d02f78171c0b8a05cb07bc82b04218a05d304988009c0ba205dd019781d6407a60e0707408029c0baa01b502aa815bc10fa049f066d8390419c60817030183ccc0cfe0a1b02f08266c1f220e3f02f1406d606d207f900a9c25140df601528053c17140b8e05cb07bc82b041c0e0e8101e981a34220a072d0376843140ba60931001382d7c1a3205e1040b806ec01fe00a7024f833fc056205ed032d833ca014f06ed08628174c0b960f790560817140b8e0cdb01a28027c1d32094500a883e2a005f016300b58417a002f000902f3801240dda001d0234811bc08da046b02f7843140ba600170017818a40c86063b02ea8029c02c6015d084e4029e0bce05cd00ca8171c0b8a05cb07bc82b04218a05d304988009c014e05df00da80aa4071e0fc106f28206406da00a100e2c415c0bc501b582f381734032a05c702e28172c1ef20ac108628174c1262002702e8817740bda072b015f8011c03d20fd30516844841f1205e28053c179c0b9a019503768171c0b8a05cb07bc82b04218a05d304988009c0ba205dd039680f4c1f36049f02f081d9c014e05ed038182bec20520a450078c07a4008d00a782f3806ec0b9a019502e3817140b960f790560824c4004e02a9071f823cc1d3a05e307e981794014200ab02078130c134605d68017c17bc003a004900048005c0bce05cd00ca811a408de046d02358171c0b8a05cb07bc82b04218a05d304988009c005e01c50154807640bae035f00e884484065601b5037f803c41406081900d38029c0bbd01a780d3803ac182a00468053c17bc003a004900048005c07a6068d0396817140b8e05cb07bc82b04004e10c502e9824c408da05cd02f380654005e01d902eb80d7c0dfe046f023480714055201d1089080cac08d601b500788280c103205d102ee819ac0dda00a701cd80c7c0156021f01d2803d40772011700f48387c11e60f8102f2807040bc2040f01d380eb41cd6089e810fc1cb40ba205dd02e58171c0bae035f037f8280c0cd604b902f783954055206ed023780ed40776042d079b827fc0d36021f0150817540de20ba303ad8127c07da0cdb038f8268c113e04c502618400c051900f182f380aa40b8e05c502e583de4158210c502e9824c4004e05e307728068c1c7e0de500f4817840bbe011701e781cb40d1a00f10475406d60b9a01c502f380aa403a21121019580c7c218a05d30053817140b960f7905608009c0b8e093100ca807640bae035f0376817440bba072b03818075c0736084d0273806d4008e01e9008b80a5c0bc60e3f0516803bc01e205e102ef82064079e0e7f034681bcc1161029782eb8172c1ef20ac102e28171c1406044307ba8206203a305e702e6806540b8e05c502e583de4158210c502e9824c4004e0fd307e0807440efa03d300d3806b41fca05e280ecc02840f5a030504fc4075e0b9a01d702e9407160bce05cd00ca8171c0b8a05cb07bc82b04218a05d304988009c0bda01c500ebc12c4095e01c782eb834840bc501c582f681c0c0e5605e702e6806540b8e05c502e583de4158210c502e9824c4004e05d102ee824ec17aa08f905228011c03c60e3903d68448406da05d7018f80cac1f65004780ec8071403a1002f82f78007400920009000b8179c0dda04690237811ac0ba205cb02e38177407ba016300b5805a402ba05df02f081cb40d1a019d04f6800bc0bda04a50677800ce063e0f8e8017c17440bba000902f3805740bc2001d0235811bc02c605df0396805a40bde0049000b8067413da0cdb037683e6c0baa068d00b580f740b9a019502e3817140b960f790560843140ba60931001380aa4006601a300d6806ac038e019f02f183324213203b9056a8129c17f6066b040c80eac077a07db06ab834cc063e067902eb829fc0d3604b501af80d4421560bbb03ad800bc003e03ef002383abc1346029701be400ce0bde000902f380aa40065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34501308097e04be083681a8c0024009205e7000b800bc003a046d02e3817140b960f790560843140ba6093102f780aa4004e05e1074e817940be20817017f8174420ba1105010f8243401020cad05248180c0c2e05f300ef806ec03a6019500ea806b41bb605e305f78106c00e603690376811bc08d605dd0153807c40f8a05d707c58344c0742) (ReplayFast.packedGroup 1 0x30ac108628174c1262002702e88177405520ddb02f1800041f3605e10486806ec03be0081014a8053c03aa01ad00a68185c0c060cad01a88021c010a))))
def a15 : List (Nat × Nat) := [(0,0xafc10007f03e41e20ec07483981c00cd064030416c0b0057826412409004501fc0fa0610280130092036018008002200a), (8,0x3e41d80e606e03601aa0cd0620308144094046015009804b), (11,0x7f03e41e20b604c012406c020), (23,0x78830416c0990308144092036), (25,0x68033c1820b004f8244118010), (35,0xb003800fe06102e01600a0020), (57,0xfe07c83c419a0b6057012406c020), (83,0x10007c83c419a0c105c02d815e0a004882200fe061028012406c011), (120,0xa483800fe06102e01600a0020), (121,0x55409403b81ae0d006783341820af054028813809204501a009c02e0148044014005), (128,0xbe05801f80f907003601aa0c404a02000fe07d03781b00c205c02a0140078020), (169,0x2000fe06082f41700b6057028011e040), (211,0xe006401fc0fa06803081600a004d0248080010005), (218,0x4001fc0f9078830416c0ae050026411e040), (226,0x7c83041700b6042815006c034), (227,0xd405b02d0150098034016006c0300148080032008), (232,0x3e41e20e006402d813009104001f40a004901c00d8060020), (235,0x7e83e41ea0b605402600d005801b00c0040008), (236,0x15501900a804c01a00b005002480d40600290100064014008), (251,0xa4035c1900b805b02d4140099044821c0c205002480d8030011), (271,0xfe07c83c419a0b6048812406c020), (303,0x11103e81ec0ba03c01800a804800c), (331,0x3f41f20dd06a82f01700b6024811406c034), (339,0x1f20f1074835416c0b0057829812c089043815806c02e), (358,0xbe05801f80f907003741b00d5062025010007f03e81bc0d806102a0140078020), (386,0x2500ae05402400fe068028012406002f0148044010007), (414,0x17e07f02000fe07a02f013c07c02f), (418,0x17e07f02000fe07a030813c07c02f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c702f28334c083605ef07bc82b040b8a066b040c82cf405fe02a7069b80756052a03448053c177c0e5a03c90053406ee0bde0e5503808172c1ef20ac102e28171c14fe08b3017e817541c2a0345040c80a541a6d018782e5817440bba05c701b48179419a6041b03768177c0e5a05e101e48029c14fe0d6b00c3406d60b9605d102ee8171c06d205e506698106c0bbe072d00dd807040bc203c90053829fc030f02fd070a825240cd604c304f683742014f05e502ef83764085a007386de82b5a00930001082e801a4005e036908098007408de05ef02e88172c0b8e05dd03ac8381c014e01b48004c0004003a04690237811b408d605ef02e88172c0b8e05dd00b180024009206ed0809801cc03aa006d01308178c06c2021f02e481d64203205e100dd8076c0096018700f081792043f03610376801b406d2101300b18171c0b8a05cb07bc82b04218a05d304988009c0a1e006908858181c00c60055002e817b41456070102eb82fec0c2a108f07608087c0be60f990075820ba043f05cb07bc82b040b8a05c706718087c103102618376801b42026000902e3817140b960f790560843140ba609310013828b4200e050f01bf4087e0dda006d01b48404c218a05d302e88172c0b8e05dd01b08106c20ae02eb030a80c3c0eb205c908828143c22160607002a8017400fa05ed0380817e417f600130847809ac1d8101d58235811b408de046900398404c0dda016302e3817140b960f790560843140ba6093100138173400c6004b0032844840b920a2b048f81cfc0bae05d5080e8338c1032060102fe81a240232091b009481784008a10dd00108123c0bc6115b061380aa40bda01a1838182744032b042f02238394a00e7101303768058c0b8e05c502e583de4158210c502e9824c4004e05d102ee8024402560a2d02f1801cc145605d7030a805340b9a0063002583b140b920933008c8338c103205e102fd817fc020e0601049c81a2416fe03cf048d81794194202dd02ea8103c1ea202c5031d82b6c10f204b5030f829fc11c606e080a6c43140ba610130376828ac0bae061500138171c0b8a05cb07bc82b041262012b05168178c06c2026d00b180da400da041b04ae81fe40f3e05ed07e481b6c0cc207d703c78028419c60819049c8179401e60063002583ef40b9100f382f180bac1c2a02cb0187402860be60f9904f9401ce202605c702e28172c1ef20ac108628174c126205d102ee801a400ca027f02e4817340bae075901b48106c0c2a0ded01878206405e609f28024c17bc003a046d00008002402c605c702e28172c1ef20ac108628174c1262002702e8817740bb2063f015a801ac00d20065013f817240b9a05d707c5831140dde07590803818540c9a00e100958035c203605e3043e83d7c016e05e1020d825440ec2048702f28005c0be205f301bb8205a002f012b04988338c103205f5007f80bac0d12011d018b8230c05c20301036280b241b6608308004c171c0b8a05cb07bc82b04218a05d304988009c03c6000902ec809fc1f15000980f48078c02c605c702e28172c1ef20ac108628174c126200270809800240b9a004b089080464022e073f0075836720013101303768009c0b8e05c502e583de4158210c502e9824c403d20a2d02f1809e40ba205dd0036800240096018702f2807840b92050f08858015400ba05ed031b81c0417f6108f06ae4002606d2002702e3817140b960f7905608174c126201e905168178c03c6016302e8817740232011700758338c1032093903008415c0bca073f030a8028400fa01e10320817220003001d0236817bc0b8e05c502e583de4158210c502e9824c4004e004900048179c002e002f00008177c00e605e300c68021e034200f10516401ce000205df0024800240bce0017001780da40dda001d0234811bc08da046b02f78171c0b8a05cb07bc82b04218a05d304988009c0ba205dd020d80d8400e605e10043817b40e5609d102238427c0636095d04da81aac01e601df00f1802141f1602ef0777403ce0bce02b501b48171c0b8a05cb07bc82b040ba609310013817440bba077703f68179412c601e107c5802040109008782f38177c06c2041b001780da40dda05c702e28172c1ef20ac108628174c1262002702e8817740552066106f28021c008e077706b1806540bca01e102e480214220a0a330040809ac01d600ed06718206420ae02eb030a8194c1432007d03eb801c400ee03f503c780fdc0baa03e10202811f41c2a0dbf0350822ca010f05df001781bb40b8e05c502e583de4158210c502e9824c40ba205dd00ef807ac010a032f03ac80f3c2032110503e18181c01d60e93050b402161ef200848039c00240bce004900008177c06c2001700178007408da05ef02e3817140b960f790560843140ba609310013817440bba007301548362c1d3a01df00f4817941d86019500f0802160b921105078b401ce001205e702f7806ec0092000102ef80d84002e002f01b48007408d2046f0236811ac0b8e05c502e583de4158210c502e9824c4004e05d102ee817b40e560703025782744108608f902238427c063607f905c9818fc056a087d02ea807541d3a020700ef80a840bca028f078b8164c03c100018024800240bce0017001780da4003a046f0236817bc0b8e05c502e583de4158210c502e9824c4004e105d08828087c1aca00730000825c40f2e01df00408037404d605e305f780d84008e018702f2802141b1611528042c179c06c211050376843140ba605cb07bc82b040b8a05d102e3817841f36047d01e4819740b3202b107c18082c01e601d502e08206405020ec1082b40006043e0017002484174220a072d00048179c005e001d0234811bc08da05ef02e3817140b960f790560843140ba609310013817440bba000102f681c0c154e05e300c682c1c19c6081905a2830740d1e05e1002380f24148a0e0f049d4000600e6021f000b8012420ba11050396800240bce002f03768007408d2046f0236817bc0b8e05c502e583de40001) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x275014780a4419b6023d0603809a40c6a065b0009804ac0ba605d7030a8172c1ef20ac102e28171c00fa008902fc83e74102d026182ef8009c0ec2100103c94076e03720be5013c80a840f1a0291011e8301a0377041b02f7839540df6036903768177c08de046b02f28061c03760697021680f8417b201db0175823f407f501db82e5817440bba) (ReplayFast.packedGroup 1 0x44c18dc00c611050036800bc0e5a046d02e3817140b960f790560843140ba609310013806e403b601ad013080a74024e))))
def a16 : List (Nat × Nat) := [(0,0x3f81f20f105b012406c020), (4,0xfe07c83c41c00b60308134092036), (11,0x55409483b81b00d706a832017c0b0057828013209104502200d0050027812405c02900c0040014004), (36,0x3f81f20f1066830416c0990488184092036), (57,0xec06e03541a00cd05b0218098036), (66,0x11007c82d812006102680d8040008), (67,0x7003200fe06803081600aa0500268124040008), (68,0x4001fc0fc07c83c41d20e006c035419a0c105e82e016c0b4058026412008c03f81f40f406102b813009203e01b00d4042011), (80,0x2520f905c02d8140099026812406c0350120084010005), (83,0x1e20db06c035419e0b60448158098036), (121,0x7b83d01b00d705c02d8140099042815006c018), (166,0x4a42000f907883201820b604c81fc0c204d024810006c021), (195,0x8003e41e20e406a830417a0b605002640ac04e026010006c018), (202,0x4001fa0dd06a83041780af0500248114040), (208,0x8003f41f20ec06a830415e0a004902280f8040), (218,0x7c83c41c80d506082f416c0a004c81fc0c205f02b013006c018), (221,0x3f81f20f107483541820bf05e82d814009904802000f406102b01500a004c02000d8030008), (234,0x11107f02000fe07a030813c07c02f), (271,0x4a02000f907883541820b604c81fc0c204d02480d8042011), (304,0x2900ec06e03541900b604601840ae050026012406c008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b82f181bb4145605d700108064422420fa103e5825140bda06dd036d80f1c0462017f0401404160002000902f380cec0dda05ef000e800340b9203d900378448408d2046f0236811ac0b8e05c502e583de4158210c502e9824c4004e05d102ee8390c178a068903ac819bc05ba00e903388175c06be06ff051583a6406aa035b0357812a40de20ce905ec8166c214100e98073806440b8e05c502e583de4158205d304988009c00a20083009583b1400420ce30064c046c017305ff0022401be0b9205d102e58171c0bba0a7b02e6401b60bae1121041f401460ba607ad00454003608d2046f0236811ac218a05d30882801440bbe060700368175c0c2a006f02f68194c0cc2000d02f182a0c035e0231013b81f3c04ca025d07504003600a205df0236811ac08de04690036801bc0bda066108628174c0bae061508828179c067606ed02e3817140b960f790560824c4004e041700068201400fa07ad07c580db40b9a090306bb80f3407b2048702f0802e40bea0071003b824940ba9000d82f38105c00a205df00b380cec08de046d02e3817140b960f790560843140ba609310013817440bba012b000681784079a03c304b48117c0bca0435022b81e4c01d60ce3040c817d402060b73008c8062c0b9a0369070a400360bce046f0882801440bbe046b0236811a400da05d70037817b40ca610c502e9818540c0e044900a8804fc02560211020b8198402ce033b02e3817140b960f790560824c4004e0929075f839cc07b2000d03f28117c0e8e0da9021a8443401d6010b0671817d40192088b0228815a41ba605e503fc8062c0b9900c98376843140b9605c7066d8081c166205d5036e822cc1ca6034b02af83a6a00df05df00b3844140bce033b02e3817140b960f790560843140ba60931001381cac0a12006f02f1804ec136e066101e680f641ce605e08037c179c067611050284804ac218a05d302eb8185402ce05c702e28172c1ef20ac104988009c01ce041d03c9801840bca05cd01e180da4014205e107638206200db05df00b3844140bce033b03768171c0b8a05cb07bc82b04218a05d304988009c0ba205dd01af81bfc14560e99053a83a0c01a200c900298016c0b9a041f003681cac0962006f02f18039c00c604e305ea823e40882043f0433821340dea05d5035582c7c123e0b0302f0803360eb20a848037c12c40b9a041f01af817440b9605c702ee804ec05de043302d68258200db05cd037f80d7c0bbe01670303844140b8e05c502e583de4158205d304988009c0ba205dd02f68198400c605e304af82904086e043501778109c0eb20bfb065b82e4c211e081702ea8099c04d609468031c2a0c165e013f078440146220a05e7019d81bb408de05c702e28172c1ef20ac108628174c1262002702e88177407a2006302e68107c06d20bad0028829841aee05e3030681a3c0bda00cd033582064196e1131007780bc4137d006382f380cec0dda046f08628174c004e0a7508908175c0c2a0805004d80164082e04d502f18411400bb083f02f640166218a05d302eb818540bce03d1022e829840862106f02f6401460bce03d1088280cec0dda05c702e28172c1ef20ac108628174c1262002702e881774083e0369065282eb414c20d77021e810ec0bc605ed00688014c019a0061002d82fec211e005105e38186c0d76007b033582064196e00ef03018015605e2081e8028c17b40ba605d707c5808c40097026d03c6400260002001d0237811b40bde000900378072c039e004902ec81bb4145605d700258143c22160063036e81b6c0b9a041f01b4801540bbe03d107318014200ab006302e6817b40bb205c702e28172c1ef20ac108628174c12620027061780534043e05e28028c1764128a05cd03808172c1ef20ac102e28171c1ad60a7f023381aac08620e15018a82064206e0c308025c43140ba6046f0037811b4009205d90376828ac0bae061500e68073c039205c702e28172c1ef20ac104988009c0b9203d900258177c0e5a0ff70845824840d1a05cd040b82b5c22420a2703398178c143a05ed041f808c404e20bb706344012e0b9203d90237801bc08da004902ec81bb4145605d700e68073c039601c902e3817140b960f790560843140ba609310013817440bba004b002c801442242101d067182064178a068903ac80b7400aa091f0870813aa00ab03d90234811bc08da046b02e3817140b960f790560843140ba6093100138176c0b9e012b0136828b41d860119008b824e40bc605e10082803a40bca09550162810cc086a0389084f4012e0b9203d90024817640dda006f02e3817140b960f790560843140ba60931001381734029a008a8024c07340396006f02e3817140b960f790560843140ba609310013817440bba0069003281724013205cd037780f640eb205df06658022c18b205e08004c0004001205df00248176400d200988024c00240bbe072d00008007408d2046f0236811ac0bde05cb02e381bb42026004902e68018c0096006508908172411ca068d01e980b740fb60ad7033982ab40776070b07308134c00ba02a9002a805a402ba049f01e08178200bb05d102e58171c0bba05ed067781abc12cd005582e583de4158205c502e3817240fb60817016e843140ba609310013806b4184e05e1048d80f040baa049f031d80f2a00930001080981bb4001205df000e811bc08da05ef02e3817140b960f790560843140ba609310013800bc00da105d08828143c00d2110b002a801740bda0a2b03808175c17f606150847801240bc60ecd00d1808c419c6078d0136809d401130c67003e40126001205df00248000420ba005502f78404c0a1e05ed002e8442c0e020bfb08478007408de036903768245400c600690036800bc08da046b02e3817140b960f790560843140ba60931001380224036a018700dd80634072d0089820d800240bbe004900008417400aa05ef08098143c0bda005d088581c0417f6108f000e811bc0dda006905158175c06d20915072a81b6c0111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x72d0556810ec08520671033981a3405ba046f031f8190c1cc20b31026a8397c024f0daf03c14042e0bc6000902f381bb40002033b02f780074001a05c901ec801bc08de10c502e9817440b9605c702ee804140c4a063f031d828ac0baa010b026a81d1c024e05ed0381807bc1ca5012782f18175c004201910118828fc00d9011b838181c040895) (ReplayFast.packedGroup 1 0x536102e0ad7016e819cc155a1145050e80eec0852043b02f68053402fe035f037f83a64111a0b930611405fe0ba605d7030a83c7400a1014d83768248407b2))))
def a17 : List (Nat × Nat) := [(4,0x3f81f20f105b0184092036), (6,0x3e41e20e906082d80fe06002480d8042011), (36,0x1f20f1070832016c061024810406c021), (37,0x4a41f808003e81e80e805c), (40,0x2500f9070834016c0b005402800d003601a80c0020008), (42,0x2520b504c82541080440120030010005), (44,0x9a04001e20d806682d81680a003000e006c019), (46,0x2680fc05b02d00aa03801b00d4048019), (49,0x15501980c805401f40d005502681240700300148044014008), (54,0x4d01f20f105b02d014007d02a80d8048019), (55,0x1f20e1068030416c0b005000d8030010), (68,0x148094032015006802a81400920300148090010007), (92,0x11804c016008e03800c8050010007), (100,0x14808c032013006802c012408803800c8050010007), (102,0x4a41980c8061028813209204502240d005c028013c09a04902200c0022008), (116,0x1f20e1068032016c0b00540280130055026812407003601a80c0032010), (130,0x1fc0f9078830416c055026812406c030), (133,0xfe07c83c41a80c105b0134092036), (141,0x3741b40d4066030417a05c), (147,0x8003bc1d80e106c033819a0c406082c01480a004e023c118086042818009800e), (166,0x2aa04001f20f107603a41c20d0066830416c0b00540288140092048823011408904301a00c005502600e006c02900c8040014008), (191,0xf9070834016c0b405802a014007d03401540700360180064020008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d102ee819ac1032061700548175c1f1600af00958177c197201670075827cc01420793081b800a409a605e502f180f0c05fe03f502f083aa4086e00cc8054c17440bba05cb02e3819ac0062000902f380004001a05d902f7800740042006102e68107c08de046d01b1827f405de05e30512801f407b6016700b78058408be05df02f081cb416a5007d82e3817140b960f790560843140ba60931000e811b40002000d02ec801841032061702e6817440bba066b00048179c083e036304fe80bc405de05e300778003c004e063f03018207c00fa09bf00658030c1fae0829041084444167a05f502f78004c1802098902f281964078605e1072c8051c028a0cab014680a3c048a0665011f4003e0b8a05c702e583de415820819030181734004e05d102ee8003c05bd009d8600817920063000902f380004001a05d902f7800740042006102e68107c218a05d3031f8171c0b8a05cb07bc82b041262002702e8817740c1a0031004e819ac10320aab005480d8c13fa02ef017883c7c0bc500a98095843140ba605c502e38172c1ef20ac1040c8185c0ba205dd03358179c00c205cd020f811bc08da093100138175c015e05df00548059c01d609f303c98179405fe07590754402be0b8a05c702e583de41582081902f3843140ba603d1053082eb40bda113102f1402a60b8a05c702e583de41582081902ef832e419da09f3005081a8c05ce002902698254c0bc5009d8364818340b9a10c502e9818fc0b8e05c502e583de4158209310013817cc0cd2068f0344819b419c605df04528059c1f160081001bc2704002605d50740817e4000a0e9b043f817820063000902f380004001a05d902f7800740042006102e68107c218a05d30622800c40cda08a48018c43140ba6001d023680004001a05d902f780024004205e7003081734083e0031036d81b5c013a0c4505298178c019600c300548031c0c1a06df002d8014c08d2046f02e3817140b960f790560824c40ba205dd03358206413fa0617007780b9405e20bfb0676820bc104203d103c18298408ba05ed021e8423c04ce078d032d812ec1632049f068f8336c0e6e028f022a8312a006306db036b8027400c205cd06228294c0bc600a900138172c1ef20ac102e2817440b8e05dd000781d640d1a0689054d8295c0bbe081902f280bc401ce0617063940086218a05d302ec818fc0bce046d02e88172c0b8e05dd02e480f64004206df036d818340dae068d03448177c09660cb9001884484188a0a7902e6400c60b8a05c702e583de41582081902e8817740cd605c908628174c1262002704df800c40b9a041f03ac840dc115e0b7c8018c43140ba6002702e28171c0b960f790560820641556012b0498826fc08de046d0235817440bba0e4304d9800dc003e05e302eb8045c1d860417025c805940bc203f701ab82cc40e7609ec8010c179c0b9203d908628174c0bb2063f0237811b40b8e05c502e583de4158209310013817440bba0c2b03d081f6c05ba112b02e68205c15ae11210027819c40cde00d102f180644034604d1026a8104c0bca00310057842e40b9a0051001080636010600448074c17340b8e05c502e583de4158205d304988009c0fbe0c9d02ef817b401d2035500bf402be0b9205e701ec80b740b8e05c502e583de41582002708628174c0fb605d102ee830ac0b9a081708a28448402ae05d50161817640c7e0931005782fec0e12070500bf817b202af09310098c3c8c123d00af836e8172c1ef20ac102e28171c0bce05c901ec81f6c102e010303d082b5c0ce2067302e881774185605cd089080b74228a10c502e98009c0b9e018d040d82504101e05e104098070c015e0ad500ad83b1c02ae04ef089482cc2015f05c904a0817840d8e0637036e81f6c15ae05d302ec818fc0b8e05c502e583de41582093100138177411da0d7502f680aac02fe06fd068582054085200af02ef8035c02620ec680d1c178c0bce05c903d080f640fb60ad70338817440bba05cb02e383de4185605cd089082b040b8a0817016e84514218a05d3031f824c4004e05cf03f28117c0e8e06b105fc820341022018d04a0836c40bc205ed01558194402fe01b100d181a6c0dfa010a80d1c17b40362002702e583de4158205c502ed817740d26043b05a18177c1d8e0661013a8099a031b112102e3817140b960f790560843140ba60931001381754031a091e8085c1a6c0d820db1037081cb4089500d182f380f64218a05d302ec818fc08de05cb07bc82b040b8a05c7020b803ec136e07e502ef817b41b4e01b3021a819840556065103c882fec211e02670136809cc123e073f07c58035c0baa0077037e802dc0d82034b024182232001b000902f380004003a046f02f7843140ba605cb02e381bb40676000d02e480f640216041703f281d1c086a00d1031f818ec0baa0e53036d829fc020b02c3016e40346001205e70085817bc003a00010006817240676041703f2810d407b209b702f6803ec0bbe06ed00378448408de05c702e28172c1ef20ac108628174c1262002702e88177401a2066b040c812cc0fb60aab0304826fc0db606d7009f83b141b52001f02eb81784029a0b1e8068c00240bce0001019d817bc003a000d02e48042c01f605df008280f64136e05ed03308105c0fca01b3023781d1c121e06ed0037811a40b8e05c502e583de4158210c502e9824c4004e05d102ee817cc0cd20bc5033981a240ce2066f067180b74228a0da7053f81e44029a05d700288024404da00d1026980fdc031a09410360831f41aa206e080c6c179c218a05d302e583de4158205c502e38175419220f2300c5c0f0c0bc900d182f68194c0bce0435019d81bb4218a05d302e28176c0b9e05cb02e3835dc1b5600d1002780314225605d504708061e04c60267011782ada029b035f074c812e41681010b8000800240bce033b0376817bc003a000d02e480f6400de112102378171c0b8a05cb07bc82b04218a05d304988009c0ba205e300858177c0e5a108b049081a340299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d302ec8009c0b8e05c502e583de41582093107c5802040bae064d030a831140be60ce30334818fc0bce046f05e08177c0c0e01670224800dc0b8a05cb07bc82b040be60ce302f3817440b8e05dd03ac803441965002980048179c0002000d02ec817bc003a0021003081734083e10c502e9818fc08de046d02e3817140b960f790560824c4004e) (ReplayFast.packedGroup 0 0x2860bce05c708628174c126200270642826240bc2010300c5400de218a))))
def a18 : List (Nat × Nat) := [(6,0x3f81f20f106082d8092036), (7,0x7c832016c0b5050024410804902200d804802100c0050022008), (16,0xf907883a41800b605802800fe06002480d8042010), (20,0xfe07c83c416c0b00500210092036), (24,0xfe07c83c416c0b00500234092036), (27,0x3e41e20e906a830016c0b4058028013208c04281fc0c004901b0078038011), (62,0x3f81f20f105b02d4140084028012406c011), (78,0x1ac0c805b02100d0050024811006c02400a0030010005), (80,0x15502900f9078832016c0a004281800aa05002480d8014007), (87,0x2000f106c033416c0b40500264108060024810406c011), (116,0x1f20f407083401900bc05c02d81600a8052028013a09804a02300aa04901c00d8060010), (130,0x6802c015e0a004f8244118010), (133,0x3c41c20dd06d03501780b0057829013c09c049023011405c), (152,0xaa80a804502180d005702480e005e02900c8038014008), (166,0x4001f20d506082f01760b50580290140094), (171,0x554054022810c06802b812407002f014806401c00a), (195,0x5f01f808003f81f40d806602e0108078035011007803800a), (198,0x9482600b003800c8058028008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9310013817440bba032f03ac843c41dea05e10038817cc19c600a1007080374123e073f003d817540bf2062d016740286003e05cd0197801c4000205eb000e8064c00d6000902f784314055e05c702e28172c1ef20ac102e9824c4004e0fd7031f843c41dea05e10192817740ba20759018c83eac01a60d3503278192402d610bf05fd401c6218a000102f5817bc055e05c702e28172c1ef20ac102e9824c4004e001d003583f5c0c7e10f1000f817340012019302e8817740cd60819014182aac1a46005580e98009601c20df0800fc007400d6000102f58064c1fae05ef0157843140ba6063f02e3817140b960f790560824c4004e05dd00128036402f610f1003f81bbc00aa0fdb00068017c191609b9066383eac1dea06370315823540bda00b3005b817841e5a0083023e812fc20ce0ccf01aa8007c05ee0818802ac4314000205eb02f780abc1fae001d00358009400fe06ef02e98171c0b8a05cb07bc82b04126200270794818fc21e200d900c9817440bba0331018380c2c1dea05e1002a8156400e205df04c98355c0cd5007182f58064c1fae02af02e9818fc0b8e05c502e583de41582093100138058c16b2074f04408220c02420f4502f1817940382010901248019e0476096a802ac0c2c218a000102f5817bc055e0fd7000e801ac004a007f02e98171c0b8a05cb07bc82b041262002707948036400aa05df00b182d641e6900558000817ac003a01930035843140bde02af02e3817140b960f7905608174c1262002707eb818fc21e2007f019883bd40bc206ef0794803640ba205dd002a8178c155e066b040c80a0c1aae09a70023811141fc500558862800040bd605ef015783f5c003a006b003f81a340e5a019302e3817140b960f7905608174c12620027031f843c406620ef502f080f3c1e520de50804804f40f7208d5007083eb2004b001d0035843140ba6063f001283c4c065e058d005a40096004a039101c980e540dda001d0035800040bd6019307eb817bc055e10c502e9818fc0b8e05c502e583de4158209310013835c41fb60e3906b783bd40bc20055018f80cac00ce00710050817b41cde087d07cd805a40cb600c38105802a6051201d28050c17ac032610c502e9818fc0b8a0fd702e38172c1ef20ac104988009c1c720d6f002a8019c00e203cf07ed802840ae2065102dc83f62014305cb02e283de4158210c502e9818fc0bd60fd700138064c0b8e093106b780154079e0e390033801c40e5a007d034682e040d320fdb0376817440bba10b500b5805a41fb20c9b04828193410ca05d707d98139200fb05eb00138172c1ef20ac102e28058c1ac610b502f6401c60bd6019308628174c0c7e05c507eb8171c0b960f790560824c4004e0e3902ef842c402c60d630395842d200cf03cf02e88172c0b8e05dd03bc8169c00ce05df08588058c0e9e0d6303958326c109e084302f14019e0ace05a701e781bb40e5a0e19034682da40b46049f01d481fba00ab06ed08628174c0c7e05c702e28172c1ef20ac1049881724016a0f1706aa8169c0bbe0f9b02ea40096003a006b0000817ac03260fd708628174c0c7e05c702e28172c1ef20ac104988009c0012033702d2835bc0169001d8000817ac1fae05ef0157843140ba6063f02e3817140b960f790560824c4004e05e7000481734212a019906b7800340a0a033702e4825c412f605df062a817841fda05e3021883f9c21320465040c8114417e20d228006c17140b960f79056081734218a05d30013800040bd60fd700cc818fc0b8e093107ed817bc055e00d90645805ec130600d302f6818dc0c5608d5027e81cac12ae0f2d00418178c097e107f07268009400170765040c40026000205eb07eb817bc055e10c502e9818fc0b8e05c502e583de415820931001380ccc066a033102e4835e4137a0fab00b3805bc0dca000387e78177a0003000100048179c001a05d900018019c215d000380068176400120001000e811bc0bde05c702e28172c1ef20ac108628174c12620027000581b940dde05d5043e8172400c20003040c801540bc20161069b801f401020f8a802ac002c0dde05c902e28171c0b960f790560817bc003a046f0004800340dca05d9043e8000400c20003040c8180c218a05d3030b817440bba066b02f38124c0b9a041f022e8014c0da2112b036681b3c08da0931001380f0c0bca003707c58286406c6007d0529827f402ce05e3017280bc40bbe00ef00c282fec163e043d0413805f402e210aa801bc17140b8e05cb07bc82b04103210c502e9824c4004e012b001b8177c02ce0b3e801bc17140b8e05cb07bc82b041032060308628174c0c2e05d102ee819ac0bce05cd020f824c4175a00af02f180d8c01de005504fe4000e0bce05cd020f817240baa10c502e9817640c7e05c702e28172c1ef20ac104988009c0be6066906718000c0bc200a9070a80dc406c6091f02eb8020401c2064d04e08035c0bbe02ab0018c29840bd900038001801c402c202070182800a601220e908005c43140ba6000d02ec818fc001205e700008007408de046d02f78171c0b8a05cb07bc82b04126205d102ee8008400a60061002d81734083e00310014817cc0cd20ce3000580d8c114a02e9047e838540eb20037005481784000a00a102f18257c166e0bc10651810dc0bda05df05fd80aac0ca2060703308423c1ba900a182e28172c1ef20ac102f98338c218a05d3031f8179c0b8e09310013802840256027507d1817b4055606510632818d40c0e078b02ef8423c16160bfa8054c179c079a03c3022f8179408ae0035801a8323a006f05e702e88172c0b8e05dd01ed8059c02c20c4f022f8177c0bc2043b022b80f0c16e5000b82e28172c1ef20ac10014817cc19c600310000800340bb205ef000e800240042006102e68016c00a605e70237811b40b8e10c502e9824c4004e0f8b0048804ac006e05e3005080f6c02ce016f0005805840bbe05e1039683e6c093e05d5043e8336c03e500a182e28172c1ef20ac102f98028419c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5cb07bc82b0412620027000e8064c00d6001f02e68002400e205c9003f835e402d60f4f01ca80e442016024902f1802d403a600a1014381d440bad00b580ef8078c1b76073e8050c05ac218a05d3031f83e3403a610d1014383f540bbd0071800f817340012001d0035800040bd6019307eb817bc055e10c502e9818fc0b8e05c502e583de41582) (ReplayFast.packedGroup 1 0x1d86bc801fc1f1a01d30143839bc01b605ed031b81cac09fe0a948004c00040bd60fd702f780abc218a05d3031f8171c0b8a))))
def a19 : List (Nat × Nat) := [(0,0x1fc0f907882d8092036), (1,0x2800e106002d816008003c81c009804101c00d8060020), (4,0x3f81e20b60508124082036), (5,0xaa80f405e02e016a09404500d0014004), (6,0x1fc0f1070830016c098024810406c020), (14,0xaa8160078838016c0a804802000fe07903b81d40d006102c014009204101c00d80600290100044014008), (18,0x12906002000fe07702f8104070020), (20,0x4a415c06e01f00bc04c00e), (24,0xf1070836019a0b605001f00c0036), (26,0x35816c09e04b82180ae007), (27,0x9484001f20f1068032016c0a004201800ae04902080d8030011), (42,0x160094838018008003f81dc0c20580280104070020), (51,0xde06b835418c09603f81e40ee056), (62,0x2c010007c03b01c00c805e02d8130080030813409203801b0080032008), (84,0x2c00e004001fc0de06102c014007e020), (90,0x5540b082a012006802800e00600290100044014008), (97,0x2e016007002000fe07103601a00c205802800fc060020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f105558180c102e0081009580a64009e075903aa819ec0cee003104fe8001c0bee009b02ef83fd4023a00130057818e40cbe066102f6813f408660b6704ab811840bc20c89022a803f4028e00c501c680a3c019b0e270421402be0bbe013f02f38171c0b8a05cb07bc82b04218a05d304988009c02720e73021b842440bc1009b8022801840b9a000302f3800040bd60ff902e583de4158205c502e3817c4102e000900c78178c218a05d3031f8009c1fae0aab0018827f4009e0677033d817740ba207590070802040c06018902f2817bc055e093101e8832ec08620bad05308178408c6050502f68058418760c8903288175415ca00d7037282b24016e09ce8003c43140ba6063f001382aac01c2008103018185c0be605e702e3817140b960f790560824c4103e09f30087803d40bbe001301e881cb41976043105d6829840bc20ad50282817b4000e06c90368819440baa113501a6400c6013610c502e98185c0be605e707fc8171c0b8a05cb07bc82b04126202ef01798175c13e60c4300188177a009f05eb00c4817940b9a05cb07bc82b040b8a05c702f88205c05fe10c502e9818fc004e0fd705558185c0be6018f02f18179c1ff20931059981eac062e0c8901798141413e600af02ef40116000605e70004800040bd60fd708628174c0c7e05c702e28172c1ef20ac104988009c0ba205dd02e481bbc008a018f00cc80624033605e302e6817940eb20c2b05e2818340cd60819025983124137d004580018179c0b9203d9037780024000205eb07eb817bc055e05c702e28172c1ef20ac108628174c1262002702e881774008a00690128809b404920247011d82fc4047202370027819ac1032108b03ed8185c0bbe060d07fa8056c0b9a05e1067e8406408a203a702f1802860cf2096a8027c179c0b9203d90377817ac0bde02af08628174c0c7e05c502ed8173c0ba205cb02e3817740d12094f08958234c0ce6066f033881734009e007502f18103418a205ed032883474044e0221055b8175c07ea0b25021b839c40bbd007582f5817bc218a05d302e28176c0b9e05c708778088c045a022902eb817b409fa072b038381f2411620d11047c8389c0e460bc303608138200d305c901ec81bbc0bd60fd708628174c0c7e05c702e28172c1ef20ac104988009c1556091f003d820640baa062f03448253c1282067302f08056c0bbe072d050782874208e10ad02f140116000605e702e480f640dde00090000817ac1fae05ef0157843140ba6063f02e3817140b960f790560824c4004e05d102ee800ac1f160aab048f81cfc00f608f106b38338c103205d5003a818bc0c42062d030c81a24129e094108958234c0ef206730337817840b9a0da10752804a404aa004501248091c17e202350032802840bc60feb00ba801a20143017902068130407ea0b25003ec10dc00d308bb02ef401960bb605cf00bb8178c1562040d059b803e4107a05ed06548195c0266025b0102820ea0057000302f38172407b206ef0004800040bd60fd702f780abc218a05d3031f8171c0b8a05cb07bc82b041262002702e8817740106012b012880924048e023b05f8808e4003a0ce3040c817d40d12094f046980b740ef205cd008c8045c0bfe00ff008382684008a05e100bb81144202d001d8095817240b8e05c502e583de4158205d304988009c0ba205dd02f8817cc0c2e081702598422c022e05df03bc8440c13e605e300158390c10aa05cc8001c0024000205eb07eb817bc055e10c502e9818fc0b8e05c502e583de4158209310013817440bba0193000e81bbc000600690032802640b9a05df03ac8058c219a094f0335820640c2e0aab0691803ac13e6012b05f8840dc10aa01168001c0074000205eb00c9800241fae05ef0157843140ba6063f02e3817140b960f790560824c4004e00a100018077c03c601e700f68095c1556073f003d823541e1202490671817e40c5a00db01428286c050e00b302f0805740291000380508000c003a06ef0000817ac032605ef0157817440bba0ef502f080f3c00fa056f07c6815ac019a0d6302f68034609fe07030681403360142001d003e800040bd605ef01578000c03260f8d02b58159c02d60ef502f083f5c218a05d3031f8171c0b8a05cb07bc82b041262002702ef83f7c0e5a068d03c08178c0aca100b08068292a00fb001d0000817ac0326000302f783bd40bc203cf005081bbc00120fd70157843140ba6063f02e3817140b960f790560824c4004e05d102ee840640eb2077902e683f6c01660e6f006d817b40c6e072b027f801f4216a05df00b481a34033a0aff03f780b72016706ef043e80304016600ca8050c000c003a06ef0000817ac0326000907eb817bc055e10c502e9818fc0b8e05c502e583de4158209310013817440bba10f1077a817840142101903ac817341fb60cc707d5802cc016e00cb848d811f4018f02c7044d40286055e0931031f843c40326016b00e9801c400f608d503168037a00e302af0070809441cf10003800e81bbc000205eb00c9800241fae05ef0157843140ba6063f02e3817140b960f790560824c4004e05d102ee8028401b20f29000683fe40eb20df50038815d40b060a4b06d082d6401c200028038c17441ef205cb02e3817740eb20df501ec81bbc218a10210038819ac0b2a08ac8050c0f640dde05eb00c983f5c218a05d3031f8171c0b8a05cb07bc82b041262002702b68169400e2016300178177c0b9a0fdb07f683f740bc5007182e3817140b960f7905608174c1262002702e88177400d60aab07848338c1032094f03ac8437c0b99006b80138172c1ef20ac102e2817440b8e05dd0041804ac023201170259817cc129e0ce303ac817fc2021001d8000817ac03260fd702f780abc218a05d3031f8171c0b8a05cb07bc82b041262002702e4801a402d60dcf003f800740b4a001f87a480462003b000102f5817bc055e002707eb8064c218a05d302e28172c1ef20ac102e4805ac0b8e093107a78091c0492063f0034802d40039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10928027c3fd40bce05c702e28172c1ef20ac108628174c1262002702f6813f40e560433064382d9c12ae046105fd82b240bc20f8b022a842ac000a00ff00a882d72000f000102f5806240bca018f02f18000c0bce00450030817341ff2005b0029800241fae05ef0157843140ba6063f02e3817140b960f790560824c4004e05db02e7817440bba) (ReplayFast.packedGroup 0 0x9b82e8817740102012b000980f640eb21109018b8047401da))))
def a20 : List (Nat × Nat) := [(1,0x3f81e20b60308124082036), (3,0xfe07882d80b204902080d8042005), (14,0x4a41c20d705b02c01500a002c014009203801b00c0020005), (15,0x5540a4032015009004501a00b005002480e00600290100044014008), (21,0x2520fe07882d80b0050024810406c010), (24,0x9483c41aa0b6050026412a079030012406c005), (34,0x7f03c416c04902080d8042010), (39,0x1e20d806b835416c0a004c82140f8060026812408203600f0070022007), (50,0x149070835c1880b605a82500fe07503901b00cc064027811406c034015007002a004), (52,0x9403e01e20e105b0280100051024810406c010), (53,0x9483841a00c805b02c014009102c014009203801b0080020008), (56,0x4a41f00c003f81e40d005f02c0104070020), (58,0xfe07c03c41c20b6058029012808c04282000ea06803301600aa0360180078038008), (62,0x5301c20dd06a833016c06c027811006c00c), (77,0x4a41e20e106e03601ae0d505b028013209404902280d006002a014009a04902300d80600180088038018008), (80,0x7b03781ae0d5063022410e056), (87,0x4a41e20d806b83541980c805b028012006c030014009204401b00c002200c), (89,0x3f81e20cf06082d814009103f810407e010), (99,0x77033c17c0b0057824411a02e), (101,0xf106782f81600af050024405c010), (102,0x4001fa0ec06a82f00fe07c03d81980c8042011007803800a), (104,0x1fa0f106e03401840c105802880f8070)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b07fc83fd401d605e308778039c0bae0f4501ae80924048e0bf10818819ac10320e43049f81d4c15560ae7000e400ae016e05ed038181cac000605e7028281bb401820053000280024000205eb07eb817bc055e10c502e9818fc0b8e05c502e583de41582093102e8817740b9a002b01ed8059c00d2015b00b2802cc1b6a049f0041802440bc20433066d8010c123a05e302ea839342029002b82e28172c1ef20ac10013843140ba605c70498818fc000205eb07eb80014018205cd0076835bc00a6000302f38002401de00830015841fc0086097102b3839ea01df05c502e583de41582002702e98171c126205cd007683c2401de102f0090403b60252012b06b4402de0dda00c1002980014000605e70004800040bd60fd702f780abc218a05d3031f8171c0b8a05cb07bc82b0412620027068e8175c016e05cd07ed839bc016600ed02f18349c0ff900b38029800240bde016700ad81724016605e08076c17140b960f790560843140ba6063f0000817ac1fae05cd001380304000a05c70498835bc00a6000302f38002401de00830095800ac01da107f0021825c422020e7a8077c17140b960f790560817340ba6002702e3824c41ade0aab039f801ec1e120ce302fc818b421be0d3b087e833ea01db00c1002980014000605e70004843140ba6063f02e3817140b960f790560824c4004e012b0015824cc2212098e805bc1bfc0a0a06ed08628174c0c7e002707bc817140ba205cb02e3817741fea035d003080e74016e0e6e8060c014c000a000302f380024000205eb07eb843140ba6063f02f78171c0b8a05cb07bc82b041262002702e881774031e019900c48066c0bc605cd02f283fd400c200d703768141416ce05e10075819841cde00c10076803bc06ba06ff01ce403be0ca205eb07eb80abc0ba605d707c58089404a2026d045e403b60cc205e7028282f040dda0ff508628174c0c7e05c702e28172c1ef20ac104988009c0b560c5106cb80f6406ba05c9073983e2a01d705e708628174c0c7e05c702e28172c1ef20ac104988009c0bda072b06288255c07b20f8b02e48038601020970806bc3f5c218a05d3031f80364130610808030c2b04126200e1077882aac00f606ef01ec820640c5a0216802dc179c1fae10c502e9818fc0b960f790560817140ba205c702ee829841b9a05ed0303828441305005380028000c0bce00090000817ac1fae05ef0157843140ba6063f00138172c1ef20ac102e28171c0bbe03d100298063c0332019b02f18173414c2043105d6842640bda0505040c81944009d005380018179c0bbe03d1000280024000205eb07eb817bc055e10c502e9818fc0b8e05c502e583de41582093100138014c001a0fed02828178c1fce08d68029c000c0bce05df01e8800140012000102f583f5c0bde02af08628174c0c7e05c702e28172c1ef20ac104988009c1ff20a6102f6819441a3a05d700228178c08620bad084c814141032004f81968034a008b02af059a81ff406ba06ff065883954000f0253073740016000605e70004800040bd60fd702f780abc218a05d3031f8171c0b8a05cb07bc82b041262002700228014c00c2005b02e683fe4000e000502f1843bc0bae004f02ef829841fd60b0b02f6809f417f60651011183494211e0ad08027c001c218a05d30000817ac0b8e05c502e583de4158209310013818fc0bde02af00028178c21de05d700018179c008a006102e683fe400120fd707fa8428c01ce0f4501248091c0ffa0feb05f8808b40bda072b03838139409c60441021f8013c01370a630854801de025608468027c175c0b9a05e702e88172c0b8e05dd01ea83d1c08be02ff056482b5c0dee0031835d8347a000b00070022801840b9a000302f380024000205eb07eb817bc055e10c502e9818fc0b8e05c502e583de4158209310013801dc1fea000505f88092404a2025507a7844241b41000580048011400c205cd003b83fd4000e000302f3800040bd60ff9002d8014c1fae05ef0157843140ba6063f02e3817140b960f790560824c4004e003102f98338c009e00050111843e4186d003182f3817341ff210c502e98009c0b960f790560817140ba205c702ee819ac103202ff0555804ac006209a703aa80c5a00ef000700018179c000205eb0022801840b9a0ff9000483f5c0bde02af08628174c0c7e05c702e28172c1ef20ac104988009c0bbe03d10396810c414c20dbd02f6820640c2e0aab069183cb41a4a012b001882fc4044e0cbb01fa82d340bc203a10009c0584022d000780018179c000205eb0022801840b9a0ff9002d8014c00120fd702f780abc0b960f790560817140b8e018f00c48178c0bca0007067182064000a05df01e881cb4073e04310823400160bc605cd01758179c218a05d3031f8171c0b8a05cb07bc82b041262002702ee8013c0cc2007702f08004c000a00ff01e881cb40d1e039f02188358407ea1093004d8118c026a070f064c83854062e0f8b048f81c940ce2035302ea81b940dc1007783288179c218a05d3031f8172c1ef20ac102e28171c079a045105b3834fc08c60505021b8109c086a0bfb08478099c04da0273048f81cfc01ae05d5003b802dc0dca047d006dc3a140e81001382e68178c009e066103288181c1fea05e708628174c0c7e05c702e28172c1ef20ac104988009c0ba205dd02f08001401b60437021a810cc17f6108f0133809b404d6027707c582d6c002500db82f0803fc000a05cd02f18013c05d605f502f3843140ba6063f02e3817140b960f790560824c4004e009b07c58247c0e7e0077006d8037608c603df02304036e0baa06e502f08181c1fea05c702e28172c1ef20ac108628174c1262044f02298115401b6001305a38053c02920cdb01a481b1c0d820b90806dc19840c0e0ff502e3817140b960f790560843140ba609310013817440bba0759088481a2416b20809008e82fec159201430062c24b42155009b8303817341fea05e302f38171c0b8a05cb07bc82b04218a05d304988009c0135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2702e8817740c7e02af07eb80024000605e700028014c0182002b000683fe41fea0061002d8034c130600d7031b818cc0c560631046a817b40bc60f2d009f813f40e5600e7052781d740271002b80608014c000a000302f380024000205eb07eb817bc055e10c502e9818fc0b8e05c502e583de4158209310013817440bba06ed0282802dc0bda) (ReplayFast.packedGroup 1 0x2b8282817ac054a024102f68092c001b072b0004c1c0c185100058877808ac1e8500038000817ac0bde05c702e28172c1ef20ac108628174c1262))))
def a21 : List (Nat × Nat) := [(1,0x1fc0f105b0124082036), (2,0x17807c02a00fe07903401600aa03801a80c0052008), (3,0xbc81fc0fa04101f00e0060020), (4,0x10007e83b01c20d506081e40ea035), (6,0x10007e83c41c20d506081e40ea035), (9,0x14806401a00b004f0248110022008), (21,0x2f00f807883841aa0c105b02040fe06802c00e006c035), (24,0x3d01780b5059026410a034), (34,0xf8078838416a0a004c81fc0fa07903401600aa04902080e0060020), (39,0x6002a0100068024810407803801800a4040005), (48,0xafc14107883841840a8051026412408a034014009203801800a404000a), (59,0xa482a00da06801c00c0052008), (77,0x3301900a803401700b0055026812408803801800a4022008), (98,0x5a70a603301760b603e81b00a004f02680d803c00c), (107,0x14007883841aa0c005b01fc0f206802080d8040008), (109,0x3c41dc0da06782f81600af053027012402e), (110,0x3c41c20de06e0360140060), (112,0x94824009a0490180080022008), (117,0x10007883601aa0b605001f00c004d024810406c020), (118,0xaa814905402600d005802480e00600290100064014008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5b800181764000205eb02f7843140ba605d102e58171c0bba005b01b58028c015605d700608179c055a002f08058178c010200e7006981d6403c60cd303bb817920103000302ec817bc000205eb08628174c00b600a302eb803040bce100b02f181bfc010206ed02e3817140b960f790560824c4065e032702e4803d40bbe0f1102f681cac09fe0a93025e835b201eb000302ec80cbc0bde000102f5843140ba6005b00518175c018205e708058178c005e02ad005580dac1ef205d102e58171c0bba0b9f007a81d54132601f105fa819aa01eb00030000817ac218a05d3002d8028c0bae00c102f381764065e05c900408171c0b8a05cb07bc82b04126205ef08058178c173e0f11019380c6c005e02ad005580dac004e0dc100cf806ac17f600ef03a681ddc03a601f102f0806fc061200a708a0403be03be01e905e44034e000605d902f7800040bd610c502e98016c014605d700608179c201605e3001780ab40dfe00ab01b5802040dda05c702e28172c1ef20ac104988009c0ba205dd07fe817b401a600e703ac83c5419a605e503bb83a74158e01e900f58178414d2029b04ad819aa01cf000302ec8016c06d60ffd02f6800040bd610c502e98028c0bae05ef00608179c201605e30177800bc055a00ab00408171c0b8a05cb07bc82b041262002702e8817740b920f1102ef81cb4200a030f04fe81d54102e0ad706e0830740d1e039f00d681d341ffd00d380018176400b6036b07fe817b40bde000102f5843140ba600a302eb803040bce100b02f1800bc055a00ab00408171c0b8a05cb07bc82b041262002702e88177404ae024f012a81ddc1ac605e502ef81044199a093d05e484172018310d502ec4016e0102000302ec800040bd605ef02e3817140b960f790560843140ba6093100138016c005e05e70199800341fde025107bb40206000605d90000817ac0bde05c702e28172c1ef20ac108628174c1262002700c78064c033605e302f380ccc0a0a0fef05e08175c0bbe079b0040809b400d203d9069f811740bda01b3005bc194c054a00b383308231200d3097102e44016e000605d90000817ac0bde05c702e28172c1ef20ac108628174c1262002702e88177400b608f102eb81bfc06ba006902f1802cc001a100b02f3402ce15820931039f82aac19c605f9003d818b41032024f012a833ec002a0da103ac80246065e08c68034c174c0b8e05c502e583de41582093102f5823c40bae0027003d818b4155608190671817440bba0b010534817b4054a024701278095419f60da103ac822fa00b7000302ec800040bd605ef02e3817140b960f790560843140ba609310013817440bba01e30128800340bce0047080580ab40e9a0777062e8178c03a605e102f2808ec00a601c102ef80f24088a1099055283f9200a7000102f5817bc0bce02ad000181764004e0d6302f681cac09fe07030015c36e41715000d82ec817ac218a05d30199814141fde05d700028178c00560247068e800340bd9) (ReplayFast.packedGroup 3 0x8a70395813fc12ce016902f08223419c2019c8049c17ac218a05d302e6802ac0bb205d701b98302c00f70ffd02f6400560b8e05c502e583de4158210c502e9824c4004e05d102ee82aac123e073f003d8338c103205d502fc818b40d12008106d0800540ff5008180b6805ac02ba0fcc8029c000c0bb206ff0000817ac0bde02ad08628174c00b605cd005581bb40b960f790560817140b8e00830128841fc198a02f902608024c0086016d00b1805ac02ba05df02f081cb41352068d056b8201c0d76039f044680d5c13560ce68021c00040bd6005b02e6806640b8e05c502e583de4158210c502e9824c4015600830021841fc04a200270076838e4000605d902f78011c1cf6005302ef83624173d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5ef0156843140ba605cd0055806640b8a05cb07bc82b040b8e09310076835bc002a0251004981bfc198a0083083f838e40dda005302f1834e41c9a017502f682064008e) (ReplayFast.packedGroup 0 0x1470ce300b18020e0bfe01208029c000c0bb2002700008016c0bd6))))
def a22 : List (Nat × Nat) := [(6,0x2f00f8078838416c09903f81a00b004001c00d8060008), (10,0x29012808803c416c0a004881840b004901c00d8060020), (21,0x2f010007e83b01aa0bc04001e40d006102e816009a038), (33,0x2520fe07883801aa0b605a82440c205002480d8060020), (41,0x3f81e20e005b028012206102480d8060020), (45,0x7f03c416c09902480d8060020), (52,0x11005b024009a04901b00c0040008), (61,0x7883041700b605001f0080036), (64,0xb6057828012208c0308144092036), (65,0x14803401600a0049022005c010007), (72,0x788324182099048822010a010), (73,0xbc03e01e20b605a02801300800340184080036), (81,0x2aa05200d006102c013409204400b8028010004), (89,0x17c07e02000fa07902e0134078035), (91,0xbe03f00fe07d03c817009a035), (96,0x3c41c20b605a8264080036), (119,0xaa8161064024011406802c01400920300100044014008)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  exact h23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2238 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2238 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2238 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2238 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2238 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 3, outRef (320+i.val) < 2238 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 323) : outRef (i) < 2238 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_3 : i < 192
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hp1_2 : i < 128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hp3_4 : i < 256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 323 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 323 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 323 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 323 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 323 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 323 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 323 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 323 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 323 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 323 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 323 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 323 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 323 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 323 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 323 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 323 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 323 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 323 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 323 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 323 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 323 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 323 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 323 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 323 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 323 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 323 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 323 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 323 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 323 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 323 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 323 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 323 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 323 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 323 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 62, newAt (2176+i.val) < 323 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2238) : newAt (i) < 323 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_17 : i < 1088
  · by_cases hp0_8 : i < 512
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases hp8_12 : i < 768
      · by_cases hp8_10 : i < 640
        · by_cases hp8_9 : i < 576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases hp12_14 : i < 896
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases hp15_16 : i < 1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases hp17_26 : i < 1664
    · by_cases hp17_21 : i < 1344
      · by_cases hp17_19 : i < 1216
        · by_cases hp17_18 : i < 1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases hp26_30 : i < 1920
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 10102
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-10102 < 323 := by omega
    have rr := routeEq (i-10102) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 10102+(i-10102) by omega]
    change Replay.Sat f (wantedMask (i-10102))
    rw [ne]
    exact good _
