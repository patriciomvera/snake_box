import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x50ea86542f4b7a54d2507743bb1e70f0530c3f81f8d2a292635e1cf1d3073687a1caa1de9242a31520a985782ac39b870037e1be0dd9e203747873a31d2ce940d83a08354e7a0d439d89584ae2581350974b6c1a30cd132032c1950ca064c8cc0b023191881520a8 else 0xa6352ea95949733a99e4d0c68333dac717709884b818f130a63656d98e12deb584beae111d08e730aa9d51ac8d547029acb705842c196d0b6482f2c12060b00a67533166502e5a42c0ab48b4682052ba95a98b4965681dd894e49fa555254e5243623a91c8ea0a1f) else (if page < 3 then 0x25ab3629f14efa72d26dcdc440225110488ae2e71838b5c56e2aa77539295f49a6598f6c7b83de1fed3b69c74aea4cb2087563a41d50ea4750d6da71531e9774ada4c0b8c5ca2ee175350192a1e60f0878198e1dd0ee3309940c9907d83e01ee0f507a32429b14d0 else 0x42a35350a6d4c7ea542aa0b500a78d39e9b74cba5fd2c693a6b735d9b2cd886be7703b78c62df4321b7f0c7cdfa75b9901d6adf378037e1d66da430eb689ce8da16d4b9ccb8e5e469f9718bb65da2e21765a6e5de2e29775a745d7732d3c29cd49c75832e49564ac)) else (if page < 6 then (if page < 5 then 0x5752bd15d2aee75cabc55e6af275eb8f950b0a15483a0d51d510a85d4069e54e8a6e53529994c0a5952793d69ec4fda7c13dee1e7f23f8dfccfe5803bf893489a24d0a6d5c0a9b14d9a4a5b7c911491a499b769106db9f1108684242ab53d0808526a5a145a94fcb else 0x97c1d925d87629741d865cb2e48fd94b0a5a5332fe482e4c6489244121e498bd47d7b1198aafa862eb1398b2fad62fc1e98c7118a8bd44ea1d4eba5ad285754ba87a153aa99d4a05bb2dd16e4b71782d456a234f3a74d27dda6b16588ac3966aee47fa2cc9feab33) else (if page < 7 then 0x5a12cfa4fab419422d1663127c940cc564f536f9404c5250731793dcdf25053169b5cc4e6d537d563ab0557eaf99342bee4d6af89822bde6073649b8294548ca41977a52d29a9584e3c8d916092e9009fbcfb47e43ef21b242286b437c84d0d52109714bee5f92f9 else 0x9ea49c67a33d0936cf4e79f423a10b96dcb14186ee3775bcf3ce91bb65a77b20368c345243321b9d9b3b2792ceb9e34f15962cb09de32be770cae9db4ed654ec0960430158d8c69637b1a98e12af9aa4e2976abb35e84d117a33455e7cdfe686b935ca4cca6e2b19))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x99b406e7fd3faa2a4cf27fb3fca33cab1f18f8b7c4bef1f7cfb97debee9f7f2b5a1ad0da56f434796bcc1e5cf49a033d29e8d4077a450b680b3f7794bc967f14249fb3b59daeeef9454a427c928d9f0d08a51f2889f1d0ae7c528ba104f7e83f42ca153a7e4e4ecd else 0x883442a21111c9c850ee16538385ec2fe705384a17c31270f432a2fc30a70b430a3e52061373739bad096161378a14515e84f47a9a941a60cf089841c21211f08da37407a69534d9a44d3e819029815cd2605f350a06cd3281345c9a7502e8d333799d4fee027016) else (if page < 11 then 0x787d0cdd5d41ea0ad0027e33eb695b2fd844bb79ca2c6e6f33699944c325ef2e193a49824933a8a24ceaa75b44a9d7d1328ed44b9d8d13a8f14858b5c5aa2cf1708b8c5d27411769d1d1167494468bbc5122871428a04e6273743fa20510a8e1124a364e2222b10c else 0x4880baa7b5318ac44ce18f0367acba51c9cdd86c4b4818febdf55a28e128e8aa3f748bce345489159055f5cfa97d3b9edbfedb06ac3521a8ace166fb3698acc52625310984ec2553f29e14468fa41da0e4be247d237d22a913145a43445e90509ca3ac08e8c0fa6)) else (if page < 14 then (if page < 13 then 0x780b5cddfcefc70cb4d5a68da06cf34b1be0def698366d440a02408a34d1a496b4b51b80ae457031e9344c343911c791ac8d438c3211889c4ca13378a828dc86d61880eb87424051f70e2c7f23e90c5062074038e04b02503881a00cc86243081780bb05d01680af else 0x9794bd67872f4a35d16e8ad44fa074f7a7bb3f49f9cf6a8074029edcfca6ad312988ccb665930d9a0cd0261f329959c9de4ed233918c8ba45b1ea9abcad255b21e90bc83c68523291848aa453216907483239d1a384ab8d9ffa7a96713f54eb4ca77e54262004d74) else (if page < 15 then 0x7af2c4de30ed011e0e21cb4be786789b03fe25a2ee44e0fd5326870be4220f1f67c69098768bbb1e21f9e1fc7066020f0a3ced1660c8f58d28f124ed303583855383341a06d6ad9298156d3c869b4589780ba9367a0e51f66cd479a34519a60b3089ebcc1e7ad45d else (if page < 16 then 0x5b0881ccca65e1e59c90ccc65287843c61e825c38f43b61dc7e935c3665050c382501240cfe4a324e0f24ee4deb32d34996de6807d1c11df32dae17ab2ea27828c887c35e1ce9e82610c760da7207c7346cbcaf958c9444450f27836349193263923b61b061f49fa else 0x2d8b01d8025442d51de0510cb886719c4708cb413e2c25eee8fe1480b489807863d593a1a3e10b1998cc466020910008044101fe0a5053028e1410a300ec08803902380fe120fc87e49c3cc6660c5a93be5df753ca9d54e6a71537a99be10522a874fc8814408aa0))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x2469b526beba23d1268d7e01526601f7da2a87415b151ded89e55540a2e0e8b314829634cf06160ea82f17421cb89d2e957f0ec148d09a2226da8991afed9e8f8246329012f297848009e02d2b692bea981f24f431de0994918bb03a2be84b2c41e2cf8964b5e9a6 else 0x16b332c5e69654b3c425a48f9c4510e29a3880c4dba22601af798c6b5f4a342fd82a305050a0b28b306721b315e0dc25389ba6003eeb93596a2f03be1501a1a04c5759370c74a808669aa63f866f2b5be0e1ac21f4e84128172d1360dc12e21c166610c346202bff) else (if page < 20 then 0x2cbc3b08891050d0b0c95c61d32458761e0ce804753e4cd9ebfc17a3dd98674887ba85900aa2aa5f187a5ca6bf9141a7d02a2f7d7bf41b1cacfa07cbb61096228e33f15b5a4a8bb0b58ad08742b503392d02d4ea10fd4184d5836c02443ce1f291b224bc88584495 else 0xd108f8fef1e60ab2374ff02c85f2a31626f1643239b1e2b8c341a89a08d020cd14d10cdcba236077823659719395d041a5b92ce96dcb69d90c786434b5d97acbc642a39842a1cd4a331d5056b1549448d0fd87ed327b0098012a560bb03c53c298608b055fb4af5)) else (if page < 23 then (if page < 22 then 0x82833950c41ae29a1a8160d27e123194049c7d50f610ecd90f9b82e46580f2d0f54c2a5c846fc6284a31cc5e9dd703c5648720a5015809156ed236d381e01384fb0749df60e70b97c8c57d3ec065456b629f3e7f90c081844587b827e004c77c24c12585c502d15d else 0x1ea13e4394e222a099b81d882371da5c862693f6e81990cb2ea20c33cd827254e3e446419ac1a94ae307d19a560167ca9156ce6b25ca660a6e9d18cc1db4d3505751a8b51fd690e7c0193604f1f93fa032576206295f81d0f72d7996925989661b61cec1606e2192) else (if page < 24 then 0x8214cc60e27532a5462ce607323999df8f027832274f6097d2737cf35e82c2dd74a134a048742e72fb0dd2eeef85708c3d5de9f12809c986e41590d8caf069c36d0cc40dd6081c60fe94022dc22058bbcf4e4abce52f93e83041b20e4c638c4ed1e007957cce0e24 else 0x8791698b3083e0d6062c3201680b10560e54c977cb211c4b639312444f40d4b18869b900a20a6a34ac32d340dbc7624b100530b116ecd2e073114875c644616eee57e07e460b2bd50a28557950b807faced8ccbbd8538aa4cd034d33143a85ec6aa8233c70a7a543))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xb5fd552d336bcb5ed6a2c576fcb2f5a56de970cb855536c1d5c0acbdb5eb7b5d5b6b56eabbc7e812507a01a4b2955e3cedb9c1da6650bb4c98e7856105b964eaaa3f5995048861f3c230da26b13b3bbb39033a5d333089b6552060a8f83f61fb16d826adc11a04b0 else 0xbacdfd30c3795c40629f083786bb55e8ec9f6acb56d82eb7f6f6aa35bfeabb570adb5862b4b552aa155b6aeb660ab0dadab6156fb2155d2db5633af75516abf70bae5588edbd652ab9d966ad7669b32d686dc561eb055a82d3d55aad25852db163ab28d5cab65693) else (if page < 28 then 0xc58656f0877fdb91dfab0d7845c2ee04b029879bff61eafd3857bdb5fdafa5863bece1670cd811c45debb0c5834c065f26fd9889bd4dfdef217f9bcf6223085720c4edef714984dc0c5ec70377e4c4b6072f5f75cbca5e9afd7731bc1dc9f0777e8bb2dddb08d724 else 0xc6ce6af317965c7be30b3219a0cb1e5e320b971ca865f32fb9e4c92646f32798ccb665af36b973c8065c32579becffe5532f593fc8fe5072ad981cea642f1ab8deca967f338396dcace53f2b59d3ca8e7df21d9b6c97e50b2599bfc7664eb1d39b1cd6670f3519f3)) else (if page < 31 then (if page < 30 then 0xd77eb834f3a7ad536cc756baead5eeaff5e3a9dd96eaa366bb37d02ea7b5dda58d5168d758ba3bd9fea6b5ebb1fd3bebdf633a6fd126c6b437aadd4fea3b57da50d0c6c7b5fba90d436c8746fb32d5c697f519aaed13689747da4ad4de8675f7b34d23e38735f972 else 0xda771cb7f9bc2e39edd77e5c75df26d9b805bd1e13ee438ffc41df8716f6c3b50ddeee67893c2ada3f13f77dc40e446d977d5bc6db26eef78fc65db3edf38f9bb7e43ee5b725aa1d3e69ff599ad0d69ec9b47fadbd63ebd3523a93d95ec63573a9cd81ea075f9af3) else (if page < 32 then 0xe57f3c7929cc2e85f37797fd19e487597959c9fec17607ad7ca5eb3757ba23c98e53f4b3955d6fe53737f98bd12e807407a65d51e4df1236ffbd9daeef27795bffde5ef43791c52dff6f9b801c28e2fee178d1c74e0570d790db76e0d6fef7e3befe1cefcf82bc85 else (if page < 33 then 0xea3741fa4bc9ee6674db941cd5e6872eb983cb5ead72e7aafd2fe69f4939f3cb2e5275e7abbd56e4974f3adbcf5e7973dfab7cbbe71f4dfa95d54e9c747ba6bcb4e7a75bb953c8fea9f487a41c8ee8df573a35d72ea774b7979cb1e4b7543927d4fe6a75279ddcc0 else 0x1d87eb4f2db9ffd0de9df5ab9b3d23ea474c3ac1c95e8e73c397bd70e6e744fa15d55e9ff567b01d74))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x2e469c6b8170623580a99e05403c02a2f0c645dbd852302dc6f09a10962384984107dd003102d01c6142501005c0280e0cd1080f02385948602dba00404a6805a0793085d47bca604465c1782710a0600b06108a2f5c4065 else 0xc81210409c10e07a143790507842b9944621c81e80d2f63ac040072e2e49360c9a001107781d7200b01c1a205206e3b05109efb12e0330b634c2d1901847483002402617e5018092ef802803f17cc062abe726d1e02300c) else (if page < 3 then 0x3482440d0090980ace681109a2c8180012e6db80305c09c2dc1083b177175c003708463c59843006174f000004607c2b0c333e14c100120680e42a0400b00d819014004274738499285e1e403a0321782a93925629c1a826 else 0x5e4e4))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4827711aac889661a892819758913bb5091f2462ba375f77088013509f0bad999e7a641d5ebd87063c0539904f98b82036237040161ebc6d6cb13514a38fb4a0 else 0xc2c2c2c2c2c210c2c2c2c2c2c272c2c2c2c2c2c2c2c2c2c2c2c2007f332504514e86a2b057551893759d85959a305c495bafb7bb2b218c7e19410366a4a72894) else (if page < 3 then 0xc24702c1abc2c2c2aec2c211a5b6c2c2c2c2c2c2c2c2c2c282c2c2c2c2c2c2c2c2c28e7cc2c2c2c2c2c2c2c229c2bec2c22ac2c2c2c2c2c27bc2071bc2c2c2c2 else 0xc2c2c2c2c2c2c2c20dc2c2c2c2c2c2c265c2c2c26ec2c2c28dc2c2c2c2c2c2c2c2c2c2c2c2c2c2c23d3ac2c256c2c2c2c2c21cc2c2c268c2c2c2c2c29c53c2c2)) else (if page < 6 then (if page < 5 then 0xc2c2c2c2c2c284c2c243c2c2c2c2c2c2c2c2c2c283c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c232c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else 0xc2c2c2c26fc2c28ac2c20ec2b33f6bc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2) else (if page < 7 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c23ec2c2bfc2602c129b38c2c2c2c2c2c20ac2c274c2c2c254a6c2c2c2c2c2c2c2c2c2220fc2c22f4c else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c276a1c2c2c2c2c2c2c2c2c2c2c2c2c252c2c2c2c2b9c2c2c2c2c2c2c2c2c2c2c2c2c2))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c273c234c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c27dc2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c269c2c2c2c2c2c2c2c2c2c2c2c2c2c2c259c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c217c2c2c2) else (if page < 11 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2)) else (if page < 14 then (if page < 13 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c246c2 else 0xc2c2c2c231c278c2c2c2c215c2c22ec2c2b2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2) else (if page < 15 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c26ac263c2c2c2c2c2c2c201c2c2c2c2c2c2c2a9 else (if page < 16 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c25ac2c2c2c244c2c2c2c2c2c24ac2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c289c2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c279c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0xc2c2c2c2c2c2c242c25dc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2aac2c2c2c2c2c2c245c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c20cc2c2c2c2c24dc2c2c2c2c2c2c2c24bc2c28bc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2) else (if page < 20 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c0c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c267)) else (if page < 23 then (if page < 22 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2) else (if page < 24 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c22dc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2) else (if page < 28 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2)) else (if page < 31 then (if page < 30 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c226 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2) else (if page < 32 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else (if page < 33 then 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2 else 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2))))))
  (v >>> (8*(i%64))) &&& 255
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x2cc076037019f301d80d4067d80dc06a0339784b65e1299784665c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003abc0de03f017d780fc05e00ffc05e027007cb42532d08ccb015806c01e00c005a0240066d01e80b401bb407a02d012ed01680ac01bb407a02d015da02b0128037b01780b40572908cca00d003801800a404c0240044a015003801800a404c0240044a015006801800a404c0240044a015006801c00c00520260044a015006801c00c005202400469014809c04b4e02f013801f380bc04e007dc05e027003ee029013801f380bc052027bc052027003ee02f014809ea414a029012d280d405a025ca03501680975016809400b4a03501480975014809400b4a02d0148096d014809400ba80b40520258c016007002000c80580280088c026007002000c80580280088c02600b002000c80580280088c02600b0038010006402c0088c02600b003801000640280089902c80e40332e05700b801eb80dc02e007ae03700c805e5c032017003d700c805c00fb806402e007f806402e007b205500c8056a80d402a0059501a806402b5406a01900ad500c805400ba806402a005,0xe160de70db90d8c0d760d600d4a0ce60c820c1e0bba0b8b0b5c0b2f0b190b030a9f0a710a430a1509e709ba098d0977091308af084b07e707830755072606f806cb069e06700643061605e705b8058a055d052e050104d204a50478041403b0034c02e802840255022601f801ca019b016d0140011400e600b80089005b002d0000) else (0x141097d0425b41094d0423340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00410407e03d01cc081fc08203fbf03f80fc05ffc07e037017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b017e082f408203dbd02080f405bf408203d016c101e80b403b7a04101e80d6080f406a02df4076035016c101e80ec05b0407a03b01adc81e4072019b901c80a4033e407202900cdc8104072019f204101c8067c8104072029820390148067c80e406a029e406a02900cdc8104072035f204101c80d6080e406a0198203901a80a7c80e406e019e406e02900cf902080e406f0407203700cc101c80dc053e407203701ac101c80dc06b37097cdc2330407e03901bcd816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601f00e006e02600b4d42533508ccd016807401e00e006a0320124d016807401e00e006a02400a7501e80d402be80d4066015f406a033012d981cc06e033,0xce10ccb0cb50c9f0c890c250bc10b5d0af90a950a670a380a0909db09ad097f0951092308f508c70899086b083c080d07df07b107820754072706f906cb069c066d063f061005e205b405860558052b04fc04ce04a004720444041703e903bb038d035f0331031b030502d70273020f01ab0195017f011b00b70089005c002f0000)) else (if page < 3 then (0x15606b01d80bc05802b811802d7c0ae053023d5429b550a4d542835508ce102e81640ab5406a01700b005502901100295406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805802a8110029d40ba055029f302d815c0a7cc0b6055029f302b81540a76c0ae055029d3c2934f0a0d3c2534f08cd3819c06e02f014009e04a02353819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e0460075f027811c01f4d0a4d342834d094d342334c06601b00b80500268128089b40ba04d006dd026811401b9a04d02580376813409600dba04d02580376817409a04ba485069212fa484b692129a484669006802c01400920460220022900c802c01400920460220022900c803401600a00490230022900c803401600a00490220023240d2059024e902c812408b8e057023801eb813c08e007c7024811c00f8e057024811eb812408e0079e049023801eb813c092047cd062813408b920c502481171409a045002d5026811400b8a0490228016a812408a0059a0490228016a8134092045a084de82135,0xcb50c510c230c0d0bf70be10bcb0b9d0b390ad50a710a0d09df09b1098309550927091108fb08e508cf086b080707a3073f071106fb06e506cf06b90655062705f905ca059c056e0540052a051404fe04e804d2046e040a03a60342031302e502b602880259022a01fc01ce01a001710142011300e500b60088005a002c00160000) else (0x3c81a40ce029f20690338127881a40ce029e20690338127c81c40d2067b0855ec2155b0853ec2149b08506c2137b084bec212db084a6c2119b002000c205e02e01600a0020b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e1030817c0b3840be05d02cd781bc07e030017c0b405600f7f02f815c09ffc0c205f00fef81840be04fc205f027807ff81840be04fdf030817c0af840be05700fff030817c0af840be057027ef81840be05bc205f02d813f0817c0b6057dd02e815409b840ba04d00ee102e815409bf40ba05b02add02d815409b840ba05b026e102e816c0abe40b204900cec81840b2019d90308164093840b204900cec81640aa019f205902a8066c8154092019c205902a8067081640aa049f205902b8066c815c092019c205902b8067081640ae049b205702a8067081640ae055ab8526ae141ab84670817c0b2057ab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05802b814808c016,0xc360c080bda0bac0b7e0b500b3a0b240b0e0af80ae20acc0ab60aa00a8a0a740a1009ac094808e408800851082307bf079107630734070606d806a9067b064d061f05f005c2059405650537050904db04ad047f0451042303f403c503970368033a030c02de02b002820254022601f801ca019c01860170015a012c00c800640000))) else (if page < 6 then (if page < 5 then (0x1ee07702b80dfdc0fe07701bff03b815c06ffc0ee06701bff03b819c0affc0ee07301bfb81e40ee037fe07903b80dff81e40ee057ba03d00f807803a81c80c8054fa07502a80d7d40fa07903afd03c81d406bf40f207502af903a81cc06b710b0dc42af710a7dc4293710a0dc426f7109adc425f71096dc42537108cdc010007103701b00d00500185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500184081c40d2051f103881b40d30207103681a7c40e206f034c081c40de069f103881bc0dbc40de06d034f781bc09e02ffe06f02780bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0d602fed03e81b405bda07d0368137e81b409a02dfa06d03280b7b40e206d016f681c40da04de206d02680b7881b40d604db403a00f007003481980c8028f206902480a7881a4092029f207103480a7c81c40d2049d206502480a7c81a40ca029f20690328127881a40ca029e20690328127c81c40d2065,0xc010bd20ba30b750b470b190aeb0abc0a8e0a6009fc09ce099f09710943091508ff08e908d308bd08a70891087b0865084f0839082307bf075b06f70693062f060005d105a205730544051504e704b8048a045c042e040003d203a403750346031802ea02bb028c025e023001cc019e01700142011400e600b8008a005c002e0000) else (0xb705782a414fca0ad05280979416a0ad052da82a414a025e505a82a414b5a0a905280979415a0a9052da82b41520a5d805c028013209604a02236014009904b0250110018d805c026412c0940440063601700a004c8250110018d90508264033b209904b82275c16e09904bea82d412a015d504c825402b6a09904a80575416a09904ae0020008103f01f00f0060020404102071030c081c40c20418103c81c4083020790388186040fa079020c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20718103f81f40830207f03e81e6fe171bf8586fe157bf8506fe129bf8466fc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbfc10207f02fdf42837d097df42337c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e02000fa0740360170079f607d03d816ef2171bc8586f2149bc8506f2119bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81a4073f20790348167e40f2075034f903a81a4073f207903b81a7c81dc0d2039,0xd440d150ce60cb70c880c590c2a0bfb0bcc0b760b200aca0a740a450a1609e709b80989095a092b08c7089708680839080a07db07ac077d074e071f06f006c10692067c06660650063a0624060e05aa05460517050104eb04d50471040d03a903450316030002ea02d402be02a8024401e0017c011800e900ba008b005d002e0000)) else (if page < 7 then (0xf905c8264073720a904c80e7e41720a904ce082e4132039f906082e4133820b905480e7e41820b9054e082e4152099f905c82d4133f20b905a82a6e416a0a904cfc83041720b5c105c82d4133820b905a82a7e41720b704cfc82e416e0a9b905b82a4133f20c105c82df041720b704ce082e416e0a9f905c82dc16b720b705a82a7041720b705afc83dc1720b7f605f02e016e0b205300dbd817c0b805b82c812c036f605f02e016e0a604b00dbdc16e0a701bfb82dc14e097f705f82dc06fee0bf05b825efc16e0a701bfb82fc16e0a7b7059829c06fee0b7059829fdc17e0b7059fc83d41720b5f405e02e016a0b205200d3d01780b805a82c8128034f405e02e016a0a404a00d3d416a0b3052df02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805dde0bf05780bfb01780b005682a814808cec05802b41540a404600b2c415a0a5016f402e01600a90530290111d00b805802a414c0a40147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051720a905280a6e41520a5044d882a414a029b9054829c053720a90538226a414e0a5014d4829c14a089b9054829c14b720b7054829f9c16e0a9053f382bc1520a7,0xe300e010dd20da30d740d450d160ce70cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b400b110ae20ab30a840a550a2609f709c80972091c08c6089708680839080a07db07ac077d074e071f06f0069a064405ee05bf0569051304bd048e043803e203b3035d030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7b837c1ae0c7f706b834c12fee0d7069831f7c1ae0d3063ec835c18e097f706c835c18fb20d7069831fe41ea0d906af083741b20d5f406e03601aa0d204a0153d01b80d806a8310128054f306b83541a7bc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e02777837c19e0c7ec06e034019a0ca0620233b01b80d0066832811804ced06e833418bd00d8068032418c0c40447403601a00c90630220091d00d806803241880880246c832418a089d9064831c113b20c906383175c1920c7023f3835c1920c7cf064831c08fce0cf064831f5c19e0c9063f2833418a045d5066831408bca0d50668317541920c5022f283541920c5cd064831408bca0cd06483175419a0c9062c001820be05e02e01600a080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00206082e4162041c105e8284083820bd05c81070417e0a1020e082fc172041c105f82e4143820bf05c82c70417e0bd05cff030017e0ba05b027807dfc0bf05d02d815c09e01f7f82fc16e03fff05f82dc15ffe0c105f80fffc1820bf057e082fc16e03fff06082fc16f820bf05b82bff417a0b501efe830417a03dfd06082f415bfa0c105e82d7001720b605a02a0130038,0xe5b0e2c0dfd0dce0d9f0d700d410d120ce30cb40c5e0c080bd90b830b2d0ad70aa80a5209fc09cd0977092108cb089c086d083e080f07e007b107820753072406f506c6069706680639060a05db0584052d04d6047f0450042103f203c3039403650336030702b1025b022c01fd01ce019f01700141011200e300b4008500560000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3c41da0cd056fe83c41da06dfd07883b419be20ed0728337f41e20ed072fe83b41d60adfd07683ac19be20ed0758337f41e20ed075c001c20de06e03601a00a08003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20a1030c041c20d1030f08364142061e106c83440c3c20dd0508187841ba0d9030f083741b20a18083841ba0d98083841be0d9e106f8374143c20df06e8367801be0da06b033813c05efe070037c1b40d604f017bf81be0da06b033813c05eff06f835c0bffe0df06b833ffc1c20df02ff0837c19e05fff070837c19fc20df06b817ffc1c20df06bf0837c1ae0cffd06e835419bfa0e106e8177841ba0cd02efe83841ba0cdfd07083741abc20dd06a8337801b20d606a0320130058f806c83581a80c804c01636419209902cfc8364192099f90708364133f20e106c8327e41b20d504cfc83641aa0c9f907083641abf20d906b8267641ae0c904cfc83641ae0c9f907083641afc20d906b8327641ae0d504cfc83641ae0d5d906b8354193c20d906b8357e41ee0d906bf0837c1b20d7f606f03601ae0c604b015bdc1be0d704bef835c18e057,0xd4e0d1f0cf00cc10c920c630c340c050bd60ba70b500af90aa20a4b0a1b09eb09bc098d095e092f090008d008a00871084207ec07960740071106e206b306840655062605f705c80599056a053b050c04dd04ae0458040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4005e002f0000) else (0xf907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f906c82e40f3f20f707a82e7e41ee0f506cff03dc1e40e606b02d80edfe0f706b82dfe41ee0b703bfc83dc1ae077f907b835c16ff20f707382dfe41ee0e706bff83e41ee077ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e6077f907b83cc16ff20f7079835ffc1f20f7079c041fa0f907afe03e01ea0e406a02d00e9f20f506a82d7e41ea0e505afc83d41ca0d5fd07c83d40ebfa0f907a82d7f41f20f506afe83e41ea0e5f907a83cc1abfa0f907a83ce000f107703b01d00d00584001e20ee07403401600708003c41d80e806802c00e10107883440e3e20ed05881c7c41de0b1038c041e20ef038f883bc1da0718083c41de0edfe07783a81cc0ce05701bbfc1de0cf057ff83bc1ce0afef075833c15ffe0ef07582bffc1de0eb067f883bc15e06ff1077833c0dfe20ef06782bffc1e20ef037ff83c41de0afff07883bc19fe20ef07382bfc41de0e7067ff83c41de0e7f107783ac15fe20ef075833ffc1e20ef075fe83b419a0adfd076839415bfa0ed0728337c41da0ad036f883b419a06d,0xd280cd20c7b0c240bf50bc60b970b410b120ae30ab40a850a560a2709f809c9099a096b093c090d08de08af087f082907fa07cb079c076d073e070f06e006b10682062b05d4057d054d051e04ef04bf04900460040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x1dd02e7641b1d702b7541a9d306973c19dcd06672c195c902471c08dc10206fc07dbd05e6e4071b705b6d4169ad0566a4151a70536941499904c65c12d9504a4041e20e1060c041f20f1070c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9070c041fa0f9078c041fe0f1070c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83d81dc0de05f01fbfc1be0bf03fff83bc17e07fff07b837c0fffe0f706f82fffc1ee0ef03fff83dc1de0bfff07b83bc1bffe0fb07782fffc1f60ef06fff83ec1ee07f8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0f4076037017807cfd07a837417bfa0f507682f7f41ea0ed06efe83ec1da0ddfd07d83d41bbfa0fb07a83b7f01f60f2075036817407aff07e83ec1d70007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f607a03a0170078,0xb450b2f0b190b030aed0ad70ac10aab0a950a7f0a690a530a3d0a270a1109fb09e509cf09b909a3098d09770961094b091b08eb08bb088b085b082b07fb07cb079b076b073b070b06db0684062d05d605a705780549051a04eb04bc048d045e042f040003a9035202fb02a402750246021701e801b9018a0134010500ae00570000) else (0xa803400bc00bc08ddf7e8bcffc08b03f7e022c0f9f008b03c78022c0e1c008b0306b022c0ada808b02a67022c09d9808b02664022c09116043c00458102d8116036b404580d2b811602eac04580b2a0116028a3045c5808e6011601893045c5804ffc1e20e103f81c40c3f20f107081e40e2061ff07683840fe06d030fc837c1aa07902f8157c41c20cf038818409fe20e106681c40c204df907883240f2071024ff838419207f0308127c41c20c90388184093fe0e106381fc0c2047f1070831c0e2061023fc835418e07902a811fe41e20c103c81c4083f20ed06081e40da041f907083040f2061020fc837c18207902f8107e41920c103c81240839a0c90608134092041f906082d40f204101afc82fc16a07901f80d7c41820b30388104067e20c105681c408202dff06082a40fe041014f8830415207102080a7fc1e209903f81c4033f20c904a81e4092015f105482540e202900ac02100ff83fbfa07cfd83ebf2078fb83dbea074f883c3de06ef483a3c2060,0xbb00b910b810b690b510b2f0b0d0aeb0ac90aa70a850a630a410a1f09fd09e809c609a409820960093e091c090708f208d008bb08a6085d081407cb0782073906f006a7065e061505cc0583053a04f104a8045f041603cd0384033b02f202a90260021701ce0185013c00f300dc00c600b0009a0084006e00580042002c00160000))) else (if page < 14 then (if page < 13 then (0x7b02f816ef816c097ec0ba05bbe05d02df1030814788144093840a2049e2051026e1028813688134093c40a204fc2051027d102781268813c09be80ec067c4082031e2031014f101880b6080c405bc406202f82031017e102080870808403304042019be03f00fdf00f805ee80f403b7403a00df403a00dba01d00afa01d00af402a00db601fb601dd1028d880c68404344063440438808688026880371006d1007c200ff006cf017803ef00f803e7803c00f7803c00f3405a00db403a00d9a00d002da00d002c7013801e3805c00f3805c00f1c01e007b803c00f1c0120079c012007b802400f1402a0059402a005,0x77707560735071406f306d206b10690066f064e062d060c05eb05ca05a90589056805470526050504e404c304a204810460043f041e03fd03dc03bc039b037b035c03480334031f030a02f502e102cd02ba02a60292027f026b025802470226020601e501c501a40184016301430122010100e100c000a100800060004100200000) else (0x39418a0a5f50728297d41ca0c5ed0728297cc1d7d60e7f3072f38397c41c20d1f10688327841a20c9f10688337841a20cdd10668327c41a20cfe1068833f4419e0c9d10678337c41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b7841820a1e1050826704142099db045dd822e7c1173a08bd0058028011c08c0446882c744143620a1d1044d88226841131600bcb045d5822e3c1171a08bc9054822724132089a904c82262c10f16085f6077039f5039814fd81b40d7a40ce027d2067023f7034819f4819404ba40ca045da069032f981cfac0d7ec0b604b,0x7720750072e070c06ea06d506c006ab0696067406520630060e05ec05ca05a8058605640542052004fe04dc04ba0498047604540432041003ee03cc03aa03880373035e0349033402eb02d602c102ac02970282026d02580243022e0219020401e201c0019e0189017401530132011100f000cf00ae008d006c004b003600210000)) else (if page < 15 then (0x8003841bc0d00648280132060bc03f41ea0b504001e40d005801c7e83740c205db0038010006102f01700b11905701a00a003e01c00c005e02d014809804000e0044b815c03e01800bc05a026012803801bfa0f406c035419a0c904a0152000f906082f81600990204001fe0f9074035c17009903c58413005801c00800320160044a40a00300100038018008b404c01d00b003c01c00d404802000c8050011a809c04c025412408402a8066000fd07d03d01e00ea07202f015807cf107282e016a0a904400a3c01da0ea07203301590007c83a01aa0c905c02d40f10007083701b00d00588183fc1fa0f907a03a01b00b803c68033415a0a90500238111fa0f107083601aa0a003070035010007403081700b00550280110040014e006702000dc06102f01600a004f023008001d0007e83041700b5058028008203f9702b80fe07101f00c005e0260077402e016a0ad0548220051fa0f907a03c41b00c905c01e2ea07203501980c80420117f83041780b805802800816105701b807c030017809801da00b0050022c111d00d5068032418c0880247e83841820b805a82c0081fc0ce04001fc0ec07102f014009e04601f003be01c008003c81d80d006102f01600a00380107e83841b00d006081800bbfc0f004001fc0ec07103701a00bc05001f00c3f41e20c105e02e0140040fd07083041780b80580103e41c20b7054826412c018ff07883b01d00d005801c3f41e20ee07403401600709602b00d803c01a80c005a0290065f81fc08003f81e40dc05e01f00df6016e0a004c8250110018d806b82dc1520a004c8062e00f004001fc0e206802780c3f81c008003f81d80dc06102f01700b003e0107e82c015a0aa0520230059ac09e04c025c12408602b8066c00e004001e40c205e0280067dc1e60b3f7079834fec1ee0f3f507982cfdc1ea0f3fb07683afbc1da0ebe7063829fdc1ce0a7f7073831fbc1ce0a7ef073831fdc1de0e7,0x163015cc155b152c14d5142313a5134212eb1287122311cc113510d210540ffe0fb50f510efa0e970e410deb0d540cbd0c4c0bdb0b850b220acb0a750a1109d5097f0929089207fb07a5070e06b80662060c05b6056004ef047e042803d2036e02d70281021e01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 16 then (0x10007e03041700b405802b014009c02000f29e050018008001c00c00450018008003f810407002f01050010007f02080f007003001780825c0ae03f813c08202f013003a580ac03e81340780300168092800c004001fc08203c0178082800c004001040700350168083fc1f20f407883a01700b703c4001fe0f907a03a01700b703c7f83e41e80e806082dc0f11804c018409203801000640280089402a00e204901c00a4049fe0f907403841b00b805b81e2000ff07c83a01b00b805b81e3a01700b705782a4110028b882000c205e02e01600a0020ec06e03341940c40267302d81500a7051021806e029b803c010007103601a00a0041a082d80ec03e01c00dc04c016e006b02000ec06102f01600ae050023008002d4006001f408203e01c00c00413605b01d807c03801b80bc052016d605b01d80bc05802b811807c03801b809802d2e05701fc0e2037017809801d2e05701c409e03e017809bb81bc0cf065031809d4006002000fa04101c00b4041d00d80648318188048a083f010007d03a01b00b803c8c830010004101f00e00600208003841bc0dc06c0183e41e20ec07082a40e1e20e106f0360182060f406c035418809403e817409b4806401a00b005502681240115606b01fc0e605e02c015c0aa0468003f41f40ec06e02d40f91804c01840ae03801b8064011fe0fd07c83a01ae0d503c4001fa0f907b03a016a0a903c4001fa0f907b03a01700b503c5c01e008003881ac0d00500187c835c1700a004c8220030017e406a03301900b404201d008803c01c009002bfc1e20ee07403841600709602b00d803c01680a8049fe0f107083601ae0a00307403601ae0cf0648220091fa0c1051021810807902c8067f41c20d806a8340182060e405a02b014a0860427f83f41f20f607403601aa0788c02600c205501c00d4032008e806082a414c0a404cd801fe0df06782000c20580280083e41920b8050026412c094a703380e205e028013c08c02fb0038010006102c014009a0450100037c015c08003881b00a004f01f00c005e0268c838010006102f01600a00208003fc1f20e806b8324170078b083c010007103701b00a0030,0x18b1182617cf176b16fa1696163215ce156a150714a3144d13dc1385132212be1268120411bb115810f410900ff90f950f240e8d0e290dd20d890d250cdc0c780c140bca0b810b380ad50a710a0009a9094508ef088b082707c3076006ca0674061d05c70571050e04b8046f040c03a8035f02ee0298023401b6012c00c800640000) else (0x5e01f008003f81e40d005701c0067f41820be05c02c01400408003041780b70580280081ae0c906082dc13208800c5e01f008003f81e40d005801b80665c0ae04302100e204f01f009be013008003c81a00b005502080d4032008ab03580f207302f01600ae0520234001fa0f9074035417009903c50018008002080f006e0300105301fa0e106e81b00a004d02200329c0ce03701b40bc05d028013c09a0468c02600b005502080d40400190045e010007903981a00b005702a80e2000f907083701920a003053019806c02e014009a044016c6013005802b810406e0190044a015006802080dc05e0290044b8210030017a704200a004f520a7042009e6412e08400bcc82240911c05a02700e805c01e00e004801e00a0036040b403a00f007002400ab4816807401e00e00480155f02d00e803c01c009002ae2050018008001c00c0044b40a0030010003801800897814006002000700300116102800c004000e006002232050018008001c00c00455c10c046013005801c008003dc410c046013005801c008003d2410c046013005801c008003c6410c046013005801c008003d0410c046013005801c008003cb41080440120050018008002d841080440120050018008002c641080440120050018008002dfc1080440120050018008002d041080440120050018008002f4307901cb8183a81cc0e403501980c9d08e060e607201980c9798b7a0a20115bc2d3827803d698afa09c00e64c31182e8075bb8d8a0da02d6c706d016b771b1f631a7f621a774f19df4e19d71117ee000ff070837019e0a003046013006102b810406e0190046a02d0138095042015406b1907802000e206e03601400614902800c004000e006002282050018008001c00c0047f83d81700b7053025807e036,0x146713f613a0134912f31282121e1194112310bf105b0fea0f6c0efb0e8a0e330dcf0d6b0d070cd80ca90c7a0c4b0c290b9f0b480af10a9a0a4309ec0995093e08e70883081f07bb075706f3068f062b05c7056304ff04da04810435040303d1039f036d033b031602fe02e602ce02b6029e0286022f01cb0175011100ba00630000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x8c02600f205802a80d40320169702b80fe07101d80bc05a021fa07b03d01e60d20595f81fc08003f81d80dc05b01f53821006e0278003fc1e20e806802c00de04f017c001fe0c105b82a4140040a4821808c037017805801c008003f403601ae0d00648220090047e806082e01520a404400a3e41e20d806483101100489704b015c0ac03701b007c03c01800bc05a02a9402a00d003501800a404c008a90448062000f907083701a00990305c01e008003f81c40d804f0184001f20f307402f81700b705301e006dc009804001840ae04f01c00dc0320088003c41dc0ec07401c2e01600a905302200e206901cd301fa0e106e81f00e2055026812405b8009802b815408203e01b80d406002d00cc6418004101f00f007003001050010004101f00e006a03000ecd816c07602b80f8070037017801e3009802b80d405202000c8016fc0fe04001fc0f406e02b80fa5c0ae03700f806002f014801e000fd07c83b01b80c105a81f2fc0fe03f81f40ec06e02f00fbf41f20c105c02b41400408003e41d00d805c01fc0ee057a603841ba0cc064831410c084038814005b1804c015407002000c80580110007e83e41e60e806c035c0f1c502a8137e81dc0ec07583281550006082e016e0af0500103e41c20d902b0122000e106c035c19e0a00305c01e007103581a00a003001780b7d01780b705a8290128034bf03f810007f03c81c40bc037017df81fc08003f81d80e205e01b80be980cc03881700a004d02200b63009802c015407001d00c80223009802c015c07002000c802000f7c07e02000fe07d03a016c0aa03c9b02d80fe07602b80e006e02f01480676603701afe83841b00d006683040c1c20df03f817e5c0ae03f80c005e02a013003a3009802c015403a01900b00223009802c015406a02900c805afc0fe070837c1ae08003f81d80dc03eb50528218108029012c001fa0e106f03601aa0608c02600ae05501b80d40331804c01600ae03701a80640297807c02000f206802a80d40331804c01600ae01f00c80500117807c02000fa0790340154070019b803c010007f03881a00a002f,0x182017bc1758170f16ab167c160b15b4154314e0148a1434139c1338131612bf125b11dd1160111610b310350fab0f470ee30e720e0e0daa0d460ce20c7e0c280bc40b390ad50a710a4e0a0509ae0972091b08aa085407e30772070e06aa063905c8054a052704d104a2043e03da037602f802af02580201019d013900d500640000) else (0x2500a803c81a006e02f01480235819c086042012408fc00c804001a00c205e02c015409a0490045c00fe07103601a00c205001800bee00f003f81c40d806102800c005f0107e83e41ec0e806c02e00f1d00d70678324132048ff07e83841b80d80678183f41600aa052023010c0840164b815c06e03680f806002f016803801bf20e806b833c1920880244b815c08604201b809e03e01b80c005300074030410c08403f81bc05fd80b0055023010c08402080f4059da0ad04302100e206dff07e83841bc0d006682800c16c09e04c025c1240860427602d014409504302100aa04cbf05c029c14009904a02201080188c02d013008604201e40c20550044001e20e806782c015e070fd07c830417c0b805802b40811804c01840aa03701a8064011b00b8050026411003500a8017fc1fa0f6077037817c07ef906b82e014009904400dc02e0078003e41ec0f406c02a40f10007f83e81ec0de05781fa6c0b603b015c07c03801b809800ffe0b005782a814c08e017708324132094044015c06e017c9857d05d028813c09c01d008803c01ce805b82c01520a404400a3341920c504301529c0ce03701ac0bc04f026811a900c803c81c40b00500248118011de0bf05b029c1440860135922be83601700a004b0220031e20d806483101520880244640880350148050018008002eb02d814e09e04b82480ae037f907082e0132088042015c06e017ab03580ec05802b813c08c03700fd501a805c02c01540a404401aff83e41d00d706082e0132078b0038010006102c015c09e020e106482e013209604a0222800c003f81c408203801b80c00414006001f408203701800bc040019ff07883841b00cf0500182000fd07c83a01b00b505481e28204f02480c005e0200060022800c003c818408203e01c00c2000f907883941a00b005681c3441700b404e026412c08401a806000bd00d706803241880880247c83841820bc05c02c0081fa0f107403841600ad0384001f20f307403601ae0d503c46013007902c00dc040019004001e000fd07c83441820b50204001fe0f9074035c18209903c4001f20f4074035c1aa0b803c4001820be05a82c0140040,0x18be185a18111787171616a5164115f815a2153f14c1146b13ed1389131912d0126d121711b4114410d3107c10190fb50f520efc0e8c0e350dde0d6d0d170cb40c340bde0ba20b3e0acd0a770a1109bb095708f40884081307af074c06e80692062105b0055a04f60492042e03ca034d02f702a1024b01e70176011f00bb00570000)) else (if page < 20 then (0xa482600ae05501b80d40330007c83a01c20d705c02dc0f11906a01d00b805802a81100290007c83d01d00d705c01e29c0ce03701780a004f00b801ec008003081780b80580280106fc0fe04001fc0dc05e02b810406f2805401a0082037014801e6c0b603b010407c037013006402d4806401600a004f024811000ffc0fc04001fc0fa07a03b01d00dc06c02f0172000f9074036017007d03a81a40ab0006082e01600a003e80f405bfa0e106c0334182060b003800fe07103081600ae0208003fc1820b805782800811906401a00b005502681240110007f83841ae0c90500182c00e003c81840b80580280107da0fd8003841ae0cf06482800c150098034016007003701800a4040019004001e100a004401780b404802000a00380100059402a008203701780a40480088003041780b505802640814806401a00b004f024801ff41b00d50690310128054ff07e83041780b005782800811804c01840aa03501480640117007e83b419a08003881a00a0030d604301e40ec05e02b812404c016007002000ff20f1070835419a0a00304001f20e106a8334140060fd07883b01d00e105801c3d01b80d706a8310128054fd07c83841bc0d806a8183e41c20de06c0340182060ec06e034019408c04302100995606b01d80bc05702a811802dac09803b01780ae04f024810406e0190047f030010007f03b01b80bc04101f00e0060020b0038010006102f0124040019f906c03401920c60548123b01780ad055029005929043015c09e04601300640100079401a007003501680a404c0089a02d00fa07401c00d405a02900a4a015003801a80b40520260044c02100b005502680e005a02900c80580100058c83580ec05e02c015c08c016b605401d807c03701800a4048019004001fd81bc0d706a833c19209602b6601b00b8050026811006002000700300110007e83c41d00cd05801c2c00e004001fc0c20580278082580ac03e81b006a02d0148032320840268124048014006002000b0007c83a01b00d706082dc0f10007e83e41d00d506482e00f14c07e83841ba0c9062821810807102800b6a80d403a01700b00550268124029c20dd03e81765006801b80d406002f01680a40113605b00ec07003701a80bc04c016,0x19a0194918e51881182a17c6176216f1169a162915c5152e14bd1459141013ac135512f1129a1236122011c9113210a810440fed0f960f400edd0e790e080d710d1b0cc40c6e0c180bc20b6c0b090aa50a1b0984092008ca0881081007ac073b06d7064005dc055204ef0465040e03aa034602d50271020d0182011100e200710000) else (0x14e07f83c41de05e028013c02e007a8028013407003501680a404c0200070022580ac036013407803501680a7841920b004c822c1114806401a00b0050024803c010007f505a02b014a0a204200d405b2c05601c409a03c01a80b4053e00a804001c40d005002680e006a02d0148022000ff06082dc1600990204b015806b02680d406002f016c001fe0fd07883bc1d80e406e035414407c8003fc1f40ee06b82f80fd800ac04001b009a04101c00d405a0290105801fe0df06b82000c20580280082000ff07e83c41dc0ed07303901bc0d705101fac00fd06e83340f206102c0140083800ac04001b008203801a80b40520200064bc18008002080f80700300104a418008002080f80700300106002b010006c02080e006a02d010001700150080034010407003501680a40400089a02d008203b01c00dc06a02400a7e83cc1b80d806b8354128054a7052019c0c803701600a004f026812408c00e0068023901680ac0528288108035002e002b010006c02080e006a02d010003000bfa0f5075039816a0a2e406a032018a08604275039016e0b505982bc14e0a2e406a033018a055002ff83c81e20ef072028bfc1ee0ea07202dc145fe0f907b83a81c80a2ff07e83ec1cc0e405173035819c0c704302100af9d8c9a042e406a032018a0840227903a81cc0e405173035819c0c7043011b981ac0c8063821808dc80cc0640314108044be03f010007f03e81d00d603c016c640a004f01780a404000c0044a015006801c00bc052007c105b82c015208b01762306d02e80fe07d03d810af00f804001f40f206502c00e00537807c02000fe07d03c81cc0b00388003c41d00d005801f40da02daf808b9904480a3401600a004c822c05140060010407c03801a80b4041fe0f906082dc1600a00207e83e41820b50580280081fe0fd06082dc16a0b00504001fa0c105f02dc16a0b00204001fe0c105e02dc1600a90205240a004f026810405e02d0100022e2050027813405e02d0148080011fe0e106082dc152040fd07083041700ad0205c01e008003881b80d80688003f81f20f407903a01cc0b805b01fc0f0037,0x184917d8174e16ea16a1163015cd156914d2147b1417138c133512ab123a11a2113110a710430fdf0f620ed80e670e040d520cef0c650c1c0bd30b700b270ade0a950a4c0a0309ad0988093f090308ba0871082807b7075306fc06b3065a05e90578051404fc04da0491042d03d70381032b02c7026301f20181013800ef00980000))) else (if page < 23 then (if page < 22 then (0x3f41e20e807082b40e1d00d806b8340192088034811fc41b00c906202a4110071014c600c205802a80e006e03500c801f601ae0b7054826412808800c5801c008003081600aa0500268082800ff06002fc1000710308104071fe0fd06082dc15a099f004001c40d005002680c005a02000700233018008003881700a004d02201040700350168082820f004001c40d005d02801340600200070023a01820a90520264110028a703380dc06102b814009e0079a03f41820bd03a00e006a02d0148052c00fd070037410006102c01400410007f83841b80d70648183fc1e20e807082bc0e1c80d4066031410929042015409a035012002000bca0d806a83401920a90440123f41c20dd05a0254108035d405a027012a08401ae002d010007402080e006a02d0148080029c0c0e406a0330193b81bc0d80680288132092044021810804e00c5c01e008003881ac0a003001780b68810c08402d010407a03500f5c01e008003881ac0a004f02680c2f81600af05302380e206f027c001fe0fd07b03901bc0be05382880fd3407e830417a07401c00d4048014aa03500e806102c015409a014002f802a01080790348013a019209904201500980480027f83d81820b7054829812c036e806a83341920990247203501980c5042015409ba808403a01840b005502680d4048008002ea02100e805c02c015409a029012005000bfa0f803f01e40b004901a8062580ac036013408203501800b400bfe0f107782d814e0a2043009a000ff07e83c41d60e80384001fe0ee070835c17c07e03bfe83841aa0c90608183fc1fa0ee06b833c17c0b703f5c01fe0f007782000e206802800c29208402200d405a0140040017f41d80c1058022c059fa0ec070834011604c8003fc1c20dc06b83540c12c05601b009a04101a80b40532e05701b8082037017803800f58084036011007803501800b4028008002d240a004f02080bc04000c0047403901600ac054829814408804200d405a028b805a028013809904b022010805501a8063100da05402280b003800d00500125c0ae02080ec06002f016809801d6107802000e2068028013408a0300100038011710b003800f206102c014009a04502080c004000e00452019006802c0140092027004001e500a805281c409203801a80a7fc1fa0d706782dc15e07e,0x1a721a2919c6196318f2188f181e17ad176416da1636159e154814e4146613f5139e1355131912b5125211fc11b3112910ea10530fe20f7f0f0e0eab0e2d0dbc0d4b0d020c9f0c3c0bf30b9d0b130a890a2609b5095208fb0897084e07eb077a071606cd0684062d05c9056504db047703e0035602e6027501dd012b00ba00560000) else (0x7803380fe07903881a00bc04f02300c001db00d6050027813208804302100a803400c7802a010007f03881a00a003801800bc052007ce06601c40a3f20d806a82d41400990440063f818008003f81d80dc05e02080e006e0300104b01fa0c105e821810807102680d40600059702b810c084038813c082037014fe83401920c1050021810806002a500180079030810406e02fbc03e016809a03d01d00d003c012006802bfc17c0b605802bc1540a8051023810c0840177f835c1920af043021009d4006001fc0f204101c00bc0414006001f40f204101c00b4041ec0e106c035c19e0c904b015b801ac08003b01840bc05802b814004000f003eb83401940c9047021810807f030817f0010007f02801040700300178080018008003eb832416e0b504c8250031d00b7057826411008604200a3841920b8058028813208604264831c10c084027811e6c0b603b00f8070037014806400fdc0be05782a814c02eff07e830416e0b502078038010007103701840bc05802a814009a030016ea83241820b504c8063c015008003881a009e03801b80bc0520088003fc1820bc05c02bc141fe0f1077839017c0b805b82d414409601b6f83581a80d3049015c0ab5606b01d80b605802b815409e016f006702000e206802f013c08c02fd805a82801320960440062000ff07d03d81dc0cf06002000fc06102c01400820380187e83c41da0d40628213f81c00ae03f81e40dc06102b80f806002f0137f038010007f03b01b80c205e02c014007c020fd07883a01a00cf05781c3f41a80cc06282f01700b504a0210069f00a804001e40d006102b80dc05e0290046c03401920c605482200f2071034dc01e008003881a009a02dff07e83841b00d006782800c14004001fc08203801b80d405a020f107781fc0df9a0c906082b414008e0447603141600ad05502a014408c01a80b0053800ac05402000a004101c00d405e02d014808000b7e07f03841be08003f81d80dc03ec0042020008804101f00e006a02d00a002000bfa0f207683981c80ad05150410804401a80b4032008002f402e0152088043021006c02e0147a03b01b80d8064828810c08402a0133fc1e40ef072033c1456107801fc0e206c030814006002ff806b02000f207603a01a00bc05802b811802d2e05701fc0e203e01800bc04c007b803c00fe071030814007a03001780b401b0007883b019e0af0385c02580f005602000e206c02800fc07803001780b40193605b01fc0ec03801b80bc02c007,0x1c7b1bf11b671ad01aa11a3e19a7191c18ab183b17e4175a16c3166d160915a5154214ab142e1397134112de127b123211c11178112f108b10420fb80f610ed70e810e100da00d4a0c8b0c420bab0b140abe0a4109b7094708f0088d081c07ed0797070d066905f80561050b04a7043703ba03710300026901f8016d012300710000)) else (if page < 24 then (0x1f20f107703841600a90387e83841820be05c02b7c41dc0e807083040e1520a5043021006a025e1064826412c09400c6402a01300890430212d01580a80528210049c80b40540294108024e405a02b014a0840125b02b81500a7043009b9816c0a8053821804dcc0b6057029c10c026b404e026012a08400a7803801a20ce06603235816c09e04b821802dc00c00508278138098ff07883841b80d706a8183841aa0d0064822c10c0540264a015006801c00c0052017004001f841ae0d0064822c09dfc0f106002d81600a8051022c10c02ef107383601ae0d006483100918007d03c814009a04101c00c005a0200070023be0e106bfe83a81cc0e106c03541a40c40510152e00f003c81c40d806802801066e0fe04001fc0ec07102f00dc05fb141b407203501980c805afe07802000fe07603881a00bc04f02080de8813c09c0430210092009f006b83041500a204c824811208604001fc0f206801bdc01e00d7068032811c08604202000fe0710340140061b00b4050026411008403c815008203900c4b015807d026810406002d01253019806c02d814009a04401680330010c0800230104070037017808002c008003e002a010007f034010407002f014808000ff40f207703b01cc0e406502a8145da0b405601f40e803801a80b40520140064b01da0ac03e80d405a0290066002000a004d02080e006a02d010005c00ffe0fd07903c41da0d005802a41440708003fc1f40f607703801ae0c004001f80e206102e01040714e06701fc0dc061028013c04e007f004001c40dc06c02800c004000e00600235c19209904302100f205402080e4031fc0e106f83681ac0ce04f01fe8204f02680c005e0200060023c41a00c00540288140092044021810808003f81f40d0038fe06f81840bff80ac04001f40e805c026810406002d0126082fc16c03f9402a012408604201e40e203701ae482e013209604302100a803400c50415c06e02080dc05e00e003e002a00fe0790340104070037014808000fe00a804001c40d005002780e006002f014801ed81680b3051024810c084a0030014408604202000b404101c00d406002000f78839c1b00d706482200914409e04e02181080060026b83541920b705a82640314006001fc0f204101c00dc060020f00670218108051,0x1a3119db19921949190018b7186e182517dc1793174a170116b8166f162615dd1594153e14db146a142113a4134112aa1287120a11a6113510dc10520ffc0f4b0e990e0f0dab0d3a0ca30c190ba90b1f0abb0a3109b408f5088407fa077d071a06b605f805c9053f0510049f042f03cb034102aa025401af0159010300ad003c0000) else (0x2000f907a03a01b00b905b81e2ac0d603b01780ae04902300dc0337807c01e40ec07102a80e006a019b803c010007103701400920298c811806e02f00c801e300a804c01c40ae04901c00a404c01900b001ea00d004f02480e006e030014805800f90098034015c0a004901c0080032008003e402600d0058028012407002701000640100078c02a013006802c01180700300148098032016004001ff41f20c505e02d41580a804c8250108034012660314108049022f883841b80d806803040c17003c81c40dc06c03081400539009802c014009204602200e004001900a0022e20e006702000fe071030813c09a020006ca40e204d01800b404000e0047e83d01e20e106682f00f91804c015c0aa03801000640100058003e41e80e806c03001680a804c01e00710007c83d01e40f107503901b00d705101e2000fd07d03d01b80d806a83481720b503e0153c41b00d5064830015006102c80630015008604200e406be20e106483001680a8051026412408604202000a00380104001f20e806a832416a09903c4001e20ec07401c00de04f017c001e20e806802c00fa06d026ff03dc16c07702bff83f41f20f707883a01cc0e406b034016c0b00517c83dc10807702b8012000fd07b83c81e20e807303901ac0d005b02c01440769402d81680ae05402181080680148022000f107603ac1d00d0057c001f20f207883a01cc0d005682880e10007f83e41e80e806c035c0f1f20f407403601ae0b805b81e3141680a8052828810c084a20430210052009f106001e40b3f80c004001fc0fa07402e0104076038c004001fc0a004101e00bc04000e00600228811608604200640130007f83c81e20e807303901a00b0056828bc81740b405980cbc81740b605980cb0417e07f01fff03dc0f2077d4062811400b820b903c00e6020e10408106fc08203ff907a81f40eb800a8040010407803701800bc05202400478038010007103601840b005702780bc041c008003081700b005001e007402800cf006001fc0e206c028010407002f0107f83e41e20e806a82e016e078a403200d006102a8134092008b001fc0f206102e016009e020ff07c83c41dc0d005481c3f41aa0cd06482300da05df906a82d41320960440063601aa0c105a8264110018,0x19de197a19091898183417ea175216d5164b15b41502146b142f13d9137512de125311ef11991128109d10120f7a0f0a0ec10e030d9f0d3b0cd70c9b0bf70bae0afc0a7e0a2709a9094508e2088c0850082107a4071a06d10646060a05ce059f05700541051204e204c004910407037d03000283022001bc0158010200ac00560000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x5c02020fd078038411607103701a00a1a00a004c822c1080370138012980cc056022c0e205c0280134089c20df04302100be04fb0053022c0e206f027d3821004e007f907402c01520a604c8220051fa0f907403841b00b805a81e3841a008b04201c40da02dff070833c1920990430210102071020ff83e41d00e106c02dc132078fe07e03ec117e20d0054828013208bb4042015403201500250018008002080ec0700300107c02a010007903401600aa03501800a4048008fd07682180e206d0037e83e41c20cd04c81823009802c015408203500c8022900d4066032011606802c0124011f20f107083781400990306002600fa05802080f806002900c80580112e05701fc0dc03701780a401dd00c105a82b41520880145840a004d02080b404000e00453819c07f03701840a004f024801e680b403e815407803801a809000be207902080e7cc1ae0b805b82d414c09601b6f833c0c205fee073034019e0ca064023810c0840277f83b81a00cf047021810804e024811c00f9e0c70430210092047a403200b0055026812408c008a0030010004101d80c005e02d01076034019a0ca04601840ba055f306b82f81700b705a825806d6106401600aa050026812406002d010002000fe20c903c81040730007f83e81ec0f107202f81700b705a828812c07e01b78839c1700b705482200514006001f40c204101e00e005a020cc03881700a004d02200c005a0200070022c00e004001840b00550280077fc1cc0c105f829c10c026b003fc1be0cf04001840b0050020c001fa0fa07c83981c80dc06682f014407c8003f41f40f906e030416a07c9b02d80fe07301f00e006e03501374035c1a00c904c82200d2047d805c028013208801b805c00f6008003841b80d8068028010005c02c0140033e00c003f81c40d005002080e005e0208c04001c20d706782800c0038010006402c0088003e41c20de06e03241411902a813406a02900a002000b0007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ac0d406983481980cb0653a01b00d006482200aa045002fe83e41e20e506c0324170078fe07783841be0da06b031c13c07f8003c41d00cd05681c2ae0fc04001f40e806c02e00f2e00f004001e40e206502800c005b5606b01e40e605802b815408c016,0x1aff1a811a1e19ad1964191b18ec1889182617d0175316f016c11678162f15cb153414eb14a2143e13cd137712ed1289123311cf115e10ed10be105b102c0faf0f250edc0e780e070da40d410ca90c6d0bbb0b650af40a6a0a0609b0093f08b4085007df077c071906810604056c051504b102c6026302000190014600e200710000) else (0x6082c0116029013801f841a008b03881bc05f48064022c0d005702a8143601ac0c105c02d811608800c7f83841b00cf0608183901680a8052822ff41c20ad0458133fc1f20f704b822c02d1805b026011605802b8104032008ff07e828011606002c8124033d80e405802a011602cec072034019008b0267603541a008b0267c830017209904582000e204902080d405a020c0054022c10007102481040700350168080011fe0f9074035c18209903c5001920af04c822c108078038813c08203901680a4010004ff07c83c41b00c905c02dc0f170068832410808003881b80a002d0024c822c108071037813c00929036814007a030016808001c008b0038010006102b815409e0209b03fc1fa0f907403601aa0b604c821810807801f00dc04c007a0838019208b04202000e206802e81600aa05001800800092805402100f207102080dc00e004b004c822c108071037813c092004e104c822c108004e106402c0116084037813805dc208b04201c40de02f0027f838415e08b042013b8419408e0430210092047003fe83841160840368130009fa0f906082e014008b02000b3841620990458210009fc08b04081c40c3fa0f907403841800b8054026411608804200e4053fe0fd07c83a01c20b805b026411608804201e002de00a804202000f207103701b00700260040012e00f0070822c10808003881bc0d002f002708324160099045ca01e20a803c81c408202901300225c0c105f82dc10c084038813c04de20e105a82c011608403881b7b016a0b004580b38413208b04201c00094006001fc0fa04101f00e005be20d8068033c16208b042015c08e004a003000fe06102080e005fdc0b705802bc11602e8003f81e20ef06783041740b605802a014009e04302100fe06802000dc052008003c001f20f107403601a00b805b82c01440780387e82c015408c043021006a02c0148096800f906002e413208b01c00bc05a020ff07e83e41e20e8072836019c0c704301e008d0007f83f41f20e106803381920c7062826410c084030011b0416208b042009c00940058822c10004101a80a404e020003d001800ac045820008203801a8083f41f20e106a8340132060b104580b8059620af04580b2e00e106802c415e08b04201fc0dc05000252019008b034016009e007b803c00f207103701a00a0041,0x1aab1a621a1919c2195f191618da189e185517e41781173816ef16b3161c1585152f1470140d138f133912c81264119810d910680ff80fbc0f590f030eba0e570e010d9e0d550d190c750bd10b3a0aaf0a730a020991092e08f208a9084507c807710728061b05830506048803f1033202e9026b01fa01a40175014600bb00640000)) else (if page < 28 then (0xa204f027010c08402b806402e004f1058822c059d80d0062022c0994007e83c41d80b004581e40e206d03081340614409e04e021810802f014809c009fe0b0053022c05dfa0ea07303901b80d806b83541880a202a7e83541a00c90458132900fd068032011606802c014009f7107e82a011608003881a00c2038b003801920a004582000f204f02080e62c0f206102cdc41fe0fd054022c10007903401840a0030fd060822c0f2059ee058029811602eff068031811604eb003fc1dc0d004582000f20500270083fc1f00ee070037c15008b04001f80de06a03401900ae0500270104070030ff07e822c0f2039014dc01fa0f004582000f207103701a00a1fa0b505802a815208c045821810802cfe07703801a008b0275201fa0e1064022c0f20680287e83c01c20b105782a011608003881a00a004101c70834016e0b004581c40dffa0fa07c03c01c20be050826011608003f01f00e206e03401600a003f01e80e0060020a403f41c20c804581a00b00508b03c8164093a00c1050022c0f203901be8030414009904580a25c12808003fc1fa0c105c02d415008b03701a0080030017fe834419e0c104581c40db2806002a011608003781a00a003801800bc0417107e82a011608003401840a00380186c03541700b105782a011603900c4a01820a804581a007003094030415008b03400dc060019e106802b011608403881b7f41c20d0062022c0994409e04e021810802f0078012000ff07e83e41c80de06b82f814e0a203f5801f20d906a822c0fe0710107e83e41ea0d404e0254116084fd06082c01160710368136a411607d02080f6800c0054822c10007f01e00c00415208b03f810407f5208b03f810407e02eff07c83841aa0b705a81e2c015208b03f810407f4006002a411608003e80e0060020e006b0340116057023801fe41ae0b705a828011608800c5002500c005b82c011608003400e006002e0148082c415a08b0174b015808b03e81b0082030014803000b5406a01d00b805702a811002928070830415008b0340104060004e106803241160540265f02c014c08b01746013005801b80800320140045201a20cf04581a00c205500468833c11604cc104580a404e004,0x194018d018a1186517cd175d17211697164e15dd156c14ee14bf143413f813bc13801302121011c7114910cc1083101f0f7b0f250e0c0da80d790d230cda0c1b0bc50b2d0aaf0a3f09e80984092e08e5088207f70793073006da069e062d05f105a8055205090498044203df033a030b028d022901b8016f013300cf006b003c0000) else (0x1520a5045809400bfe0d8060822c0a204db805001fe0f00708300116080034014009a038ee058022c08203f0175241fe0f006002c0116068030814007000c0044601f20e106c822c0820380040017fc1fa0e106c022c0f004101cfc836419009904582000d004d0220106d011604101e80b7bc16c0a9053822c05f28054022c0d004101b80bc011fc0ee06002c011602eb805001e00ee060022c0f206801700b2800f1068030015208b03f81e4061fa0f1070822c0820318003f41f20e807083541700788003f417008b03c0164092019e106802e01600a90458063e417208b02080e6800c005802a411607f03e80e3c41dc0c0053022c05dfe0f1057829811602eee06b834011604efe07883b818008b017700320100068030815c0a004f0248080011dc0be058022c05d4007e83c41800b004582000700350180083fc1fa0f9074035411607802b7f83e81d80eb06502bc1555a0a90458218108071036810407a02cb803f41e00b5054822c10007103401340616007f83b819208b04001e40a004e0104601fe0fd07083701920b00548260116079030010405c019b0038019208b04001fc0b80500107602a411604101e80b2000ff07c832417008b03c0104072035f107783b41b00b804581e2820ff07082c014208b038013408200cc005a02b0116080036010407002d0100017e41920c005c82a411607002680e000b800ba05a02c01540a404e023011608604200d4059ee0f507783a81c80a2d0064822c0fe06102fff03c41800b6054022c05d0007f83f41b00c005802b415009804581e0059cc0b6054029c14408b04300a6000fd07c83d81d80dd06c02a013208b03c00b2000ff07e83e41da0dd06c02b4116078e006002c014808b03c813407003001674822ea0116068028013407003001780b404000eff078838411604ea003001600a904581fc0f204101c00c0041a00b00458104050021a0030015008b04001f406a0300107c8364116059a403200d006102b8140092007b003e41ee0e005b822c1000610248082000c8058022c0e000f003c001900b0057822c0e004ea083401900a904582000fa06802c0136000d706a833414008b0307303381900c7043013c093a00c906082c013208b,0x195d192118d8184017f7175f16ee168b160e15d21589152514dc145e13ed13a4134012dc1286124a11e6119d1154111810cf104510090f7e0f1b0ec50e480dbd0d3f0c800c0f0bc60b480af20a7409ea096d08c90880083707e1074906e6064e05d00553053e04b4047803ed03a40333030402a0022201cb017400f6009f00490000))) else (if page < 31 then (if page < 30 then (0x2e00ff07803641820b104582000d00580280132000ff07e830416e0b004581e0098040d805c02dc16a08b03c01840b2019f906683241160880308164033c00d006082c0116071037813805d9a0c906082c013208bb803c01820b004582000d005002780c34011606102f8138092047e006082fc116079038816009e031e10648280116071018e8032411607902c8133f419a0c1058022c059fe0fd07803a81c80e1068033c1920bc05a82b014408b03e5001fe0ee06002a4116079038818405dfe0e7070834019e0c9045ff83f41dc0ec07303901a40ca05b82d41540a2d404201d00b805702a8110048014006002000bf80f1066830011602c8003fc1f20e6070834019c0a004582200c0048b082f816008b034014007e03801800a40480200064a01e20b104581a0070030016fc83001720ac04582000fa06c0100017e41720a904580d2580f106482e015808b03e81b0082005f207883b41cc0cd0517882c015008b02600b3f41e20e10458132000f305c02dc16a08b03c40019a0b0054828011606002c8066e016007f03c41c00c104581c40d0058026ff03c41c008b03881bfe41920c104c825003100064830411607800a8017601a00c105c02c01160780384001fa0b804581e006a015002ff83c418208b0177e83c418208b0164b01fa0c105e822c0e204d0180092000ff0500264116071018ff837c19e09804582000c205802800e006e00880032417008b03c006402a0058003f41aa0c906082a4116078ff078837819208b0274001fe0c905b02c014e08b038009ac00e0064822c10007f02c0134041fa0f907403541820b804c81e30413208b0128017c41920c104c822ee00fe07803801920c104581a00a0030b883801920b805802b81520a004c822c0e2058028010406000c9602b011607102680f0060024bf04001fc0e106e03401820b805b82c011608003c815c08002ff90708364116015002ca822c02a005d8063022c09a045002c6013008b03c81840700140045e02d01600a804580b3e41ea08b00c805400b70070830416208b0340137841920b005482801171804c01e40b004100c8050011c20d804c822c09a045002e0822c0e206d026e082c411602e,0x190e187617f81788172516b5166c15ee1598152814df1496144d138f131112bb1224118d114410ac10070fa30f260eea0e6c0e230dda0d9e0d470cd60c4b0c020bb90b620aff0a9b0a5f0a2309b2095b08c4086007fc07b3074206d1066e063205f6057804ac0448037c0333030402bb0257020e01c5016e012500c1006b002f0000) else (0x1c008403081780ae055028013404802000a002000bfc0f0077839415c06eec072034019008b03881b405b5008b02080e4033de08b03881bfe411607001c8017f01d80c0058022c059f20e106c02e015208b03c01c3e41ee0e005c022c11007102c015c08203601470034419a08b04001600ae0550100016c20fe04001fc0ec071030815c07c02ff907b83801a00b704582000e205802b80f80410007b83041780b805b82cc081c00c804001840b005702781240880200047c83cc1d00d806b8354170078f507003501a00c80458133941520a504580b2000e106c033414007d02e8156000f907082e011607800c805400b5808b038813408803c01200500100059603f41f20e106082e016008b038813404802100cf08304116009b8030416208b03f81c40c204d80030417c0bc05c0103e41b20d5060826011607803881600880240100050018008002f883bc1c00d6068032011604e8003e41de0ed05c02c015209604a022c0f004101c80a0033b80d4068032011604cf907b83641900c7045dc41c00d0064022c0fe071030806400ba00c10580264116028b003801a00c604581fc0e206102c01240337107e83e41c20b8058022c08804000c80175c1a20b804a022c0310007c830416e08b03c01840b2019fe068032411606102fdc41f20e006c822c10007f038808000b4807c83841b208b0278016000ff07e83a81b00b804581e2800c005c022c10007f02080e406a02000c7c83c41b20c906002a41174806401600ae04f02481100114807c83c41c20d606402a411606902c01100820310045c41c00c004c822c100079038816009004101800bc05b3208b030817c09001fa003e41c20d806002a411608003c01040720300105c41f20f006c03581800b504582000d206102080e406d7107c83c01c00d606002e016a0a904b022c1000780308160082036b883e41e00d706002d816008b04001e00c204e02080e7fc1fa0f907b03a016a0a903c4581a000b0007e83601800a804581e0073fa0f907a822c069c20d5068032411604cbe05b82c011602e013fc83a016a0ad0548220051fe0fd07c83d81d00e106a81e3f81c20d006002c0116071037dc01fc0f0070034011608003400c3b01780b004580b2e00f0076833418008b04001a00a1c20d006002c015008b04001c40de06801c0083fc1b20d0064831411604efd068031011604c,0x1b091a651a1c19b9197d194e191218c9186617cf175216d4163d15d9154f14ec1496145a13f6138513081263123411d0118610bb10580f990f500f070e890e400db50d2a0ce10c700c270ba90b520aee0a630a0d09a908f7084507fc075706a505cc051a04b70495043103f503ac0363030d02aa024701d6019a01290092003c0000)) else (if page < 32 then (0x171070034016e09904b822c04c00e004001e800f1058822c10007d01480800337006b82c415008b04001c40a004e00270034011608802b811c00f6007f038011607103081600ae020a403801b20d4068031c116058028013008c008ff06f833c18008b04001bc0c205702801180780300178080032007b804a016208b04001c40d806802800e005be00d706803241800ae054028011608003881800a00380180080009fe0f9070835c1920a00306402180e2058028012408c029013005801c008003c6013008b0308154040008002e74045d93045c581fc0fa07b0330193841160710288017f41f20e106c034019a0a00304001f20d8060822c0fe07702bd8022c0fe04101f809e320fd070834019208b02600a402800c00400162c0f2005b803841a00b1054822c1000710360140061fa0e106802a4116071036810407a006e106802f815208b03881be2c0f2070002cb01f80f106a834018008b02600f00600240064641c20c005802a011607d03c81c009a0380180080018008b6053822c108027a004001c20c0058022c10007002700e00414008083c41da0e1060022c1000380104001820be058028011604001a4001c20d0064828011608903e81740aa04ccc04201b00b805002681100480140040016000e1068032414008b03e817409b160790308016c00ff070032411608003081700b0020a083c416208b02800f006002000600166411608802d010407a03a014007b4019208b030817407a03a00f5001fe0f106002c0116079038818405d7008b044010407e02800fd801fa0e0068032411608003081600a004f01d0082be83f41b40d006482e814409e04e022c0c205d02d010807402200f5001fe0c0054822c0f2071037818409fe20e0060822c09c02e8003fc1e00e006082e014008b04402000f206c02c014009e0400145f02c011607103780bbfc1fa0c105f02e016a040e1068032411606102f816e8212c09402b015006c02800e006002f01680a40480200060023841600a004581e40e2069fe07783841a00c0058022c0dffe0e106002c0116031d8a0da03901980c804f026812fc41920b0054828011716039002dc01f00f0068822c0d2039b803c0100071037014009a02dc105a82c015208b0167882d416008b03680b3c41aa0d004581b40997007803841a008b04001c40a003001780b74018208b03c8104073c20d006082a4116088,0x1b3d1ab21a4119c3196d18fc1864178c1701162915d3152f14cb14b3149b1452141613b3134f1306126e124c11c1114410ee10bf10270f680f2c0ea10e230dbf0d340caa0c390c0a0b8c0b0e0a9e0a3b09bd096708c207e707690720064705fe05a805520486043003cd0384031e02d502b3025c01f801af0166011d009200490000) else (if page < 33 then (0x1fe0c1058026412e08b03c0102c00e006082e013208b04001e00b004f0105c01e00c1058022c100071036014009e0308c026011605801a80800100058c02600b0035010006402c008be03f011608003f81f40d8066032017006b18080032418209804581e00b00200040016300c906082e413008b03c01600400088c04001920c10510278138098045821810807802c00e00400190044001920c104581e0032017003fc834019208b044013c08e0078c02e01600a904c022c11007102c00c4050020004001f0416008b03881bc09f1806483041600a904581e40b002000c803c00fa20c9045813b0416a0b004581c40634806401e40e20500248118032008b803c01820b004581c40d8068028013c0617106002dc16008b04001a007003001700a40414107802c015208b04001c40d80500278118060019004001f841a008b024811400bf20e8070835c1820b703c7083581a00c804581fc0be057de06b034019008b0275241c20d006402c011608003881b00d00300025f81fc08003f81e80dc05e01bf083401920c1054026011608003c81c40d94009403841b00c005a82c015008b04001f40f00380180067841b00d006002e01600a9045822010007803880e40400198c03841a00c9050822c0f207102880e00334107803841b00d006482e01600a904582000f20710360142d811601900b801e300e1050822c0b003500c803e300e106c832414209804580d72418a08b0268117b81bc0d0065023811604ef905c82a4116036a703841be0d806b834019208b04401fc0d2050017d3823010007f83c41c20dc06c032414209804581b80c005001ad3819c08603701780ae05002780640100079a02d00fa05501e00e006a02400cf083401820b0054022c0e206fc1051027813808b04302100520250035842300c105b02a013008b03f80d406002000277039c1a00ca053823811604ee1068030415008b04001c40d806802800e0061c20a804c022c0f207103080e006e030a8051027813809804302100d005801c00dc0600290100064010004ff06082d81600a804580bbfc1fa0f9074035c11607802a5f02d81600af05502a014408e045821810807e0177f83841ae0c906002d815009804581e2a01160710348126e00f007083401900c1058022c10007103601400614107083541a00cd064022c0b0050018008002e0078c02600b003701a8080032008003d241c20d006402c015208b03881bc009c20d00580264116071024f0832814409e04e023810c084024811c009c209904582240e20498c026011606102c01540700370100022000f907b83841a00b805b82c015208b04001e00e206102e0160083b00b8050025011608800c5201f20e006c834013208b0388140052007,0x1f211ebe1e331da81d441ce01c551bca1b4c1a731a0f19ac18fa18b1181917ea17a1173016a5160d154e150514af144c1403136b1307127d11be110010750fb60f7a0f160eb20e760e200de40d3f0c730be80b770b140a9709ff099c0905088807b0075a06f7065305d6059a04f5045003df0361030b0281023801ba00e1008b0000) else (0x17009403701a00c806002c411608404001e40e206802c00dc0600070025241900b004581e40e20618c026011607902c00dc040008003dc02800c0058022c0f2071034018406e020a483201160790388184043fa0e1064022c0f2068030814006f900b704581e40e20619402a011606801c00c004c008b8038018c0b104582000e206802700c2e00f006b830411608003c81c40d005002701070416e0b004581c406370064030416208b04001c40d0058f007083201820b704582000f207102c0140009e20cf05b82c011602ed706a82e016e0a004c822003148068833c1900b805b822c0d006102c01400300078b03e81c6900cc064022c0b00550248118011f20f7070035817008b04401c40b004101b00a2c00e006b034019e0c804582000a0020ee073033419008b0275a704581840be04f01d5f02c0116071037813f801a00c005802781380980458223e41d40e807303901b00d706a82e0144078,0xae509ff09a8093708ac085507e5079c073806ba062205d9056804d1048804250380035e02ed025601d8018f014300fa008a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2137 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (7560+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7560 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7560 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7560 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7560 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7560 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7560 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7560 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7560 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7560 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7560 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7560 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7560 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7560 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7560 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7560 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7560 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7560 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7560 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7560 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7560 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7560 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7560 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7560 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7560 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7560 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7560 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7560 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7560 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7560 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7560 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7560 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7560 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7560 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 25, refAt (2112+i.val) < 7560 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2137) : refAt (i) < 7560 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
  · by_cases hp17_25 : i < 1600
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
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases hp25_29 : i < 1856
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7560, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2137) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7560, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2137
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bd02ea81794178a0e1d0354813f40a02045f01f88132c098a05eb052482ad417de010902f3812240eaa077b03ee4095e0d3205e50208808440bae009f02f980dcc0d620e1d035b80c6410ae08ed0848817d40f22034302a3819dc213a0a2701a08256c0ee20927012b80e34067e062302fb813f40bd2022d022f83cdc0dc60dc101234256e06e60547035b81ad412b507d9804f817cc0bca041101088175c06e606b1070e81adc0632109102fa8151c0d6a07d905138187404ae095b81c181eb4067e03b2812bc42440bea009f02f281044042205d702f980dcc0d620e1d035b80c6411da034101818289c0fc2109d034c8215c0f22034302a3819dc0d3606a902ea817740ee20bf9049380e34071e033f02fb813f40a02022d022f80fc4098204c50036817ac14920a3505f7807a408ea01d903bd806d404ad092782ee817cc0bae037303588387411da109102fa8151c0d6e06b5034c8175410fa03b301c28176414ea04fb02808117c0812108c81a0c17cc06e60547035b81ad41c3a069b034c80d04069203b303d681404070a04c503cb41f660bfa069902f281044042205d7004f817cc06e606b1070e81adc063208570848817d40f22034302a381ad40cee069b02ef81f640bba0a13048d80e0c0f5a02d5022f80ecc0812070902f68329c002e01190621817dc11e301c303ea41f660bbe069902f281044042205d7004f817cc06e606b1070e81adc063208570848817d40f220547035a81a6c0fb20a13048d80e0c0ea207ad004e80ecc0812070904788329c0bed07d9834c8027c0be605e50208808440bae037303588387411da069b05fc8177c0bfa06b7018c8215c212205f503c880d0c0d6a06bb035e81754178a067702e781dc40fb2009d01808249c0bda092f000b80464129a0d4b0752817ac151e0cbd057c8179c03c606dd083e817a2129b06a7035281a6c0ba20487041c831dc0c3e05db02f480e44065304ab01944249e013a05f302a381adc1c3a07af0482813840bd605d10243813f40a02000500f18117c0996076900ec8032c036a0ee902f340c060bbe05f301b981a6410ae05fd03ec802740f220547035b81ad40d76069b035e81754178a0e1d035f817dc01be06f301c280bcc076603990180823c4124e09390048813b409fa0501020d81304090e0a35007c811d4164a0a9e849cc1ac40d6a094d000781742124f009d02f98151c1c3a05d5008180264164a0487054f8106c08ea08bb845d828d211e305df02f68005c023208ab80e181f3e04f607ce8379c17dc0bbe05f3070e81a6c0d3205d502ec81e5c14ea06f30378828020fb305f302a381adc0d6a0e1d034d81a640baa087d0461817640f2e0a75037981bc409f6050106538102409e60c4302f641dc60d6e06b50848817d40d360699016a80b2410fa08c302fb81e5c0de20ca68208c42440bea05e5004f81e44068605f302a381adc0d6a06bb034d81a640d7a05d505e2819dc1c3a0f1b05c38104405aa02c90509817dc0bba0a1502ef81dc41c1e09cd02f6817a40f5e0d8502f541dc60be606bb034d81a640d7a05d505e283874025e048701bb8249c13c205ed02ed8005c0232061d047841cee0d3605d5035d81a640d7a0f1b05c381794178a0dcb06a5804bc090f101102e841046212205f502f28027c0f220343035b81ad40be6067702088121c0bce0dcb0377836a40e76025b03b8817620f2305f302a383874033601a502f5817440e03037704374121e0d3605d5035d81a640d7a0f1b05c380d0c212205f5004f817cc0a8e06b7035a81794178a0677070e81aa4082205e706d481cec0bb20eb7054f82f9408ea048703b88098404b601db00ec8383c0252012704e68361419b20cc503bd817b4023a0c6902078131c0f920df303808140a0ee3109102fa8090c0fb2065f046180dcc0bad073b834d817540d760699035e83c6c170e05e505e2819740c3606e90371817a40c3e0805068141ba60cba0b2905778096c14ed0411834d817540d760699035e83c6c170e06b70848817d41dd206e9036e819740bd20d03012d83bca0687109102fa8027c0be60547035b81ac40d6a06bb034d81a640d7a05d502f282f141c3a06a9032a8194c142605d102ee80ddc0ee2086f046180eb40bd6080902ec8066c151e0f3d01748256c10aa107f02f68109417c605f701a180b24038605010262814540a260a75052481e440bae021104bd8095e0fba05e6804fc1aec0d360699035e817540bca0bc5033b842440bea0e1d02e783eec05a20de9010682e1c214a05df0853842a412720e0f0093827340c1a06110309804740bda05e90455834740d6a06b106c281b8c0dba05eb02f382bac1b82073b0318819540ca6024302e88095c049e0411060081774013e0b9701b8821f4173200910138809cc0bee0ab1029f82726098e0504839dc2bac0bd2069b02ea81aec0d3206bd07dd82e1c1bd202d1033b842440bea06a7035181aa4150e0a89032e819640cbe106102ec825bc0bb605d702ee80e14013e09c902fb809c41f4e0dd907bb8378c0f92030706628230c0e750fa7812680a74215a028f01b88230a1513067705448090c03b20e8180a082122150f0de90168819dc0cc2109f054482a1a15d70de90168819dc0bc20661032a82a2403b20aeb00a08212421550d1d82ef822ac0d3605d5035d81a640d7a0fbb05c380474041a02d105e283bc41ca60de107bb817dc04e20d1d02f0819840caa00a505ba434760bbe05f701388394c1eee05e906f480b440cee109102fa82f0c03b60b3301308039c1f4e0dd885e1c17dc0bbe069b02ea81aec0d3206bd07dd82e1c0b9e06a5035181afc0c6e0655032981ae40ba20a1b034e82f0c0a960d1c8455c1a6c0baa06bb034c81af41f760b87008e808341bd202d1033b81adc0c7210a1077883784057e026100ed817dc0caa08ab0740817822153109102fa819dc0bca020d08528177c214e069b02ea81aec0d3206bd07dd82e1c1bd202d100f7804c404b610a900ec81dec215e06b7031c8426c2161) (ReplayFast.packedGroup 2 0xa49055a811d4116e05e7028681f721227025702ef842440bea0677004f817cc0a8e034302f281e440822021102eb80dcc0d620e1d0476839fc0d6e0319034c8215c0ee20341034d81c24194e05f7013e82e640bba0f91035d81af40baa0bc502e78117c081205ed04978278c03c601eb083c80244002a091281a0c17741d7605f3035d81a6c0d32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f5033b8151c068607910476839fc0d32085703b880d040e1205dd012b81aec0d3606bd02ea82f140d4e06a9049b8329c0de602f30489813ec0e2204c70265828d40bd6) (ReplayFast.packedGroup 0 0xe23))))
def a0 : List (Nat × Nat) := [(79,0xc804581e40e2061), (299,0x6883201820b704581c40c2005), (384,0xfe07e83441820b605a02a414e0a504582000f006102480d4040007), (404,0x7f833c17c0b005782a811c02e), (416,0x10007e83d81a20c805c02d014a08b04001e00c20580280090040005), (417,0x3441900c104581c40c2021), (520,0x3441900c104581c40d0061), (579,0x11804c022c0b003701a8080010007), (884,0xf006402000e206802c014009a0490168080010007), (889,0x2000fe05c02d81680ac052822c0f0035), (896,0x8003f41f20e806a8304132078), (904,0x3e41d00d1064030417e0b805a02a414e08b04401f00f00710308124050005), (925,0x1fa0e1064022c0d005802800dc06a020), (952,0x7c83441820b805a029c14a08b04081c40c2026), (968,0x3f418208b03c01840b2049), (999,0x6b02d80fe05e02c015c08c03e01c00dc04c016), (1004,0xa403441900c104581c40c2007), (1109,0x6b02d80fe06102c015c08c03e01c00dc04c016), (1117,0x4001fa0f907503a01cc0e406c035c144078), (1144,0x70035810007f03b01840b00570280118040016), (1180,0x7c835c1a20b804580dc02e007), (1190,0x1fe0c1058026011605802300dc06a0260100058010007), (1252,0x8003f41f20f607403601aa0b8), (1505,0x7f03f41de0d7068033c1820b6058022c1000790340184042008), (1856,0x17102e814009a045018008001c008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6dd02768179c012a01b7074d808640cc609770428424e6021205e103308195405aa00f100f68040c0bca009f02f9824a40162109102fa813241c3a094702fb8118c19e204ff04f1838340bda05df0276824e40121094782f9813241c3a0539078e813ec081204e30272817b4128e05de8541c17cc1c3a069b02ea830641b3a05f7078e828fc0e1204e302ef82fa401b604a50726429de0be605f50264817840caa06b7070e8175401f601e50078803bc1b3a038902fb814e41e3a0a3f027d8141c08be0a01857181462124f05e5004f817cc00f609290084817840caa02d5033081aec0d360699035e81754178a06770848817d41e360b87067a825ec214600fb007780e24124d097b834d817540d760699035e83c6c170e05e5004f817cc1252010902f0802c4212205f502648195405aa0661035b82f140cee0e1d04bd817dc1b3a00f10081804dc03da0e0f00948118c0bda0611027f813b409d6009102ef425ee0d3605d5035d81a640d7a0f1b05c381794013e05f30494804240bc200b10848817d40992065505e2819dc1c3a0539078e813ec0812095b02f6831c40ba1095b834c83c6c1a96069b02ea81aec0d7a0b870084817840caa02d5004f817cc0bca0677020d810840bda05eb07078057c03de091300ec806d40bcd0941835881ad4125f042105bb4249e0bc20655007d803c419c609268494c1ac40d6a019b00d28069c0bd60b7702e84249e026201e5034d817540d760699035e83c6c170e065502f282f140bea05cd03558372c025209cd00ed807640c1a05e9033c8193c0ed606dd056582dac0bcd00b1832a81984013e05f3035d81a6c0d3206bd02ea81794178a035701b680dbc1cb605df02eb81744042201a5078d8408200f7010902f08195405aa0661035b8027c0be606770848817d40d4e06a3034d81a640bba007b005881e9c0fce00ef03f88033412de0307074741f9e0d76069b034c81af40baa05e505e2803e401f6013703eb8174420f2107705c38121c0c2205df009480d84202d07d782f0802c4212205f5035381a8c0d36069906b280dec12de0a8302eb41e9e021205e102ee802c40caa02d5033081adc013e05f302f2842440bea0e1d035381a8c0d36069900c98066c034a05ed02f5817440f5e0d6501bd817dc12de05d703ec800bc05c700fb03f3401ee0bba010902f08195405aa0661035b81ac40d6a009f02f981794212205f507f283874143a0699003d8064c033601a500d3817b40bd605d1049a81e9c098e07af0171813fc0bee05df0276823b411ee009d00bec037c0fad007b82ee804240bc20655016a81984013e05f3035d81a6c0d3206bd02ea81794178a06770848817d400f606f700f1805f4081e042102f68174420f2071186ff841da02fb009f02f9842440bea06b70084817840cc202d5032a819dc0d76069b034c81af40baa05e505e281bdc03da08ed02fb814e403de01f100f98078c08be05dd0358838740bd608090388817b4085a091306bd8179c042201b50082832f40bae031704948046417f2017d05c383aec1efd0913835b819dc0d7a069b034c81aec0baa06dd02f483db41a9a0ae705c341bde08be05dd02f081954143a0699035d8076c03b20679037b803e4122605eb0404832a4036a082102f381b740bd209250843817b419c600ad079e4244e0bc20655034d81a640baa040f0210817b40ba201c5005682e2a0def05dd032a81af40d360699035d817541226040f0210817b420f206f705c34244e08be05dd032a81a640d7605eb0404806d40bce06dd02f4824940bda0711820d8219c1e790463833b8117c03b20dad04c9817ac0bd201b506c1401ee0bba05e1032a81adc0be606bb034d81a640d7a05d505e2838740e2204fb027f8118c0a7205f70476807b400f60e0d07e4423b60bba05e103ec802b41e6107d982ee8178401e200ef03f8836740ecb00cd074741c460bba05e1035b817cc1c3a06a7035181a6c0d3206bb02ea81354098e04c10262813f40bd6080901a181c24060200f9051a802b40fe200ef02ec811d412c9007b82f0819540be60e1d050e8178c0ba606bd036081aec0d7e05d5027d813fc08c6053900ed807641c1a05f7033c8177c01be027d04c98073c1036009d02f48205c01e206dd04098040c0bce0a39004a806dc00f609408208c1774021205e1032a80b540cc2009f02f981aec0d360699035e817540bca0bc50848817d41c3a0137009780d0c098e04fb027f8118c0a720e0d02fb8177c013a092081a1c17740d6206b5034c81aec0bd6080901808001410ce00ad00128215405dd0301835881ad420050109835b81ac40d6a009f02f981aec0d360699035e817540bca0bc5033b842440bea0e1d02a380d0c0f22041101088175c06e6031904768215c02120b8703ec804bc03de025702ee81dc417f20711027e813ec0e1204c505f780e140766033f065380c020e2305dd02f98151c0d6a0e1d034c8117c03b206f702f681024081e041b0280817ac0ba204c504338230c17dd06f7822f824940bd206dd02f3806d40bd6042102e880d0600221076812bc1a6410ae05f301b9842440bea0547035b81ad40cee0e1d034d8284c1236038303d680b5408be040901d981c2403b605ed06538070c0bed0109834c817940822021102eb8027c0be603730358838740d6e0319042b823b4212205f503c880d0c0a8e06b5033b81a6c04ae05df00848284c19a204c9048d80e0c0ea207ad017b80b5408be040901d981c240bda0ca7013f817dc09e601c3037b81c541666023b03b24042604ae05df004f817cc0bca041101088175c06e606b1070e823b41cfe0f91034c81adc063208570848817d40f22034302a381ad40d76069b035e81754178a067702ee81dc41d7603410388821f4076600d501c2817640de60615053a8138409f605ed022f804240bd6042102e883d3c11ba010706c1817a2021306bb034d81a640d7a05d505e2804241eda0f5902f341c46013e05f302f281044042205d701b981ac41c3a06b7018c842440e21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa3f027d81c2408120f4702718117c0bda0be900ed82494094a01c703e4817a2012b06770084817840caa0661016a803c40d76069b034c81af40baa05e505e281764170e061504018096403da0103007e8027c0be609290058842440bea04c9070e817340d5606a50231833c409f604ff04c98076c03b209e3025c838340bd2067900e7817b40bbe) (ReplayFast.packedGroup 1 0x958058842440bea04c9032a80b540cc206b70358819dc1c3a069b034c81aa40baa092701088175c10b2031703a680be405ee0a830078807b41272009502fb814e41e3a))))
def a1 : List (Nat × Nat) := [(61,0x3441900b4053822c0e2061), (74,0x1f20d1064030016a0a704581e00e206102c0124082038), (88,0x3201720b504581c40c2041), (132,0x1a20c8060822c0e2061), (190,0x14105b01fc0ec04101c00dc04c016), (299,0xb003441820b5054829c11607803881840b0020), (369,0x50415007102480e0052024), (384,0x1b00d105c0250116018), (416,0x11804c01600ae0350100064010007), (417,0x4601b00d406882e016808b02c0104040008), (520,0x5802920d806883201700b404581c40c2058), (561,0x5801f20d9068822c10007f03881840b0020), (891,0x2c00f906c83441800b805a022c10006102c0140060008), (904,0x2300a204f027013008604201600ae0350100064010004), (946,0x5a02c015008b02080f406a02c), (979,0x6883201720b404581c40c2059), (1003,0x9403e41800b90580264116080038812406a020), (1004,0x2800c005a02c011608003f80e0060020), (1011,0x14107c83201800b9058022c10007102c014006a020), (1142,0x2800c005c02d016008b04001fc060020), (1161,0x29c0e0068833413208b04001c40c205802b8154092020), (1172,0x3e41a20b504581840b2049), (1175,0x3e41aa0b50500264110018), (1184,0x1f20d506882d4132018), (1187,0x9b03fc1fa0b805a82a411607801f00e004c007), (1197,0xd9068832013208b03881a00c2058), (1213,0x1a20c805a82a41160710340184070026), (1280,0x16008003f41f40f407002f010007c03081600a0020), (1339,0x9483901a20c005c02d415208b04001f00f006102c0140070030), (1345,0x3f41c80b505802a414e08b03c010407e026)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x699035e8179404220f1b05c3817840caa02d5033082f140cee00b70078804dc03da00950094402160bc20655016a81984013e05f3035d81a6c0d3206bd02ea81794178a06770848817d40e4a008503e0806940f4e05f706ce803c401f2013703e480db40fce05dc83e4c1794013e05f303e0806940e4a0655035d81a6c0d3206bd02ea82f14212205f5070e80c641436001f03e4817740f26107902f582e1c098e0dad00078004409fe085182ef8200609d605ec83e4c1794034a060302ef81b7402110603835d81a6c0d3206bd02ea81794178a01a5032a80074003e02d5003d8027c0be606770848817d41c3a10070007817ac170e0dad0301833c4025601db04c983bc20f830e1d02e88239419e507a7804f817cc212205f5029c8178400f606bb034d81a640d7a05d502f282f141c3a07a702ee802c41e3a091b018c8138c09ca04e107a38286c0bbe05ed06f080704136107a782f081c940caa02d50330801ec013e05f3033b842440bea07a701b081f9c0bbe0411007841e9e0be6053902f0819540d76069b034c81af40baa05e505e28387406320a1b03c48138c09c205df02f6810440f82085e83c4c19540be606bb034d81a640d7a05d502f282f141c3a04fd028080fc4099604c502f58292410ce0005078080d3e02ea02e580da8261a010b05e102f9838740d7e01ed00f1803c401de0c1906ce810440bee05df029c8138c06c2034f046f81eb4100204fd018c8309c0bba0e11017282394010a001c8392c195405aa007b004f817cc0bca0e1d035e81a6c0d3206bb02ea83e441cb60b87018c80c7411ca01a500568028c0bba05df017b80bc40bb206dd0084807bc04c2040f0271813ac0bee05ed06ce83da2081f009f02f9842440bea04c9003d81aec0d360699035e817540bca0bc5033b838740f5a0f1d027f8150c0bee072502f383c04149203c10207804ac023205ec8392c0b540cc20677010c83e3412ee0f7706f140426013e05f30848817d409920655016a801ec0bca0677070e807641c1a077b078e813fc0bee0dad008441b7605aa007b004f817cc212205f5070e8151419e207ad07308116c200a010982f5806d41e91009582f28069400f606a5034d81a640d520d43008e83d0200f7009f02f9838740d6206b700848178400f6009502ef81b741cb600a1018c8175a0dbb06b70084801ec012a046302f08177c08220655016a819840d6206bb034d81a640d7a05d502f282f141c3a00f1007d8198c0dba0319018f808440def00370371c00e400a106dd82f2804240bc2009502ef81adc00f60463007d8198c0caa02d5004f817cc0cee036d02ee81e9c0fcd0663835d81a6c0d3206bd02ea82f140bae021107354118e0bc205df020881af40d7e0df501cd8362208230c19006d83622012b010902f08195405aa0661035b81aec0d360699035e817540bca0bc5033b842440bea009502088175c04220f1b05c38118c09720dcb00948049c139a06130306817a4009606dd00f281dac0f1205e6825cc1a6c0baa06bb034c81af41e360b8702eb804dc02620a2906ca4118e0d6206b5004f817cc0bca019300cd80694125205ed02f5817440f4e10948208c1ad40bca041100c980694034e05ed0392817420823046302ee81a6c0baa06bb034c81af40bca06b1070e81adc00f6009f02f980d8406320211078d82e1c063e0037004a804240bc20655016a81984178a06770355810440252012704e68184c0c22060d02f4801440dc606dd06c28424c01f60053012781dac18d2002503f88090c0c820a8c8208c04240bc202d503308027c0be606bb034d81a640d7a05d502f282f140cee01ef037b8104208c7069b02ea81aec0d3206bd02f281ac41c3a06b7003d8027c0be60361018c808441e360b87018f80254021205e1032a80b540cc20bc5033b84244125202f704bd829dc0076061306ca8117e026e0128804ac01ec021205e1032a80b540d6e06b1035a8027c0be605e5033b842440bea0e1d035e81a6c0d3206bb02ea83e441cb60b87004a80c6411b200b70055817440bba0d4b0264824a409720d9704ad817dc0bda04ff059d8070c02320c43042a81f52012b069b02ea81aec0d3206bd07c882e1c021205e1004f817cc1cb60655016a81ac40d6a05e5033b842440bea0e1d02eb83144016e021102ee817441b2e04c904948117c12b605ed027f8383c03de0e0c803dc04240bc206b1035a8027c0be605e50848817d41c3a007b0264802c41252009502318175c016e02110050817440bbe095b027f80d1c16750463834c81a6c0baa06bb035e802541f220b87067a81794013e05f3003d824a4021205e10058842440bea04c9032a80b540cc206b7033b83874097205f706ce81f2409fe046300f48198c0bbe02ff05848176a0cc70e1d00848178400f600b1004f817cc212205f5026481f2409fe0677016a80254097205f703588028c0142066303a6817620f9306b7008481784212205f5033b8027c05aa007b005880254097205f706ce838740be6045f03ee8177c014207c883eec17dc0caa02d5004f817cc0bca02ff0275813bc1c1a05db07b5817b208bf045f067841f2600f6010902f0802c40d620e1d03a6817640d6e0317017b81c24212205f5033b8027c05aa0095025c817dc1b3a069b02ea81aec0d3206bd07c882e1c0bca05f30494819540cc206b505e28177c0146027d02e8825041a9605eb05248198c16760c9b05f181364146a07c900da832d403b107c982fb842440bea06a902f381b7408e605e903ee808ac0392072183bd81c820cc7009f02f9801ec0ba2094102f581a64012a0f9106a581a6c0baa06bb035e82e1c0bca09290084817840caa02d5033082f140cee041b0231817b403e20cb504898179a0973069b02ea81aec0d3206bd07c882e1c0bca05f30494813240caa06b70358838740d520539078e813ec08120f4702718135c09ca045f02f68177c02320017005081f54062e01c100e380bdc0bd201cf858781f22012b05e5004f817cc00f609290084802540bc1) (ReplayFast.packedGroup 2 0x5d1026380dec09fe04fb02758150c0bbe046300508325a012b05e106ce81a6c0baa06bb034c81af40bca0085010883c6c170e0655016a8198400f6009f02f982f140cee0e1d004a8174411ca100d01bd80c7c006e07250050802ac0bbe05dd017b80bc4021205d900f780984081e0e0f040041c9601e200fb009b82a1400a10095834d817540d76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x31503f8825ba063f037b03b740bc60be60e1d00c98066c203a05ec804ac1794010a021102f081954013e05f3033b842440bea0e1d004a8064c033601a500d3817b40bd6) (ReplayFast.packedGroup 0 0x315827081ebc0f5a05eb02ee802ac063e05d1043381e2401f2))))
def a2 : List (Nat × Nat) := [(61,0xd1064022c0e2061), (66,0xc806002c01520a604581c40c2028), (74,0xc806002c01520a604581fc0e2061), (132,0xb003801900b805b82d415208b03881840b0041), (231,0xff07903901bc0cf065031814404e), (370,0x15406a01d00c205802a8134092014), (376,0x3fc1fa08b03c01840b2049), (394,0x8003fc1fa0f9074035c1a00c806002c01540a9046022c10c08404001e00c205802080a4040008), (399,0x8003fc1f20e806b82a4132078), (423,0x11906a01d00c205802a8134092014), (520,0x1600a6045810407e037), (559,0xa083200d0058028012408c008), (561,0x1800b6058029811602e), (604,0x5241800b705802a011608003400e0060020), (769,0x58029011806402e016a09804581fc0e206102080e006e019), (817,0x9402a0116071024810406e02f), (878,0x7083201700b705a82c015208b03881840b0041), (881,0x12803400e006e03001780a4048008), (891,0x2500a905281a007003701800bc052008), (912,0xfe07e83801ba08003f81d80dc06102f016007c020), (964,0x2000fd07b03401900b804c022c0f006102c010406a019), (992,0x3e41600a9053022c050018), (1006,0x7f03dc1c00c805b82a414e08b038818408203e), (1064,0xf907b822c0ac036)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b034c817ac1492019b057a83c0205cf05f302f2838740d3605d500d280b9c135a04ff027d81c240a720be902fb82e741326105102f48375409b204a7051a40c26013e05f3003d80064062a0177036e804240bbe05e1032a81aec0d360699035e817540bca0bc50848817d41c3a05d100d28028c061200f9009b807b410be001f0803817b4001e05eb05c381ebc20f205f7030181772061306a3034c81a9c0d36109102fa80064062a06a5003d805dc0d7606bd05f081ae40612096f00848177c0bc205d100518195405aa0661004f817cc0baa05e505e283874124200f103f8817dc183200db02ee8176c1c9a0f1d0255813840bd208dd02f641b760d7a06bb018680dec2105017780848177c062a001902f08195405aa007b004f817cc0bca06770848817d40d4e06a3034d81a64201a05d100d28028c02ee036d01838177412de07e703f8405de021205df02f0801ec0bca100d02e88028c034a109102fa8027c0be60545034c80064062a0857032a80b540cc206bb034d81af40baa0bc5033b838741cc205eb0803803e402b2024d04368248401e205f7060c8036c1fa205db072683514155a04a502558091c1e660fd3020a82b9c0bd90109818a817840caa02d5003d8027c0be605e5033b842440bea0e1d034d81a6406c20109029c80bc409c60501027e81eb407e204cb02628177414920f0100bb810940f120e5c80bbc17940bd6010500da80bc40be60539035d81a6c0d3206bd02ea82f1403b2075500f783aec197a0b87008b8025202130315000c80bfc0bb6009f02f980d840d32085702f08195405aa0661003d81aec0d3606bd02ea81794178a06770848817d41c3a05f706ce808b4034e010902ee823b401f200ff00bb81f2c00da05e9030e82e1c09660e0d084581b7409aa04ff07088106c20f106dd82f9838740a020ebb027e80fc409960f61070882b040bd504b387c8801ec013e05f3035d81a6c0d3206bd02ea81794178a109102fa815141cba100d07ad81fa20213009f02f9842440bea04b302a280422034f05db02f081af40d360699035d8175403da01e903fd801b41f220db08084c027c0be6109102fa8132406c20655016a817941c3a0e0d00848069c09fd04b382fb83674013e05f301b0842440bea0e1d03d68246c0fba0e11036e4103e0d320019018a8215c0bc20655016a8198400f6009f02f981aec0d3606bd02ea81794178a06770848817d41e360b87020780d8405fe05db030e812cc0bee0d9d0116801b401fe02530422823b40fe6088104bc8017c1f1104b382f980d840caa06bb034d81a640d7a05d502f282f141c3a053901788138c0f5a0501027e8177407e204c502f5829241e020c0b0082804bc1ce2086702e84103e062a05e1032a80b5400f6009f02f981aec0d360699035e817540bca0bc5033b842440bea0e1d02ef8103c1cb6009d0051817740ba20e5d0259814e41e3a031f048d817b41e8e0e4f06f0412ce00f6031502f08027c0be6040f072d8177c01460e5d034d817540d760699035e83c6c170e065502f2819dc0bee04b302f68064c1c1e072580f78278a096705f7004f817cc212205f502f08177c081e009d02ee8132400f60315072d8028c1cba05d1016a819841c3a041b048d813fc0a8604ed078583c7c03920bc68207c177c0d3605d5035d81a640d7a0f1b05c380c54003205e1032a80b540cc2007b02f2819dc0d4a06a90207817dc1242013700ae809641c1e05ed05e0812cc1e1a0ec28259c027c0be6109102fa8150c0d3605d5035d81a640d7a0f1b05c380b540cc2007b02f2819dc1c3a024b023e812fc1cda05db024e833340bd1040f818a817840caa02d5003d8027c0be606bb034d81a640d7a05d502f282f140cee109102fa838740a7202f10207813840f5e031f03d6817ac0bba1007039d804bc03c601db06f783bc40251040f834d817540d760699035e83c6c170e0019018a8215c0bc20655016a801ec0bca0bc5033b817b41c1e0119000b804dc1772083b05798176c0c4a061f0726839dc1a8a0f4c818ac00640bc20655016a819840bca06bd035381a940d360699035d817540bae0211078d82e1c19ea031502ef82fb4014209f1007d803c412420c19006d8406a062b05e502eb808440bc20655016a8198400f6009f02f9842440bea0e1d034d81a64062a0e5b0628802dc0bba05d10264840340cc601ef012d838340a020543029c83c2a062b069b02ea81aec0d3206bd02f28175c04220f1b05c3817840caa02d50330801ec013e05f305e2819dc212205f5025c8383c0bda04eb0207817dc05e203148207c17840cc20655016a81a640032069b02ea81aec0d7a05e502eb808441e360b87067a82f14009600fb0078830640cee109102fa836f400f6009f02f9838740d4a06a905db81f6417820e4d0264802c409660500800cc17840caa02d5033081aec0d360699035e817540bca0bc5033b842440bea001902eb808441e360b870207817dc0e4a0dbd05db8378c1b12046307bb8306418f200f1084b803ec02ba05e905d48428a0e4b05e1000c8103c0bca05d701088195405aa0661003d8027c0be6109102fa838740d360699072d8028418a200b702ef817740ba204c908068198c03de025b070683c2c0a8605008331c1a6c0baa06bb034c81af40bca0211078d82e1c00f6009f02f9819dc1c3a0e0f0800830dc0bd9040f834d817540d760699035e817940bae0211078d82e1c00f6009f05e2819dc212205f506fa80bc4010a0131018ac37bc02520095808e83782010b069b02ea81aec0d3206bd02eb808441e360b87001d817cc212205f5029c81984178a0e1d03318428c11ce05df072d8177409c607aa800cc17840caa02d5003d8027c0be606bb034d81a640d7a05d502f282f140cee109102fa8021404220f1b05c3802540bee0df5030e800ec05e2031502f68383c023201ef041d80044002e001902e88177c0e62108b0492817a2062b05e50178817cc0a7205e1032a81aec0d360699035e81754178a0e1d035381a8c0629) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91042d80bac05be073b00c98066c0bda0f63051a81a0c08ea074901368022401960964839dc17dc212205f5033b801ec05aa0655026c8027c0be60e1d02ea8264c13c605e906ea817b4094e10808398c07b40206069d02ef81a6410ae065502f983874099202f7054180b9c09b2042104378300c09fe0539042d817dc0c07027d0048413660bca) (ReplayFast.packedGroup 1 0x2260ba606a70351817540f2e04d902108131c10de04ff029c81c240bee0be906ce8327c04fa))))
def a3 : List (Nat × Nat) := [(12,0x3201800b0053022c0e2061), (66,0x12807f82a0116078038812408202f), (68,0xb004d82680fd07c83a01c80e006803201700b605a02c01520a70528264116088043021010007c03c01c40cc064030814009204202080e006e0350130090040018), (74,0x3fc1a008b027012408e007), (132,0x3201800b7058022c0e2061), (187,0x3841900c0058022c0e2061), (211,0x5841800ae04582000fe06e01f00c004c020), (371,0x5801fa0f407203801a00c805c02d814e0a104c822c1000780308098040019), (388,0x3201800b004c022c0e2061), (394,0x3201800b0054022c0e2061), (519,0x3201800b004581c40d0061), (601,0x4601c20c805c02c015208b0388184040005), (620,0xb003f41c80e006a034019008b04001840a0020), (769,0x13607b82d80fe03e01c00dc04c016), (817,0x5201e80e006402e016e09904581c40c2029), (878,0xf907003401800b905802a414e08b), (914,0xa483800fe07103081600ae020), (920,0x14107e83801a00c805c02d816a0b0054829c14a0a104c822c1000780308140082038), (925,0x2c00fe07303901c00d806402e015e08b03881840b0041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d9017380874043206f102f383c041ace09b501e1817ac0ef601d900f1807bc1fd20127009582e1c046a0117008e842241bc20f7c8136c1794006a05d100d2800640bc20655003d819dc0d3203150368836d404d9031582e8819840d76069b034c81af40baa05e505e2842440bea05d70108802dc1e360dcb05c380c26026202eb86378012a04db109102fa8027c0be6054502f2800d40ba201a5000c817840caa02d50330801ec0d76069b034c81af40baa0bc5033b838740d4a06a9036c81b2c0da20fd502ed8176404b2025b004083e441cb60f2505c38398408b60d430044c17ac197a0f488040c17840cc205f30848817d41c3a0c0f007881fc40bee00db02ee805dc0bbd0035800c817840caa02d5003d8027c0be605e50848817d41c3a0699001a834f40a8a042507c883c6c042205d703688246c0bb205dd067782962006b001902f08195405aa007b004f817cc0d76069b034c81af40baa05e505e2819dc212205f5070e800d401020089036c81b2c0da205db02ec80b9c04da05f7029c80bc4063e086f02f6817ac149204d9060983c0403de05e906f0832fc1979026d803d800d40032008903688176405ce06cb02ed81b64010205e1032a80b540cc2009f02f9819dc212205f504bb8303c04c20f91026c809b4098e012302ef40b9e043a0f7a8136c00640da205d903658176c0db206b302f08195405aa0661003d81aec0d360699035e817540bca0bc5033b82e1c19fa061d03e6803fc04a608450583821b203d705f702ed81af40d360699035d817541e360f0b05c3833f4033702530084c18740f990089801a817840caa02d5003d8027c0be606bb034d81a640d7a05d502f282f140cee109102fa8175c04220089026383d840bd604d900f78302a011305d70040817840caa007b004f817940cee02e702ef8048c03de06628040c00640bc20655016a8198400f6009f02f981aec0d360699035e817540bca0bc5033b842440bea06a501b78396c06c6037b02ee8175c0102021102ec83c6c1b7a06d5036482e1c18f20f0b02ed830fc171e0f770178804c40bd20cc10094400d6003205e1032a80b540cc2007b004f817cc0bca06770848817d40d7a06a5034d81a640d7606a902ea81bc4006a036f072d80dec0bba05d70040808440bb20f1b06de81b540d920b87063c8176c171e0f770661817a2006b109102fa8027c0be604c5000c81abc0bc20655016a8198400f605e5033b838740d7a069b034c81aec0baa003500848066c04da02e7036c81b2c05ee01eb02ed803fc02060259006d80224063602110050800e41e360f0b04a382e1a05cf05e10330817cc212205f5070e81af40d360699035d817540bae0211005083c6c170e09f1007d804c41242100103ad817da04db05e1033081af40d360699035d8175403da01e500f58175c04220f1b04f882e1a03d706f1035781acc0bc20e1d034d81a640d9602f702ed8036c01e20f910050833f417d2031a80cdc0424006a109102fa8027c0be604c5000c81abc0bc20655016a819841c3a012300f6807bc10da066301c48175c1e2202f702ec80c6c0196033d019a40426006a109102fa8027c0be604c5000c81abc0bc20655016a838740d36069902ef8048c03de066302eb82c4c16ae02f7018d8215c021205f700bbc138c1e39010982f08198401c6022d00d3400d6212205f5004f817cc098a001902f08195405aa0661003d819dc1c3a05dd001a8177c021206d102ec8032c024601ed06d2817dc0a7207ec8091c195405aa009f02f981794212205f5070e838340a0204ff029c83844083605f704f1817b20213001902f08195405aa0661035d81a6c0d3206bd02ea81794178a05d70628808440cc60f1b009b804c4170e0d0f0025400d60bba05e1033081aec0d360699035e817540bca0bc5004e800d40bb206d103648175c0bb60211004bc217401b60a5a801ac17840bba009d0357819840d76069b034c81af40baa05e505e2838740fe200fb007e803fc03da0035004081b2c0bb600db004480c6c042209828044c176c212205f502f9813140de20e1d034d81a6411ee0be903e580d240bd204ff020d8422a010305e1035d81a6c0d3206bd02ea82f141ac5003582ee81a6406420193001a82fca003305e1032a80b540cc2007b004f817cc0bca0e1d035381a8c0d360699000c80c54081e021100848177c02ee06dd018481a74062e00890436802040df202f7073782592010305e100848177c0caa0661016a80064062a040f00bb8027c0be6007b036e80c240112086d070e817940422069d018b819dc212205f5035381a8c0d36069900408177411da0797004e81fc41c9605f70078825940a720af3006d8258c10de0e4d026c83ddc0f01008182f0804240bbe0655033080b54003203150207805dc013e05f3003d81b7406120089043681a740bca01f90101808440d320857035d81a6c0d7a05d505e2819dc212205f5070e83c4407120a8302ec803c401960f91005182e1c012e02bd00f5802040bd60a4900cd832d41e01008182f9842440bea04c902ef83f9c10220815070e81af40d360699036081afc084202db06a9813fc066605f701cd81c240e320c250040809f41056082702fd8207411f20f77011683932012f009f02f9842440bea04c9032a80b5400f605e5033b838740d7a069b034c813640842086f060180b6c09fe05390091402261c3a05e5010881a74062e007b050c8177c03f20203034c8215c0caa02d5004f817cc0cee109102fa81af40d3606bb02ea8040c03da008907c88025c013a00a305c381774099202f7026c81084180602db06a9813fc0247085b038482f8c17d203fd039d8066c024603ed04e5810e4145d008980f6803f40d320857032a80b5400f6009f02f9819dc212205f5039881774032604d900448131c05cd0193834c81a6c17f206610848817d405e606ff02ec83c0401960e9a8044c1a640d3605dd05fc807b402060101034e8177c10ae0655016a801ec013e05f302f2819dc212205f5070e8178c0111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef103bd8179c1e02012b01e083d22024f05e5001a81744034a001902f08195405aa0661035d81a6c0d3206bd02ea82f140cee109102fa8175c042200b7078d836f4170e0c710637817b400960ffb00988340a023b026d02f2800d40ba201a5000c817840caa02d5003d81aec0d360699035e81754178a06770848817d40d4606a9036c81b2c0da2) (ReplayFast.packedGroup 1 0x32184bb8091c0bee0f7706f08394c19860cc101f1817b40e0e0ff3078e839ba05cf06bb034d81a640d7a05d502f282f1404c2084900ed807640c36))))
def a4 : List (Nat × Nat) := [(12,0x1900c0058022c0e2061), (26,0x1900c004c822c0e2061), (64,0x2800f006002a411608003c01c40d805001c00bc05a020), (68,0x2900dc06a034019008b02c012408c008), (75,0x6002a010006802080e006e03001780a4040008), (132,0x9702b80fe07101b80bc04c007), (142,0x3201800a904581c40da061), (145,0x5801e80e006402e016e09904581c40c2041), (147,0x1900c0054022c0e2061), (187,0x7f83f41f20e805b82d4152078), (201,0x12c07283401520a504581c4082035), (205,0xb882b80fe07101b80bc04c007), (245,0xfe07803801a00ae050026411608003881a006e030), (310,0x1c20c8060022c0e2061), (371,0xb885201fa0e0068032011608003081600a004e01800b404000e), (373,0x4a01900a804c01a00b005002480e00600290100064010007), (388,0x5241900a804c01a00b005002480e00600290100064010007), (394,0x1c20c8054026011607102c0140082020), (400,0x2e00fd07c83c01d00d006783281900c0054823811608604202000f007103601840a004e024810406002f0168080032007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12302eb80dcc13f204c702648132c098a05eb02ee8339414920f0100da8041402d6017500bc841dc03df061100954048e023205d10329802240bda00350848817d40bca009f000c81e440be60547003d81aec0d360699035e81754178a0e1d032f80844024609f901ae8307406e609d502ef4048e0ba206bb034d81a640d7a05d502f282f14098e04c90262817ac0bba0a4904e38277c1e0101198044817b4006a05fd0848817d40bca009f000c81e440be60547003d81aec0d360699035e81754178a0e1d036180ddc1d4a0d4b06b08106c1b8a05eb02fb813ec0cbe0211016483d840f6e01ef012d83b141e150089801a817f4212205f502f28027c0032079102f98151c00f606bb034d81a640d7a05d505e2819dc0d4a06a3008c802240d86037706a5837140cbe021106c0804a403de0131017381ae40d3a08e702ee81324070609cf0091827c40bbd02e782f2819dc0d76069b034c81af40baa0bc5001a80464212205f5004f800640f22007b004481b0c1b8a021100948096c026a013102fe836040cbe05f301bb8151c1c3a06cd036b8426c0bb608e7016a80b240bba05f7026483e841b86076f0280814ac1ab210508044c00d40bca011902fe842440bea009f000c81e440d76069b034c81af40baa0bc5033b8174400220089036681b5c1a2205db02eb818741fd50089801a817440022065302f280464212205f5004f800640f2205f302a381aec0d360699035e81754178a06770044808441afe01290638820ec016e00b30053818740bba05df02ed8053e07160a0e8044c42440bea009f02f9801ec0bca001903c8800d4023205d103298004404da0547070e8175c06e60501027d81024006a05fd034c8027c0be60e1d0848817d40032054702eb80dcc00f605e503c8804640ba206530008809b40a020c43027d81aec0d3606bd02ea82f140cee014f02fb80b24038607d500bf8398408b6018d00444053e1c3a05f302a38175c06e605e503c8804640ba206530008809b40a0206bb034d81a640d7a05d505e28053c0c3e01c103f5813940bbe017f041f8216400820df48136c17440d76069b034c81af40baa05e505e28131c099204c502f5829240bba0f01083b808be025e0cbc80a7c17cc1c3a069b02f48378420a20a31022081bd40e0e0f330040c140407e2042c801ac42440bea05e5004f800640f2205f302a3801ec0d76069b034c81af40baa0bc5033b83874170e0f91078d808440bae06d701b983d0c0ba20653001a80b240bee010b0040817b4029e05e906f0832fc14620c63038383a340a01014f82e88194c1f2205f3035d81a6c0d3206bd02ea81794178a0e1d008a8049c18c605df074681faa010305d10329817cc0d76069b034c81af40baa05e505e2838740f5e008102f5805d41fd10127879680476025e07b08085c041c02160f008040c17cc1c3a07af0270817ac09fa050100018105409960ac107b0400d60bca00190848817d4013e0791034d817540d760699035e82e1c00f60f1b01088175c0dae0f4302e88194c024e011d05e2819dc006a106700a78179c1e020ee90085818540102007b000c817941e36021102eb81b5c1e8605d103298027c0be6037307c8842440bea079102a381aec0d360699035e81754178a0e1d01174053e0d3605d5035d81a640d7a0b87004f801ec0032109102fa817940f22011d078d808440bae06d707a1817440ca60127001a817cc06e60f9102a382f141c3a010700a7808be09660fe9000e83d940bd60e8d0481817b2029f069b02ea81aec0d3206bd05c38185c0bca0107000c83c6c042205d7036b8027c00f6109102fa81e44023a0f4302e88194c024e0035083382f140cee008180978078c049a084100958091c029e008100ed4049e0ba20f1b01088175c0dae06bb034d81a640d7a05d505e2842440bea06a70351818ac0cba106102ec825bc1dd205dd017a8179c20f2000104c7404760bca069b02ea81aec0d3206bd05c383c6c042205d7036b83d0c0be603730848817d40a8e0e1d06d48337c1ad20a9d06b38131401630501027d810240859003582f4801ec003205e5078d808440bae06d707a1817440ca6009f02f980dcc1f22109102fa81e440a8e06bb034d81a640d7a05d505e2838740d4a06a9001a802040162001d07468140409f6040907a383d3407c900b182f4801ec003205e5078d808440bae06d707a1817440ca6109102fa8027c0f2206bb034d81a640d7a05d505e2819dc0d4606a900978078c03b601d9084583bc40ef60e530095812c4020e09b48040c42440bea0019075b801ec0bca0f1b01088175c0dae0f4302e88194c013e05f301b98151c0cee0e1d082b8398409660ecb02e0817ac028e01b50430400d60bd20081000c817941e36021102eb81b5c00f60677001a840541dee02468040c01ec003205e5078d808440bae06d707a1817440ca6009f02f980dcc0d76069b034c81af40baa0bc5033b842440bea0e1d01268098409660fe9084583d140bd607af02fb400d60bd2007b000c817941e36021102eb81b5c1e8605d107c8842440bea009f03c881aec0d360699035e81754178a067702e781a940d5209770123817dc1eee0de107298330c07c605ed038e81c1c0e160eb1055d8177a0033007b004f817cc0d76069b034c81af40baa05e505e2819dc212205f5070e817840cc202d5032a80064024e06d9036581b44023a05db02ec800d4170e0f91052c81854181e008102ee817dc123204c90058814e41bc20f1d07a3813ea006b0019009381b440bb206cb02ed804740db2026d02f2800d40ba201a502f08195405aa0661003d81aec0d360699035e81754178a0677030e808bc0bd202e700f78096c2116024707bb8394a045f05e1032a80b540cc20677050e81aec045e0247012c8098410920cbb00ed80cf60c32032188438208205cf0019009381b2c0bb6061d036881764023a06d9013681794006a05d100d2817840caa02d50330801ec013e05f3033b842440bea0e1d035281a6c0d3206a902f480b9c0641) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe1d035381a6c0d5204fd079981c240a0e0475072382fa2006b109102fa813240bba04c702f58151c0ba2065302ea81a6c0d320c2b000c819dc1c3a06a503548105c0f06098d02fb8177c05920b5d03c28254a003306770848817d41c3a06bd034d81a640d7605d502f282f14013e05f3003d800640a8e0791001a817f4011205ed008c817440ca6) (ReplayFast.packedGroup 1 0x4fc17b413c605f70848817d40a8e0677035e81b040baa0955056280b54038e008983c78113a00f7))))
def a5 : List (Nat × Nat) := [(12,0x64022c0e2061), (26,0xf907a83801ae0d006082e013008b03c01c40c2058), (61,0x8003fc1fa0f906c02e016c0ad053822c0f0026), (64,0x8003e41ec0e807003641ac0c805c02600f0058), (68,0x16007f83801be0da06b027810006102f01600a0020), (79,0x16007c83d81c80e006b030417c0b805802b414e08b03881840b0020), (88,0x4001f20f407403801a80c805c02600f0058), (133,0x1fa0d0045812408a005), (142,0xa482600c205701c00dc032008), (147,0x6402600c205802b813c09204401c00dc032008), (167,0x8003f41820b705a82c015e040), (247,0x14806401600a0049022005c010007), (279,0x8c83200b0055026812408c008), (310,0x3f41f20f5068032013008b02c0118040016), (400,0x2be827011606102f813c07401c), (414,0x57d04e022c0c205f02780e805a00d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d7000c81a8406320857018b81a6c0baa06bb035e800d40be60fbb05c380b440ba206530615819dc212205f502ef82c4c213a07e1018181874075201e300f48098400f2025700c9802ec0bce05f7000f83a0c199e0ca70008817641d6e05ed01798091c147a0f77053440ea60d3605d5035d81a640d7a0fbb05c381874060606d7084e8215c05a200190173817440ca606770848817d41fce0811040a81a8c0d8206a900ec8076c0ef60679040e817ec05ee05e7037283ba404ae03dd012681214138a0473023d82b341906033f80fb820a205ef109102fa8006405ce05d1032980b440cee01d903bd80c0c0dae109d034c8215c0d42069b035d817541d060ea700da817dc0bd60ca7019f817b409e20a65056281bf40dfe02f704dd81774074b000705f340cfe0cee02d103298076c0d3605d5035d81a640d7a0fbb05c3830ac0032001104928071c0bd20e41075581b7c1eee0ff90197c20f4048d02e7835081bac1f010257834d817540d760699035e83eec170e05d106158194c0dae001908328027c00f200bb000f800440bda02d10350819dc212205f5070e81b941dd2074307c080ea4074a025702d48333c122201d900da824f204af0019037281a6c0baa06bb034c81af41f760b8702e8830ac0ca600bb000f800440bda001304848177c0cee109102fa81a8c0d520df10780817ac076e0959065b828d408e60cb904ed807a4032605f70278828f4069a032f028d4064e1b3a074e804fc0b440ca605d5034d81a6418560019033b842440bea054d02a5814fc0bee009f02f381b941dd20e2b038d8016e03d2026104218225c00b60976804fc42440bea053f02fb8152c0a9a0019033b83a0c161a0ea6803cc17440ca605d5034d81a64185606bb035e83eec170e090902ef81b5c003210650168842440bea009f02ee8256417f205eb003c8179c0dca0df0803cc1b5c0ca605d5034d81a6418560019033b842440bea007902fb82834070a0eb502ec803160c360846803cc42440bea022d003c801b41846087d07a881b1c1d6a01e70753401e6212205f500f4801e41d4e0eb503994027e05a20019033b842440bea0383039f82d34141e03ad02fb80e3c0d6a0e2b011681d140e350035800c8175c0d4206d702e8842440bea0e1d02e781a6c0d3206bb02a380dcc062e0319042b800d4013e0383017b803140326025707a880b9c1d5a050104fc817ac0e12033f02f681d9c194e05df013f80f0e066603c1838c813ca05cf109102fa8175c0dae0e1d000c81a8406e60317018c8027c07060547001a817440326025707a88243c20c20699042b8194c0baa069b061581af40d760fbb05c3824240bbe0b1305a681f84067e038f02fb81414045a0b35020b817b204af05d10329817540d3606990615800641c3a06bd035d8095c1f7600bb05c38007c12120011017340d26082e0504812bc00640bae06a102ea81a6c0d3205d10615838740a0204fb04fc8108c0bda080b07b74064e0bae06d7070e800640d420373018b80bdc1e220699018c8215c212205f502a38194c013201e301268064c05aa0349012b8140413f20a8307c0817b41ede027f07b48005413dd0349816a84184212205f502a3800640cee06a50354816cc0b5e01d900ed81dec0b5a0ca10463816c40e1e024703b083ddc20ce06e5081c4064e03c600750848817d4070605470329800640cee069b034c8241c121e0f5101e080b440e3601d9071581dec0bee0ca1029180e4c078500c58848817d407060699042b80dcc0a8e00190350817440ca60677034d80d2401f2007500f1803141f02019307a880f0405a205a5038d807641c56077b02fb832840a4603c381c8821d41bbd03c18848817d40a8e0e1d034d8140413f2070902f68329c1fed0193836b83e2c20c20699042b8194c212205f5016a802b4019605a70541803da018b109102fa8151c120e05a7012b4027e006a0699042b80dcc212205f502a381b5c0ba20653000c819dc0bba034900318078c049a009f017981764018a06df037281bb40ee205e902f38046620ce0f8c8062c0bcc0bb2065d037c81bfc0de20699034d82fe410ae00190350819dc212205f507c08064c1e020eb5028b83d440ef60ca7069d80762013f05dd001a81a6410ae03730848817d40a8e0019035081b5c0ba20e1d034d81e5c018a074307c08027c05aa02c90168825540bee050103848329a013f109102fa80e14003205d103298151c069201e3033b807640ef60517004f842440bea054701c2817440ca60677000c80d2403c601d903bd8146403b606a50354817541d06011902f483a9c198a05f701f180f9c07370703051e40d260baa069b034c8174418560e1d035e81aec20f2107705c380044090e02e782f68177c082e01238275814120233109102fa8151c0ba20653000c8387420ce011904aa8048c124a099302f6817dc082e0179827081412024705d5034d81a640ba20c2b035e81aec03c601e9083c841dc1a5a104105c340466212205f502a3819dc0cc203a5008c80984048e05a1075b404660baa01db04928264c039a05ed06d7817da018b109102fa80e140bba05470329800640cee0a1d035d81ad40dd606df037281bb40ee208c301d9817a40bce066100568306420ce0e8301238096404c200f704688076c018a0320801ac1a6410ae0373036b817440ca605d5034d830ac003206770848817d4098e04c90262817ac0bba0797001a81ad40dbe06e5037681dc4118605e902f38198410ce106707418201a006b109102fa8131c0bd604c9034c8215c06e60019035081b5c0ba2065302ea81a6c18560677035181aa41f02003501688256403c601d903bd806d4136a009f82448179a006b109102fa813240bba054702e88194c0baa069b034c830ac003206bd035d800d4013e1073083b841b4170d009f82f6842440bea04c500f18278c0bee011901c68138c013d011982f68078c13c605f7003a842440bea04c502a381a940d36069903548175400f604f5004f82e6407220ca7049b821d4204d) (ReplayFast.packedGroup 2 0x1930330819740cb205d902ed80e1404af039107a84064e0ba20653000c80b9c03c602d10753817dc1d06024d036b819dc032605db075c80e441f46024680c9c17440ca6001901738078c05a20ea702fb83a0c049a069b02ea81aec0d3206bd07dd82e1c0dae0c2b033b842440bea061d042080bdc0c360e6d075b841ec1c810079834c8175c1c3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7908568078c049a01d900ed81dec032605e7037283ba407ba0e2b032e8087408f605f7012383ddc20ce0e4080c9c078c05a200190173817440ca6109102fa83a9c0bee) (ReplayFast.packedGroup 0 0x3cc0b4405ce05d10329830ac0cee109102fa81a8c0d52))))
def a6 : List (Nat × Nat) := [(26,0x7c830413008b03881840b0028), (45,0x2c20f005701fc0e206102800c005e02d013008001c008), (60,0x4001920c105c02c01520a7052828813008b04302100f20710308160050007), (79,0x2020c105802b811607903881840b0030017809803200e), (98,0x96814009a030016808001c008), (140,0x5c01e00c1058022c100071028013c09a02d), (145,0x8003e41e80e806c035c1700b7), (188,0x8003fc1f20f407403601ae0b8), (299,0x4001fe0c105e02e015e040), (371,0xe1064830415208b), (407,0x1e008604001c40dc06c028011806002600b0038010007), (415,0x70307503981c807903881a80d2064), (420,0x8003e41ec0f4074035c1920b8), (461,0x3fc1fa0fb077839018e0a2), (466,0x2d013809804a821006a019), (480,0x3f81ee0e606b02d8166076), (481,0x7f03dc1e80e606b02f01700b605a82500ec034)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5df01c680e3c071605f702ed80b240326022d082a81bac084605ed071583f7405610091818c817441c3a109102fa80064006a065f001b8014c009a020f02f98151c131605eb00ce8078c0ca60677004880d14071a04fd02fb8108c05920192818cc17441c3a109102fa80064006a065f001b8014c009a020f02f98151c131605eb00ce801e403c6008d033b80c640ba205dd070e817cc0a8e098b02f5800140166065302ea81a6c0d320c2b004f8108c17fa04fb02ec8132c004e0ac303b48032c1ea10319801a8174400f205dd0059842440bea065f001b8014c009a020f02f98151c00c605d5034d81a64185602d5011e83d44070e038502ec826840e56061506c040246006a05d1003c817740166109102fa8197c006e005300268083c0be6054700f1801d40ca605d5034d81a6418560019033b838740d7a06bb05cc8024409fa0417020f8108c1c2205ed02f58027c13c6023902fb80e440bb600390181c23242056004e8048c2e64006a05d1003c817740166109102fa8197c006e005300268083c0be6054700f180264011a00f90329800640cee06bd035381a8c0d360699035f80244098e04cb0262817ac1aea019d000280c0c0bee0399016481b340326096f059282b940e65030385cc817cc1c3a0783027280e440bda05db0060c00540fa1009185cc800d40ba2007902ee802cc212205f5032f800dc00a6004d0107817cc0a8e01e3004c8194c00320e1d04fc813ec0bda042307088005404fe09e30048817dc0072039102ed401e6212205f5001a817440cbe0037002980134041e05f302a38078c00ea0653000c819dc1c3a06a5034d81a640d52036901c1813240ebe050104fc813ec0bd605ed021183844013e09e3016a808e40bee090707a881fac0a56052701c980e440bbe0969081c401360baa069b034c830ac1c3a0f1b06db836e41b0205df0060802cc017e00b70026817740be6088f01c18151c09920f5102808014606720334801bc00d40cbe05d10329817540d360699061580064212205f5035e81aec0dae0079018183eec041e00bf05c383604006e036501ac817740bbe00510029842b2006f0035018183eec1b02069b02ea81aec0d3206bd05c381744017e020f0168842440bea0019003c80b9c0dae065f0329830ac0cee003700288014c03ca024f04e38121c20ee019302f58177c0022001302f6817dc071a040d03508197c0cee053f0278829940696094f056282a8c07760afa8028c1a9c0d46069b034c80144134a0bf904b7400de006a030307dd836040d3605d5035d81a640d7a0b87010780b44212205f5000c8174400f206d7032f8194c0cee05dd01c183e2c006e053f018c83d440b3a037500f1809341de60aa3072040dd6212205f502ee80e0c006e053f036b819dc0ba20653001a8197c0032007901818083c0d3605d5035d81a640d7a0fbb05c3836041f16031901d981ad41ea2059f02ce802fc05a20c2b000f841941212001100098184415de05df02f68179c1e020a27027880edc06960ac502248111c167a05e8801bc42440bea05dd01c1800d406060fbb06c081a6c0baa06bb034c81af4170e05d1005f8083c05a20019003c80b9c0cbe06530615819dc0bee019300f180a6c03ca0261000e824240efa0051074f8177c006e0597045640c660ba200bf02ea81a6c0d320c2b01c680e4c072205df02ed842b40c3a07768185c015c00a103038848817d4003205d1003c80b9c0dae00350329819dc1c3a05cf034c81aec0be6054701b983ab40bd60767017b8018c013201e3004f80b54059205f703c1817b4060605df005380054063205dd026480e0c0f5a0fa10198813940a4e039301858024400720de2818cc42440bea0677000c817440ca602e7003c817cc0a8e03730756817ac006a02f700f18027c059205f7016a80dd41f42031881bac17440032109102fa817cc0a8e0ead02f58001406e60e1d033b8194c05ce0079001a80bdc03c6009f0164817dc0f0605ed003180b54060605df000a8029c025e0099003a81b5c0baa069b034c830ac0d7a06bb01c980e440bb6003903e5802440bd2027f036f813f41bc203c904a683fd419220b86818cc17440032109102fa817cc0a8e0ead02f580014006a02f70031819dc0ca602e7003c80dcc03c6009f016a80b240bee030302ef8029c1c3a078302f681b5c0baa069b034c830ac0d4606a904aa821f41ea205d9035a80e1c004e076905398132c0bce0f010280813ec076e03cf051f8378408e601c100efc32e403bd030382f980dcc212205f502a381b5c1dfa038d050682d3412aa038702ee829cc0bb102f7834c8173c0be605470756817440d7605eb03b380dcc00f206d70329817540d360c2b070e81af4138e107302ee82e1c0992038303d6841b40666001f0053802dc0bbe0273819c8283a013f05f3070e81a8c0d5201d900c981dec036a05f702f381e0c0dca03dd02f683c0408e60d55078183cca006b05d1000c842440bea05d7001a801e61bd2019d02f9817ac0a8e0eac801ac00640bae02e7036b817440ca605d5034d81a6418560677050e81af40d4a06bb0354800d40be60fbb016882e1c00f2036501ba80d640bba05df08568003c013201e300ec8076c032605f7004f837d40cb20041063b8187413020841032482084210e05e9036f83314079203e6804fc42440bea0677000c817440ca602e702f980b440baa069b034c830ac0d7606bd07dd82e1c06b205df08568078c032605f7029f807640ef60295000780d940bba0375035081b5c0d4e06a303548215c060e094d04b7818340cba0841030d8179c0dca03dd03a1837c41ff2048501d0817ac0bda0c7b0532809cc15890079834d817540d760699035e800d40be60fbb05c380b44003205d7017381a840dae05d10329830ac0cee109102fa8387406320857003c814fc0bee019300f1841a420ca090902ef82c4c0fc2009e80c9c076c132610630715401e60bae0e1d036b800640d420319018b81a6c0baa06bb034c81af4006a05f307dd801e4170d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19d02f6817ac098e03bd02818272c07f607c48087c0b241eee0027034c818541062024d00f1800640cee109102fa81a6c032606eb021183f641c560c9107c683a4c021e01e102f581274092a05b7021b8131c13760a328048c42440bea003502e88197c006e005300268083c0be6054700f180ad40ca60019033b83874131605eb00ce80c640122) (ReplayFast.packedGroup 0 0x10f880f82f9c106205f70087806540352))))
def a7 : List (Nat × Nat) := [(26,0x18209804581c40c2028), (27,0x1820a904c022c0e2061), (38,0x12807e830415008b03400c0052019), (40,0xf707a02fc1780b805b82d4148034), (60,0x4641820b504c022c0e2061), (72,0x4641820b804c022c0e2061), (79,0x2c010007e83801920b804582000f006102c01540a0020), (96,0x26c0b603b015c07c03801b80bc052019), (135,0x8c84001fa0f907783a01920c105b02d01600af054027013008b04201e00e206102400d405c02d014809004001900a0030010005), (201,0x2c00e0064822c10007f03081600a0020), (239,0x16007603801a00cd06502300c205e02c01540a0020), (313,0x10007e83dc1820b705a82cc160040), (379,0x2300fd064830415209804581e00c2029), (385,0x4b82500c105702a014409e04e022c10c08403700f807003001780a404c008), (389,0x25006801c00c005a02b014809801a008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea1033b81af40d7600a707dd80b44157e0b8706a5834440486061d01278379c12fe08e702fb8177c1c56022d07ff82d2c172900a7870e81a640d7605f302a38109c01510079801b80064006a069f070e801e405aa02c9016880b5c0bee05f30482829bc084e037706bc401e600320035070081b7c0bd21067034f829e41d06109102fa800dc01920ea10361819dc1c3a00a7003c818c40caa02bf012e80984049e025301288177404aa02b7043e80b7c1d4a05f2816fc17a401920ea1036181a7c0d7a069b034c81aec0baa0fbb05c382b9c0bda087902ef82e6405be05f700e481ca205bf053f04f083e94119205da815bc173c0d36069901bb80d6c06e205f305cb8177a04ab109102fa80064006a003700648029c0caa0677075081a7c14f20e01036f817a400f20261012881774049e05cf034d81a640d7605eb056a806d41d82077902f980724038205f702f6814fc14de0f3d02ef80dc4172d0251870081b7c0bd2069f053c803240d860b4901c180d9c0bd6074700da817dc027701c903bc403261c3a0699035d837a4085205f302a380ddc01530ec1027d83a941b5500a7800c800d41c0206df02f481a7c14f20e83001b83a840d8606770848817d41c3a0a1d034d81a640d76007901308094404aa019300ec8076c124a05f700db806d40bda053f0410817ac10f20eb3084382d240bba00a7030d80324027600a901c283ad414f60bf90574404ee0d36069902ea8175c203e0c330504402a6006a06c30848817d40a7e0eb3000c81a7c14f2067701b881d1c168a0e9c8053c17ac169205dd034f821e40bbe0419029f838040d8606a7035181a6c0d3205d9054f825bc070a06f906ba80dc405ea0ead03a383cf4177e02df052a401e620ce0e830361842440bea06a7035181a6c0d320f8d012381764153e096f0330841840df20d7501b88230c10fa0eef02f9400de00320035075081b0c0d3e06770848817d41c3a069b034c81aec0baa0c2b0329800dc0be60547021380ddc09f6086f027e813240bd605dd00ce8202405de085506b8817dc0592007902f38029c1c020a79036f8027c0bd201e301308419c06860f8d069f4029e1c3a00350848817d4006e05f302a380ddc10de05eb003c8179c036a00190213813f40d86069f027d813240bba0699035d8202405de085506b8817dc0592019d0329819dc0d6e0f53071581f7a00f3109102fa800dc0be60547000c800d4084e0e1d01bb813f40d86069f0437813ec099205dd034c81aec0bd608090177821541ae205f7016480014033a065302ea81a6c18560ea1033b81a941dea06e50590818e40d9a0dc502ec8176c0166002500f1809341f0a0192801bc00d40032007902f3800dc0c720ef4803cc1a6c0baa06bb034c81af41f760b87032980064006a0ea10361819dc1d060079035b818e40d9a06d3036b837140bb605d9055f81874017e0e1a803cc01e40d32003507dd8352c0d3605d5035d81af4170e0de901688194c18560019075081b0c0cee109102fa838040dbe05e908338187c174e0661032f83bbc10fa037102eb401e60d32003507dd8352c0d3605d5035d81af4170e0de901688194c18560019075081b0c0cee109102fa818940c56003707418186c0bb206d301c2838040dbe05e908338091c04ba02610630807640bee013b029f82bc402a605df0309802a41a6a037101d680ecc168a0c1903c38176a006f0699001a83eec1a960de901688194c00320ea10361819dc212205f5035181aa40bce0ef5037281b5c1be20dc5055f817ac017e0db906f683c2c138a0cb900f283ee2006b0019033b842440bea06bd034d81a640d7605d502e8830ac0ca60035032f800dc00f202b702ed81b34014e0fbb0168837a4041e00bf004882e1c003e0db906f68177c0c1601e5068f81dac1eee03190632837641a82049900c9817da014f02b702ed81b3400f20037001a8197c0ba2065302ea81a6c0d320c2b000c819dc212205f5070e81af40d4e06a5035d817cc0a8e00a701a2806540352019d079d817b40bd605df00eb8407c098e098b01ce82e640bee050301b483a3c0592027d027381774004e07db04cd80cac170e0f77075f8185417ce077302f380dd41066082f01c6c07540561037582f580ef41d2603fb04e540d160baa069b034c81744185606bd035d841ba014f06cd00598029c016e05dd00a78177a056f0079001a817440ca605d5034d81a64185600190848817d41c3a05cf035e81aec056e05df01a2817cc0a8e035d079d8262c20e605eb05c381d9c138e106d02ee8007c070604c90199802dc1ece050081a2c00dc006a065f02e88194c0baa069b034c830ac003206770848817d40d7a06a3035d81aa41f7602d106f48083c017e0b8706dc837b40c3a01e503b580c640bce06e504e282a7415c609b4818cc42440bea0e83030d83adc048502b7803c802440be60079001a81744014e010f02f5802440baa069b034c830ac0f6205ed001c800dc0cbe0653000c819dc212205f5070e8151c082e04c704c581ebc0a0603690838817dc04fa05dd016480c64005a004f015b8079403aa08a8818cc17440baa069b034c830ac00f20035005381ec40bda0e1d0848817d40122010f02f581ebc0bee00e70164800640a8e098b01b481774082e04c70281809f40ca6107104c6800dc0cbe0677035e81aec170e102905a8807541795010f82e88194c0baa069b034c830ac033a10068048c17440ca605d5034d81a64185606bd035d83eec1bd210ad05c3401e6006e0035032f817540d36069902e8830ac212205f5035381a8c00a6004d0107817cc00f205dd00598024406ba05df00878075c0072004f04d0800bc0bb206d304b74075e0bbe06a7035281a6c0baa05db036680cb41c9a070503ed4075603ae01d5071e4043e006a109102fa817440cbe0037002980134041e05f3004880d740bbe007902ee802cc0a8e02110329817540d3606990615800641c3a06a7035281aec073e039d074782684004e0d81047b800e41d7e061502ed8043c0655) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d9077a81b5c0c720037006483a8406ce037702ee817cc004e0fbb016882afc19c10079800c800d41d4206c3033b81a6c0d3205d5003c81adc0da606d706e281764186600a901b380ddc06f205dd02f983eec05a20abf0538402a60d36069902ea800d40d860079035b83714186606d302ec81b340bb606d7031c83a0c212205f5000c800dc0192) (ReplayFast.packedGroup 1 0x128c35e40b4e0b4c8054c1a6c0d3205d5001a81b0c0032007902f381b941b8a0c330848817d41be205eb035281a7c1642))))
def a8 : List (Nat × Nat) := [(26,0xc104c022c0e2061), (27,0xc104581c40c2019), (60,0xc104581c40c204d), (72,0x23009804581e40c2037), (83,0x7e83241820b804c822c0f0018), (84,0xc105c822c0e2061), (100,0x7e832418209904581840b2018), (135,0x46013008b0308154070037), (157,0xb0038010007f03081700b004f), (234,0x2c00c904582000fe06102f81640a0020), (235,0x30417c0b6054022c05c029), (296,0xff07e83e41b00d606082e016a08b04401e406a018), (418,0x230100064830413008b03c0160070020), (454,0x2fc16007f032411608003f81d80dc06102c814007c020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x247003c8016400be007103038210a02df003502f08198405aa0655000c81a7c0152020f003e801bc006e091700b2802d40cee020d0045807c401de00b9034c83eec1a96069b02ea81aec0d7a0b8706f48387417060b6d02fb8176c1dca0f7702558091c0bd20ae7003c8187c037a075302f68356c193901698037800d40bc20655033080b5400fa00ef005c800dc0cee036b01af817740bbe07f105c182db400f205f7077283ddc048d0165806e83ebc06be05de8045c1a641f760d4b06f4817840caa09db00ed819e41e4e00b4803ec01bc017200a901068080403ee0037034c83eec1a96069b02ea81aec0d7a0b8706f4800d40bc20655016a819840032067700808057403da09db00ed83c9c014a0247003e81b7c0dca05e902f38187c0272014304018182402a5007d801a817840cc202d5033b8091c0d820fe70408820540cf2081d02fd842440bea077b000c81a9c0d46069b034c81aa4019200af02ec801e412c606d104da834a40646021702ee80bd415a20263003e8022a015f003502f08198405aa0677012381a8c0d360699035483e34043a09b48052c19dc0032003502f08195405aa0de9034c83eec1a96019302fb83ddc1ab20e408037c02e40152020d0107800dc0d320fbb06a581a6c0baa06bb035e82e1c1bd20019034f800d40bc20655016a819840cee109102fa8387406fa028b0057802941f1e05dd02ef82c4c0e9a0b57030e8176402ca00fd007f807b413b601db07938032400aa0a8b00638035c10b2006f018d808d405f207a080b2c02e40cee00a9010781a6c006e0699070e80df40032069f001a81784014a0b13016a81984015e05dd03a681764159a028b07c780a14050200bb01068080403ee0fbb06a5837a40caa0fe70408820540d820cbb00b48076c03e601f100fa80594103a05fb0568805bc0bda041904b982bf40309016f833b81a641f760d4b06f4800d40bc20655016a8076c03e2069b02ea81aec0d7a0b87000c81a7c1c3a0ff900b7825cc030b078b02f4405be0d320fbb06a5837a403b601f5034d81f54030a085500b182e5202cb069907dd8352c0d3605d5035d81af4170e0de9050e8178c0ba606bf031e818fc104208230412817e4101e081f051c8204c102e081902fd82b4402ca05ed06cc8059c0309016580528177c015e05dd005d837a40d3e069b034c81064174a0b85057b806b402ca02dd00b7405a60152020d000c8387402d201bb00de817b412e605e880b4c00d40bc20655016a837a4017200a9014583e3c00320e2b02fb81a641f760d4b0848817d4041e069b001b8387406fa069f005282c4c0cc200af02ee81d340bb20cbb010683c9c01920fb900fa8079c0cee0acd02ea81aec0d7a0b87030e8177c0176020100fb83f9c10220815050e8178c0ba606c1035f8207410360fb502fd8205c01e60ad10409828e4103e080f02fc8209410460821030c8210c18220b0303028182405ba021905ac82af4190205ec8064c28740bc605d3035e81b040d7606bf02ea819e41f5500b9805480834041e0037034c83eec1a960de9000c81a7c006a05e1032a80b540cc20677070e81a6c04b2026104ed8076c0cf20f27005a80df4015e00a502ee82c4c0e9a0f2902ec402d60bc20ce307da803ba0153069907dd8352c1bd2003502f08195405aa0661000c819dc143a06bb005481ad40dbe06e502f48179c1ab20245012c8098413b601db06f5806dc19c603208054c1a641f760d4b06f4800d40bc20655016a819840032067700548096404c209db00ed802d4122e0ce300778193c1f6500b5833b80064006a05e1032a80b541bd2069907dd8352c0152026100c9817dc03b6025b012c800dc0d3605d5035d81af4170e069f0330842440bea0e1d01be8376c015e00a502ee82c4c0e9a061d02ec832ec1e520fad05e283bc4025a0aef008883c0201530037034c83eec1a96003502f08195405aa0661000c819dc212205f502e781a9c0d4a06a902ea809141e160f7706ac839040bd20e5306f0807b407c605ed01e383b9416da05df0054802bc0bba0e4302f3837c41e020f0702f582d04076e0ee08054c00dc0cee003502f080b540cc20243000c809141eee0655034c83eec1ab20d4b0785839040d3605d5035d81af4170e01ed077281874014e02290729817b4053607a906f481a7c212205f5050e8178c0ba606bf048b8338c01de00e107da818f4104208230412817e4101e081f051c8204c102e081902fd801e416520c8306f882b4410ca05ea803cc1a6c0d3200788053c07b4006a05e1032a80b540cc20677034d81a640baa0c33005c8210c01de005f003cc39140bb10037834c83eec1a960de9001a817840caa02d50330800640cee109102fa81a940d3606a902ea8175c157e0c33005c837b40486024507bb835640bd206df01f183c2c194a01ed00f2803bc1b7e0049002e8399a006b0019033b842440bea06bd034d81a640d7605d5001a81b0c1d420037003c8179c1dea06e5031c81b340dae0dc502ed830cc015200a707dd80b44157e0b8706a583444016a05dd00f5803240bbe0b2d06e382d1c0bda0ded07fd4032600320035001b801e40bce06e5077a818e40d9a00a90848817d4014e02d1034c81b5c1d420fbb055f81a6c0baa06bb035e82e1c1a960d11005a8177403d60df102f58176c0d4a069f036182c840bb20dc50064819dc0b9e087902f6805a41bb60de7055182d3416f60b8f04578091419060eff06ee82b3a02d305ed034d817540d760699035e83eec170e0d9902fb83c2c1c56026f014e8098404be077900c2805a4052501eb82ed818740d36069902ea81b0c1b8a0c33075081a7c212205f507f283874143a0547021381324126a0505042d835c403d60f0b07ff8177a016b0699001a842440bea0019001b802a4014e0fbb06a581a6c0baa06bb035e82e1c00f205e7077a81b5c1d420abf016881b0c0dca0dc50619837c40bd606cd02ed81a940d3e0b2102ec818e4019206770013802d419c20ded05c78109c1d820f0b07fd809441011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe1d050e8178c0ba606a5035481afc006e00a90107807dc0402020d005c801bc00fa09170671803bc011601f500b2802d40c7a08210411820940bf2080f040f828e410260817040c817ec02d2016f02ef82c4c16ae005907bb83564044e05e9056881b7c07ca097301f180f240bda01bf00b3821c200b3061d00f4800d40bc20655016a819840cee) (ReplayFast.packedGroup 0 0xde0bc20655016a819840cee))))
def a9 : List (Nat × Nat) := [(26,0x60822c0e2061), (27,0xf0064830014409e04e026411608804302100f2071030816000e004), (44,0xb805841e00ae054822c0e206e03080f405e007), (60,0x2a4116071036810407a02c), (82,0x58013208b03c81c40de061), (83,0x161054822c0f2071036818405200e), (87,0x17007803701a008b03881b80c202d), (90,0xa0030013208b04402000b403801800a004001e), (100,0xfd068032411606102f817407401e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3702f98387400320427033b8198405aa002f02fb8022c09aa04ff02748136c013a05dd0053813ac0bda01c3003d81a7c14f20055032a803cc0fe60c1902ed839a41b120d5f01a3817a4172a06df02538063c146a0b4b02f380edc1e01009d801b817cc1c3a00190213842440bea0677001a817840cc202d50017817dc011604d5027f8136c09d20655034d81a64013a08ed00538032c0fe20da506284029e0d4e06a3034d81a640baa05d904b7834a405f60b16804ec00bc0bee003702f9813ac0bda01c30277800d400f60019034f829e400aa05e1032a80b540cc206770848817d41c3a06a7035181a6c0d3205d5007d807b404b202b900c983834031e05eb055c8179c048e0f8d01588086c0bb2096f06ce83f6c1ad605d7062880bf41866004e803dc17dc1eee022d0734400be0032003702f98109c212205f5070e814e4005e006f81b181f8a005f0e1d0848817d4006e05f3000c8109c0a72008502ee80154006a05e1032a80b540cc20677035381a8c0d36069902ea8177c013a007b01bd801bc0bae06df0372830cc0bd205e7004f803ec04b2002f04b7826841f1a08f7067b400be0d36069902ea8175c186605df02ee835d4005e06f104e881f6c1be9009f82ee8029c0bc1007b82f0838740be60427029c802140bba05df004e81a7c14f20655034c821bc0ede05eb02f68063c013e01ed007881fc4082205d9047b801ea00df003502f083874212205f5001b817cc00320427029c802140bba009d032a80b540cc2037b0037803ec014f00ef03f881d9200df069b034c81754006e05f301bd8175c1866003502f083874212205f5000c8109c0a72008502ee802740d3e0655016a81a9c0d4607d700b7401560032003702f98109c0d3e003502f08195405aa0661033b842440bea0e1d035381a8c0d36069902ea81bb40a86006f02eb83c64186600a7002a802140bba0e4b007d805a406c607d702ef805be07aa0c3504b78009c134209d1047b837d202d305f302a181bb4084e0e1d02ea8059e191604fd06ae81dbc02cb04df0622402160992036f027d40156014e109102fa800dc0be60543000c8109c006a067702f08198405aa006f078c819540d9e06d502ed8176400aa00f1068b8036c1aba05de802ac1b540bb206cf02ed842440bea0677000c800d40bc202d5032a800dc0cc2006f00b48029c0be60543021383c640dda00fb007e803fc03da0085076b808fc0476016500ed807641e4e00c900638035c00aa08e880b2c1b540bb2003502f081984212205f5001b817cc0a8600190213819dc05aa006f078c803ec1dae023f005381b3c0bb6008500f6803f4096a04b7032a805a40bae06ed00b38059202d305f302a18109c1e320e1d02e781a6c0d3205d5062780dbc19e1016580b280064006e05f3021381bb41c3a069f01eb8029c212205f502a1800d40cee05e1033080b5400de0f19032a81a6c0baa01dd00c3817b412e60b89027082bf41a2a0a3d05d54059e0bb205f3070e81a8c0d360699035481dec02e609b502f582a64189a05dc80b2c029c212205f5033b80064006a05e1033080b54006e006f02f98109c0caa05cb02cd8064c1c7a0c530054c05cc0bd500a7834d81a640baa109102fa819dc0032003502f08198405aa003700378175c186605f302a18109c1e320655035e81aec0bee00a7036781b540bb605d903fd8038c045a00fb007e803fc11920ed705c3808fc0052061507ce4029e0bee069b034c8175400de05d70619817cc0a860427078c817840caa06a703518022c06c6036f02ef82f5c0bba07d9001c803ec014b004f04d0834620117069f053c817cc084e05e1032a8387410de04fb02f5813240115006f82f98150c0dda042702f0819541c3a0ce7036c80dec123606c50437817ac00de05f70045c23b403da019300b9838f200df05f302138150c1c3a037b027d8130409fa0c8b036c81bb40baa0d5d03b78139409be0c40801bc00640d3e003502f08195405aa06770848817d41c3a06bd034d81a640d7605d507dd837a4170e0d4b001b81bb400de00fb00f68064c03b600a502fb814ec011606d900538083401520e41025f82494039a047702f68106417120a62805cc28f40a6d00a9834c83eec1a9600370037807b4014a00a70106800d40bc2069b02ea81aec0d7a0b87007d819dc00320655016a837a4032605f70045842440bea053b04ed81dec02ba06ed034f81a8c0d5204b1024b826d40bd20ae700da817b40bd60419056c829aa014f003502f081a6c0baa06bb034c81af41f760b87007d819dc00320655016a837a403da019302fb8022c0db2109102fa814ec13b6077b012c833240dda0661070e83544049605eb023e837c4097e0219070f83d7c14d5008b866481a6c0d3205d502eb830cc041e0d2f0514833d41caa05da8037c00d40bc20037066481a6c0baa06bb034c81af41f760b87032a80b540cc206770848817d400de05d706198083c1bda008b063283ddc014a01e506df834bc19ea0e568045c175c041e069b034c817541866003502f0833240caa0661016a803bc0d7606bd07dd82e1c0cee007d036781b540bb605d9030e8355c1451007d8848817d408fa020f001a817840cc20cc9048b830640caa02d50077800640dda0de9033b81a9c0d46069b034c81aa41bf2096502f3826d400ba005f076c8298200df003502f081984006e0cc9048b830640caa02d500778338c003206ed034c83eec1a96069b02ea81aec0d7a0b8706f481a7c0cee109102fa81b641cca0e4b02fb817740a760fb101b580e2416da061d00708177c1f660fb90130801bc00fa04910245812c41496051b051e81d8c014e0c64803ec42440bea05f7029d81b64003206ed033b838740baa04bf023b811bc08fa0a410632814d4195e0a3c8037c00dc212205f502fb814ec006a05e10664800640dda0de907dd80b540cc20677070e81a640baa0f7706ac812fc0bd20de1023b811bc078e0a3d052082ce2006f069b02ea81aec0d3206bd07dd82e1c1bd20019034f800d4006d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x335016d800ac0bd6004f00c780794032500ed8848817d4006e05f3070e80064084e0677001a817840cc202d50017817dc011604d5027f813a409b6009d02ee8029c09d605ed00e1813bc00f6069f053c801540caa069907c88028401e600ed039b82ccc04220f2300c7805a61f1a0abc8079c00d40bc200b707c881a6c0d3205d50619842440bea) (ReplayFast.packedGroup 1 0x76c02740bba00a70275817b4038604ef003d81a7c14f20655034d81a640baa05d70619803b4135e00ef03fd830641fb600d306c480cec0666))))
def a10 : List (Nat × Nat) := [(23,0x1fe0b004c822c0e2061), (27,0x9904581e40e2061), (42,0xf104c822c0e2061), (55,0x8003fc1f20e806c02dc132078), (61,0x1fc0c0058022c0e206f), (62,0x14007882c011607903881b40c2029), (66,0x8003f41f20e806c02d4132078), (69,0x2000fd06483001700b004c822c10007f03c01840a0030), (78,0x5c02dc16009904581c40c2035), (79,0x2800c005a02c015008b04000e0060020), (82,0x2500fd05802a815008c043021007003501800a404c008), (83,0x3f41e40e605a82c011602c), (84,0xd404581840ba059), (92,0x2000ff07e83d81dc0e6072037814407e), (118,0x5001fc0fd07c83dc1e80f207303241800b805b82c015009904582000fe0710308140082030), (178,0x7f83f41f20f707883a01c80d606802d81600a2), (179,0x2000ff07e83e41e20e806c03401920b80580288132078), (180,0x2e00f0074032413208404001c40dc054028012005a004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37b02eb800d40bc20e5b070e842440bea001902138006c0bee0539004281774005e06b7032a80b540cc206a3034d81a640d5205d500e08072c039a01bd02f682b2c09c200ef0281803f401fe0b710364825240bb20a730285814341369005d870e842440bea003702f980064084e001b02fb814e4010a05dd001781adc006a05e1032a80b540cc206bd035281a6c0d3206bb0354817540bd20de101e2817b400ba01bb00e28071c159603e307bb8128c09560f3302ed8396c06f6036300778175c0bbe00ff06198305401b608c9002fc00b4170d005d801781adc003605f706f0800640bd203c502f680f241c3a109102fa800dc0be60427029c802140bba06b3001a817840caa02d5033b81a640d76005d004e821bc015204e5056a81f5410aa078c802ec00bc0d6e001b02fb83784003205e901e2817b407920e1d0848817d4006e05f30213814e4010a05dd001a817840caa02d5033081af40d360699035d817541cb6037b01b18175c0bbe0c33002a81b240bb600db001c803c401f6004f001682e1c002f001705dc401560d36069902ea800dc0be6037b02eb830cc06c605df001a817841cb60e1d0848817d400320427000d817dc0a72008502ee800bc0d6e06b3032a80b540cee06a3035481764019607f1007d803f403da09a105398077419fa003f02f381dec0c2a0a4d066f80f720037002f035b80064006e05f30213842440bea0e1d035e81a9c0d4a069b036081aa40baa0e2b000d83ddc0456022d02f48394c0bb603e501e380f8c0d9605d7002a811340a72052d0298813f4169e0363071240156212205f5001a800640d3e003702f98109c005e06b707158006c1eee022b072981a940d5205e901f1808b40bb606cb002a81b240bb205e1032a80b541c3a0699069e8151419de061500428017a00ab05d702f9838740d7a0699036080dfc1e320d39029c8113200370019001b817cc084e003502f08195405aa06610848817d41c3a005d0045814e4010a05dd000d803c406fe0e38800dc00dc0be6109102fa8017401160539000d800bc0d6e0019071581acc00aa0427034f800d40bc20655016a819840cee0e1d035181a6c0d3206a900ae807b404b2019300f08091c0b7a05c703bd80f5c136a0c9302dc804e40882015702f4401760036002f035b81acc0032003702f98109c0d3e003502f08195405aa06770848817d41c3a069b034c8037c01c605df02ed80d8c16ae06cb0364802740bb204ef0275802ac00ba0d3d0677833c41c65005f85268177200bb109102fa819dc0032003502f080b54006e05f3001781acc0d6e001b006f8177c06c60e1d034d81a640d3e00e302ed82d5c0d960427004e813bc09d600ab02f681b240bb205d50619838ac00aa0655033081af40d76019300f68098401de07f10123831e41f1a00d3002f801740bba03d502f38210c18d603b905af80b7410660b868055c17b41c560427034f817840caa0fe5070e828740d7a069b034c81aec0baa0f910055802dc1a720b8705be824d403260d99042d8028603ea09b28045c006c005e06b7000c838ac006a05e1032a80b540cc20677034c8022c135e0b3307c8834f20037002f035b800641c56003702f9800d40bc20655016a81984212205f500508006c03da02bd007880dfc0152008b01584006e0142002f035b801540032003702f98109c0d3e003502f08195405aa0661033b842440bea0e1d035381aa40baa001b017880f5401520e5b007880964048e00f302f581e541be203bb028f814a4043608b7051f403ce006e05f30848817d40152037b029c800bc0d6e06b3000c8109c006a05e1032a80b540cee069900c7805cc0bda0e3d0270833bc087a05c70711811b2015305f3029c838740ede086f02f68063c0bd500a1801781adc0d660019001b817cc084e069f001a817840caa02d50848817d41c3a06bd034d81a6401be00e302ef8176c06c60b57036581b24013a05d90275817b4031e019502f582df41b760df1010c8299a0037002f035b800641c5606b3001b817cc084e069f001a817840caa02d50330819dc0d32008b0158826bc05720f9101bf8006c1a960f310174838f40bba02db00544022e0032003702f98109c212205f5070e8022c013a027d02778177a013b0975027e4022e005e06b7000c838ac00aa003702f98109c0d3e003502f08195405aa0661033b83f9c10220815070e81b041cb6037b01b1803c40bae05df00ae809640572027b013a809e4048a0247063c80acc0bda02050349825cc15fa0ad102f4817ec02ae0681040e400be00aa003702f9800640d3e003502f08195405aa0661033b83f9c102208150360829e4005e05f7003d8022c1cb6037b01b180dbc0bae009f02ef807b404b202b9006f8064c1c7a01d501228091c056600ed0102807ec0d26067b034b82f22011700350017801ec0bee0019034f829e4006e05f30213817840caa02d50330819dc212205f5070e8022c09aa04ff004e8177c01be027d0076823b412420f9100508175c0e9a05d90092803cc0325012582fb800d40bc202d5000c819dc0d3202bd013080ac41ab60e2a8079c00d40bc20661016a81954005e05f7033b800640d3e0a79003d802740bbe00df070e800dc0be604270848817d4011604d5027f809f401da08ed0490802840bae074d02ec83e4400aa0699071e8075402e60737015880494057e01688076c17dc03da02b901c68064a013b0e1d000c800dc0be604270848817d40cee003502f08198405aa002f02fb8022c09aa04ff003d81a7c14f20055032a81a6c0d3205d50274813ac09b605ed004e81774014e00ed00f68096403260e3d012383e34031e077b010e82c4201db009d0017817dc1c3a0019001b817cc084e109102fa819dc006a05e1033080b54011604d5027f813ac0bda01c30277801ec0d3e0a79002a819540d36069900768367401e20737059982364031e019501a382e5201db109102fa800dc0be60e1d000c8109c0cee003502f08198405aa002f02fb8022c09aa04ff02748136c01d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69f026f813840bda0a3b0220811b415ae043102198250c0bd605e706b88063c00120bf70045c32440049005d870e817cc084e05390042817740d3206bb004e821bc15aa078d042a835c200ab005d0017800dc0be6003502f08195405aa0661034d81a641cb6037b01b18175c0bbe008b002a81b240bb60b71006d829720117003702f980d8c0bbe) (ReplayFast.packedGroup 0 0xf3830b83b7c0bd900ab834d81a640baa0c3302ee814e4084e))))
def a11 : List (Nat × Nat) := [(11,0x60021810005702301040700370178080010007), (13,0x9904581fc0e2061), (23,0xb004c822c0e2061), (42,0x1c00b904c822c0e2061), (46,0x7f83f41920b80500264116078), (47,0xa204f027010c08401a80a404a006), (69,0x2c015409a03801a80a404001900b0050010005), (78,0x3f41f20f60740360170078), (80,0xb083580ec05e02b815408c016), (84,0x7f83f417009904581e00c2059), (85,0x1fe0fd07c83dc1c20d0064831c1680a004c822c0c203801b80a4040005), (118,0xa083f81c00c904582000ec06e030814007c020), (121,0xd606a022c10807402e015409a0440120050010005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f800481744006a05e100518177c015a05dd005d817cc016e00bd0003842440bea0e1d004e83bec09d6108c8003c00240ba2003502f080064212205f5070e800bc000e00bb0056817cc0bba054502118246a000f002f0003800640dd605d5034d81a64001205d10615800d40bc20655016a819840cee109102fa81af40d76003707dd837a4170e007d007c8057403da0091000f8177c002200130305818440bda080305ec8104c030a0cef06a08050c027a05d9060481b440bee0dcf027882d8402a50185835d82874212205f5033b80064006a05e1033080b54001200070017800dc0baa069b034c817441856007d007c83a440caa06bd07dd82e1c1bd2001f03058200c0c8208210008817b4082606eb05ec8183c012205df012c8057401fe06a1070e83f541b9e104306328170c162607e104fb81f2c01ae1086803ec1a6c0baa06bb034c81af4212205f5033b80064006a05e1033080b54001200070017800dc1f760b8706f481bac0ba20c2b032a8287401e20ce30077830641fa20079003e83a44003e064300088182c0c22000d0410817b41f660bd908438078403e2026100a88170c048d007d801a81784003206eb0017819540cc202d50077801e401e20c1907e88338c212205f5033b80024000e0037035083874028e024d07ea8091c18ca0e890765817040b760e4b07d781184126605dd07d9840ec0e9a0cfa803cc1a6419de0078801bc1bac0baa069b034c81744185605e1032a838740be6054502118246c131605dd02f581e4c006e00f9002ac17dc01de07f107998176408ea0e3a8017c001c003206eb02ea81a6c0d32000902e8830ac006a05e1032a80b540cc206770848817d41c3a06a702eb802dc005e05f302a28108c09f6098b06788132c098a05eb02ee835d4006e07930002817dc01f20ad30799803bc0bb204750066826a2005f000902e8800d40bc205d7005b800640dd605d5034d81a6418560655016a819840cee109102fa81af40d760fbb06f48408c041e0b8702ef837b402d201850107800640dd6003502f0819dc00f90007800c81bac0baa069b034c800240ba20c2b001a817840caa02d50330819dc212205f5035e81aec017a002f02f983eec1bd20b87002a8177c000e05d70107837b402d20187003ec373c18ca007d06804061e005e05f300038175c041e069b02ea81aec0d3206bd07dd82e1c001205d1001a81784017a0019037580b540cee109102fa8061602de005305148176c02e706cf06e8405be006a05e1032a8198405aa000902e8817540d3606990615837a40d7606bd07dd82e1c0bae020f00b4803bc19c6109102fa837b400320677050e83a44003e0643030780044001a08210025817b41f6601e507fd8421c13e90169807c803ec01e70bdb000f4001e00aa05df000481744006a05e1005e800640dd60655016a819840cee035502ee8001c0db206d10365817640bb607f1012c83e12000f005502ef80d540bba0019035081a6c0baa06bb034c81af4005e05f307dd82e1c1bd2000902e8800d40bc200bd0375830ac0caa02d50330819dc212205f5070e81a9c0d460e8906e78119408c2045d0079803e402ba025903c983a44003e103f02f58362c000e0011030882ebc100605ed02ec825bc17b20a5301798055c0b760b8902e1830a41e7209f680abc1984048e0d01009e808340f3a01528079c01540bbe001903758373c06aa05dd0182800bc0be60de9000481744006a05e1005e8195405aa0661033b842440bea069b034c8175401e20ce3007781fc41c960c19003c83624048e00e1013083ecc15960f9f04fa40156005e05f3000481744006a05e1005e800640dd60655016a819840cee109102fa81a9c0d4a06a3034d81a6401221023007c8093401e2092105b6830640bee05db077283f440d960945024c80c1c048e0cef04b7400be001205d1001a81784017a00190375817540d36069906158195405aa06610848817d40a8a0423007981774005e0125007c81e4c0bd604c700ab8177c07020091009c80154129501578848817d401e605dd000481744006a05e1005e817540d36069906158198405aa065500178049401f2079302f58131c04b200190211815140dd60677070e80d841b9e0c5907dd81724157e0d00809cc17540d36069902e8830ac1c3a009103d883922024b05dd02f081a9c0d46069b034c803c40fe2009f04b780d84060e041102ef403ce003204230848817d40a8a000902e8800d40bc200bd0375817540d36069906158195405aa0661033b838740992036d01ab8177c20460503002a840640bda080b00ca803e403c600f10671803bc01b600dd02ed83ecc1a8a00ab80e0827d200ab05d5034d81a64001205d10615800d40bc20655016a81984003205f70715802aa005f00190211842440bea0545000481744006a05e1005e81bac0baa069b034c830ac0caa02d50330819dc1c3a00550017817dc1c56003702f58131c0a06035102ef802ae124200df013e803e4057202b103d883ddc04560e5302f6400de1c5605d5034d81a640ba20c2b02f081954033a0793007c8078c01e20ce300778078401ca0fb28017c17440bc200bd001b800ba00ab00190375800d40bc20655016a819840cee069907dd8172400aa05d903f8833bc01f6025907ea82afc1fe1005587dd800d40bc202d50330819dc212205f5034c81b440d920abf02ed837b41a660244801bc17440bc200bd02ea81a6c0d320c2b032a80d4409c205df02f68202c01f200f103f88036c1a11002f8359815140baa069b034c81744185605e1032a838740d4e07950281817ac099204c500ce81e4c01f201e3007781fc4019a05d906b981b44036a0d75064c8006e0a2209a88004c00d40bc20655016a80064212205f5070e81a6c0d3205d5034f800dc0be60427001781acc0d6e001b02fb814e4010a05dd002e8396c06f60363002a8175c0bbe0d3d061983c6c005a021101eb80f54015607950281817ac183e04cb026280024148a0ad302198176419260d73021e806d401e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d5034d81a640ba20c2b035e81aec18b60dff000f400be003206a10003817540d3606990004817441856003502f08195405aa0661033b842440bea0e1d02e781af40d760f91005d802f4016e00ad005182e1c0be60b1302ee8177c0c3a074d03f081764005e0417070883cbc0bda071d07b783c841e3a05f700c98038c045a097700f4825b41085) (ReplayFast.packedGroup 0 0x7d8708817b40bd60037007c8078c19c6092500ed807640bd201c5036f80322006f))))
def a12 : List (Nat × Nat) := [(3,0x70822c0e2061), (4,0x4c822c0e2061), (13,0x7e83d41ba0bc05682a814802c), (23,0xa904581c40c2039), (27,0x8c026011605802b8154070020), (42,0xa004001fa0d806002e015208b04001f80f004101c00d4060020), (60,0x70834015208b03881b408203d), (62,0xfd07c83801b20d606a032418009804582000c205002080e0060020), (85,0x16004001840b805802b814009e041), (121,0x12808c02a013006802c00e00600290100064010007), (146,0xa003f41f20c005c82d016008b04000e0060020), (156,0x2300ff07e83e41aa0980458184070037), (171,0x5c029c0f007403601ae0c904402000f2071037014009e04d023010401c00d), (180,0xa082a013006802c00e00600290100064010007), (183,0x11806802c415008b03c81c40c2038), (185,0x7e83841620af054022c1000710340140082038)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce300778306400b201e300f28098410160037000e8007c0bbe05eb00088131c170e1079074a818040bfe05dd03b98013c1086035701c48179c00ce009d03a580ccc0bb60f13019d81b24169e05d907bb83e3200d300690076817ca00d30069000481744006a05e100178175c016e05d5034d81a641856065500358007c000e02d50330800640cee06bd035d83eec041e0b8700b48183c01e20ce300778012c03ca00588076c42440bea0677000c800d40bc20661016a80024000e05d100178175c016e007d0076801ac00d20655070e803240bee019300f682484013e05df01ab805be09d6009c8076c01ac00d2000902e8800d40bc2002f02eb802dc000e0655016a81984003206770848817d41c3a06b700b7817cc00fa00c902fb8064c03da00ef049081fec0bbe05db027581b24013a05d90072c0d5c1cdd00c982f9817540d36069902e8830ac1c3a053903d7813840bd6050303c983c5a00d70007000481744006a109102fa838741bd2019d02f9817ac0f5e006b07618032400f5006b801a817841bd205f3070e842440bea000902e8806740bd607af02fb803940bbe00df033b800640caa02d50035807b403aa0007071e80ae404b204c700d4819841fce0811040a81b04209a00ed033d809d409da0279040e8140c0bf605430123809140d0e0693056840396212205f5033b800d40bc202d506f4817cc1c3a000902e8806740bd607af02fb81954000e00190035807b41c7a077b012c8131c0352002f02eb819840d4e06a3034c81aec0baa04eb004e8140c06ae054302ee8032400f6024706028179c1f1a021b02ec82c7c074a09ba8064c19dc0032003502f08195405aa0de902f983874212205f5000481744033a05eb03d7817dc00d601ed00ea8001c1c7a025900ae8069403520661035281a6c0d3206a9035b81abc17820df103ce82bf40bd2022b0057c21a411c1006b86f4817cc1c3a109102fa800240ba2019d02f581ebc0bee01a9001a81784005e05d7005b8195405aa0661049081fec0bbe05db02758027406ae05dd03ec81fc41a0d0069800481744006a05e100178175c016e0007032a80b540cc20019033b842440bea0e1d007c8078c01e20ce30077801641bd201a900ce817cc0bd607af02fb838f4124200e507d98177c0d6e04eb004f80d5c01390059850e81aec03b601d903278192c1f660821036f8421c0bd1002f8003800240ba2003502f08195405aa0661000c819dc0d7a069b034c81aec0baa002f006483eec1bd20b8700c2817dc031e0ce30057817b400b205df004882db40bb60b67030f806b200b300af02f6800bc0cee0019001a817840cc202d50003803241bd2018502fb8063c15e6065500778338c01e2069b02ea81aec0d3206bd07dd82e1c001205d10615842440bea0a1d035381a9400b206cb017f82a04065a006b05b3801a4035a0e91000f8190c0c220821084381d4a015f069b02ea81aec0d3206bd006483eec170e0de90017800240ba20c2b001a817840caa00af000881db200b30677000c800d40bc20661016a8001c005e00c906f4806140bee005902f481b7c078a0de0802cc1a6c0baa06bb034c81af401920fbb05c38176c0c3a002f033b80064006a05e1033080b54000e0de900c2817dc031e0af3032a803bc19c606a1000482f840ba20c2b0848817d4143a0fa900d683a44003e0643030882084210e01db03a9809840dbe0aa5002c812d40e8501ad86f4817540d3606990615828740d7601e3042081c6c03b2064901904063e0cee0019001a817840cc202d50003800bc01920de900c2817dc0d3605d5035d81a640d7a0fbb05c3800240ba20c2b032a828740bc605d3036081afc01f200ff00f6802441d22001f038d80764015e05df0322819340c1e0013033c817b409e2082104118206c14ca0825040b817e41026080f051c8207c031e05eb04cc817a4035a05db006b821d2035b00c906f4807b4015e05ed001a8178405aa0677000c81984000e002f00c2817dc0caa0a650004803e4012205df027881a6c0baa06bb034c81af41f760b8702e8830ac003e001300c7817ac133205e902068182c10060611012c805740d420be1070e81a940d4606cb01ca80bfc158e06b907c98055c0dca05e680c7c1afc0bc606c10003819dc001205d1001a8178405aa00c900f681c6c0caa0de900ec819e4103608170409828e40ba605d5035d82874005e069b034c830ac01f20e910322820840d7a001f03268208c104a05f904078207c1f760b8703058183c012205df007f800640d420be10330838740d4a095900da8354406aa05e7010781b940eb20b1303f082a2c0bb1018582f081954032601ed00a140326005e001903508001c001205d1001a817840caa02d50330819dc212205f507f382044102a0e1d0360817cc00fa00c900ca806741df201a502f6817ac0bce096b00c28131c0f5e05e902fb808ac03920e3d00d7820740bf60143012c80ae41b4602b3007681a5c09da009d028180d840a8605df039182b2411c2027900c3c1a1c15a1014382f08050c01e100c982f9800bc003206a1001a800240d7606bd000382f840baa069b034c81744185605e1032a80b540cc206770848817d41c3a06a50064817b4030a019300ec817dc0f5e04e102f583c74036a05dd02f381e4c0dca0759007c83432030b05f302ea81a6c0d3205d10615817840caa0e1d00f68078c01e2014302fb81ebc09c205eb078e81e4c0bb9014382f081fec1b4100c98848817d40cee0019001a817840cc202d500048001c005e05f3003e81a840baa069b034c8174418560655070e81af40d7600af00f68078c01e200ef000e8007c1016003700088177c0bd60b8701b08131c20f20eaf074a802740bba053907b780e240bee0331018883672015f002f000c81a84006a0009035d81af4000e0be102f08195405aa0661033b842440bea06a503548064c124a01db00ec817dc0bd201c500e381dec0dbe0eab01f181d0c01920f7703688338c0bb202590057401f60bc20655020b8107c00f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x109102fa819dc0032003502f08198405aa0009000381744005e05d7005b801f400d205ed00ca817540d3606990615819541c3a0067007c807b41016003700c98177c0bd605f7027181e5200cf109102fa819dc0032003502f08198405aa0009000381744005e05d7005b801f400d205ed00ca817540d3606990615819541c3a06bd035381aec01e2) (ReplayFast.packedGroup 0 0x1ae01de001f00f18016200cf))))
def a13 : List (Nat × Nat) := [(23,0x54822c0e2061), (44,0xb0038019208b04001840b005001f80f4074020), (51,0xf904581e00e2061), (52,0x6b822c0e2061), (53,0x5001c00c9060026011608003081600a004101f80e8070030010006402c008), (87,0x5c029c0f006702000fe07103701780ba050027813408c030), (100,0x2300ff07e83601ae09804581e00c2038), (114,0x3e41720b7045810407a02d), (161,0x14006002a411608003f80e0060020), (183,0x7e83e41d00d806b82e016e078), (195,0xe0607203681a80d2066), (214,0x119070022c100079030814009e03a018008003200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d106c940176000e05ef0848817d40dd60d0b034c81aec1c3a05450211802140bba0ad502f581b140efe0cdd06a581a7c11c606bd035381a6c0d8206a902ea8027409f60923002e81304098a0511028682154080605f705d18291417c603d9027480f84176900358003817bc0846109102fa838740ba2003500c2833c40bba00b300568175c05ce05e080c2c02f4183a05e0801ac17540d36069902e8830ac000e05ef021181bac0b1a109102fa815141c3a003502f081b1c05ce09b7044d83bb416de05d702f383a0c204a02110034813ec0a06035101b48019c0bbe05dd00a5c03b407fe014b00a4c06440bd900ed82ee842440bea000702f781bac113605e7074180b9c0bae0739070e81a9c0d46069b034c8175407ae07c50357830d42076096f04538009c02920fbf00764052e0ba2069b034c80ffc0e0e05ed051d8005404fe0889022180f2413390069800381a64212205f502f0817bc0dd6069b036382dbc0846089b02f3822e40b9e05d1035d82a9c0ece055302b981ce40afe057901738175c0a8a086304db815ac0aca05d506158155c1c3a06bd035381a8c099204cb0262800640a2205150286817741aea0ab702b38163c0f8a03d5035780ec4205a0733054f821ec064a0b9902c2813dc004e05df04af8157c00d20191044482acc00a600ed86c08268200d305550848817d4099205dd02ef822740b16056902b1813141aea05590265816240ac204c102b78175c0aba000702f78108c0afa06eb02a2816540b0209d902c8838740b0606a902b881af40d3606bf02ea815ec0bda0b6105e88063c079603cd01fc815d40b260399051a81f6c0ada0577061e8156c0b0e0c8e801ac17540d36069902e8830ac000e05ef021181bac212205f502a2838740d7a06bb0328800bc006a04c7026481314003205eb00c88067c0bda0bd90076801a401f2014b015c8008c031e05f7011580614013a09fd02768177c0562000f021f82e1c032a07be80c2c063c0bee109102fa81744003205d5034d81a64185606510264801a401f2002300ae8052c0bba04c702f5813140996000702f78108c0dd60545070e81af40d4e06a3035d806140bbe000f05c383c6c032a086303df81ab40d6606c7081a8323408c60381058c80c1c0e3e05d880cac17ac000e05ef0375842440bea0e1d034c810dc0a220433028a82a74156e010d01ea8229c0d5e0f0880c7c42440bea04c702f581314000e05ef021181bac0a8a0e1d034c82b841fda0511021981ab4153a0ab701ea403b6212205f502628132c099204c70003817bc08460545070e803b4013a018502ef8037c01b605f702ed82b84087a050d04a4406160bba05eb03308001c0bde04230375842440bea0e1d035381a8c0d36069901ae80d840bae0d7505698176412de06c9036a81acc0d5e0fef07ef8291407a900ed827b813ac00fa05de801ac00bc0ba2000702f78108c212205f502a28387409f6050301a88177c01ba05f7006f800d201bb0e1d0848817d4000e05ef02a28108c0a0605d10270803540bda019102f5400d606a205df032881984000e05ef021181bac212205f502a2838740d4e06a3034d81a640bee003502f580644033e05ed05ec808ac01ba046903df826dc0d5a06b30219803c407aa05e7055b8052c117e06ff04b74037606a205df02fb809f4084606eb044c80ffc135e02b104d580eac074e0369015c83a3c164a05dc801ac1984000e05ef021181bac212205f502a281e64086209b900788218c057206b3001a40356000e05ef0848817d40a8a0431043181ab4084609b9070e8140c09f6035102ef817540d36069902e8830ac0dd607af02728137c12e2044502f6817a4147609b103a0400d6000e05ef02fb83c3404fa0b1a8017c17440ca205d5034d81a641856000702f78108c0dd6109102fa815141c3a06bd035d800bc01f202b9000e8007c0012001902f68140c17b204e10275813b40bee05df01158037c001e02b105c3810fc000609b902f5400be0ba2065103308001c0bde04230848817d40a8a0e1d0353800bc056a005300c4800d4013a050302648132c098a001902ee801a4183200d5006d8038c0bbe05f701ae80d8401de012503f8835d4019a06b302ec826a41c420862806ac1984000e05ef0848817d40bb600d5017381b2c024900d582ed8175c01aa009f01ae8075a006b065102ea81a6c0d320c2b0003817bc0846109102fa815141c3a06a70351800d409f60cf1026581314003205dd00348306400fa05df0271817dc01c60da302ed8175c1aea00d507898268412dd00d582ee81b340d920ad302ec401f61832109102fa8001c0bde0545070e81a9c0d360699006f8036c0bee05db03f283ccc09be04a5072682d3c0d9608f705f5401a60bba109102fa813140cc2000702f7815140d4e00f1007b81b1c05ce00d500658218c1aea001b02ec400d60ca205d5034d81a641856000702f780d440bbe003502f68005400d202e701d580e8c074e036902eb801ae1d1e01d702ee8009c13a1006981a88177c0bda027f03308001c0bde04230375842440bea0545035381a940d36069902ea803c401de0921060c8036c01ba05f702ed8137c1a8a006902f582cfc159605dd01b68175c16d207db035982d3c0a4a04688034c001c0bde04230848817d40a8a043104dc8218c0a4a06b307264019e000e05ef0375842440bea0545034d81a640d8e0369075f8339416dd003583308001c0bde0423037582f6409c204ed02fb8248401be022b0448826da005f05d10328819840baa069b034c830ac000e05ef0211842440bea0545070e80d14003a000902f68006409f6050301a8813840bbe092102fb400660d3204c7026483a3419ca05ea8004c17440ca205d5034d81a641856109102fa8001c0bde0545070e8217c006e05df02f583984098e0c7e8003c001c00ce05f28003c00240ba2006902f680654006a05e100178175c016e000702ea81a6c0d320c2b032a80b540cc20019033b81af40d760fbb010782e1c02d2001100788338c00d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b30017802f4208e0f18801ac001c0bde04230375842440bea0545070e81af40d360699035d800d411c6069f0685829e40d8a0d4b066e802140efe043702f583c6c0bba0ad506468017406ee037b01b18175c0bbe021101ea82b74032a04c501768140c10b6040305f1406560bae002d02f08179c1f22069b034c8175418560651057682b6c0bb2) (ReplayFast.packedGroup 1 0x3580a180152005f109102fa8001c0bde0545034c81bac08460035031983f840cd6067106a582f640bce0d8b02e8817b411360fdf00c8817840d5a))))
def a14 : List (Nat × Nat) := [(3,0x22c0e2061), (4,0x4601f20d804c022c0f007102c015c082038), (12,0x1fa0f907a822c032015), (23,0x1f20c904582000f0071), (26,0x5002000fd06c03001700a904582000f004101c00d4060020), (46,0x3e41920b804c822c0f0071), (51,0xf9064830417208b03c01c4032015), (52,0x3f00f907a832413008b0388120080038), (53,0x12806082f81780b605a02c015008b02080dc052008), (62,0x1f20f706c02e0116078038810407e037), (106,0x1fe0f907a035419209804581e00e2041), (110,0x1fe0f907a032413008b03c01c40b2041), (118,0x6c032418c0c105a022c0e205002400e0028008), (164,0xd604581640aa019), (165,0x3dc1c20df06c03241820b404c022c0e2055028012007003701a8064028008), (194,0xb904581e0072019), (199,0x7f83e41ea0d7064822c0e2048)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf1004e813ec13ca05dd026581314003205e7055b83a0c00aa06b1035b81bac016605f7016582814075a05d9053a806d4070e0133053d80c5c0bad00b38375817441c3a07e502708177c0bda09ff00ca4024e0ba2000702f7800d41eaa002502c6842440bea0545070e81a6c0d3205e503758108c05ce09b7044d833c4013a04fb02eb8179c0bba00190059819c401da006901ff81c1c059605ed02fb835dc14750035870e842440bea000702f7815141cc205eb001281784059605f7001781744012605e5021181e0c029200348049c1784004a02cb02fb800bc0ba2065102ea81a6c0d320c2b070e842440bea000702f7815141cc205eb033a8397c006a0423020a80c540232019d02f68020e03520105065e801f61e5a011b06f0400d60bc200250165817dc005e05d10328817540d3606990615819841c3a109102fa8001c0bde05450730817ac0d4e0cf1004e813ec1ce607e507998177409c204e502628177c10ce05ed003e803e4013208d5000a803d4012605d900668020c08ea09a9071d82fc2005f109102fa8001c0bde0545070e81a64084a005d067581dbc0bca05df02f684024125a0d368012c42440bea000702f7815141c3a06bd034d81a640d7605d5001781794178a0035080481b141a960425004283e441e3605dd01088175c06f60e6104a88027415aa02e901778397c10aa0d7102fb803dc0bc206610328806dc004900f781bd81a64000e05ef06a5842440bea0cdd02f38185c084a0e8507c883a8c0dae0835041883d5c004900358017817940cea000702f7842440bea05d1001a8061401ee05eb020e806ec0d8e079901b981d5c0d6e06e102eb817a40cbe021100268093c1de501bb801a83874212205f50003817bc0a8a002f02e88061401ee05eb020e8131c0a06035102ef826e4086205e502f0819840ca201bf023381acc0376019702f681ebc087e04ed02fb83c3416e901bf82e8817840ca2066101a88177c000e05ef0848817d401ee05eb020e826e40bca069b034c81ad40d6e06e102f4833e40376019706b6817b40bee007b027682dd2037705d102f0819440cc205e5033a8001c0bde109102fa80c5406da01bf02ee403de0ba205e5033a8001c0bde109102fa8067c037a0dcb01088175c06e6036d02f0803dc0cc2065100dd81adc01f20124807bc1794212205f50003817bc0cea05d100cf806f41b96021102eb80db40bba037302a2803dc0bce0d7300d4826fc0bb20637035981974037f07e70092406f60ba205e50848817d4025e013100dd8178406e605d7032f80844009901bb82e881794033e0675035d81a6c0d3206bd02ea82f14000e05ef03288336c1da60314807bc17440bca019f033a81aec0d360699035e81754178a000702f7842440bea06a503548372c197a021106a18175c170e037301b080db4000605e102ef819840ca20d87007c80934024a00ef003c83f52006b05d10017817940cea06bb034d81a640d7a05d505e2842440bea000702f7815141c3a06a50354839841cbe05eb001a810540bda00f702f0819840ca20315008c806a4020a019d065e83cb41a86011b06f082e1c0bee0f91001b806de01f2014280cec001c0bde05e5033a817440ca2031502f681aec0d360699035e81754178a109102fa815141c3a06a50354804bc031a0cdb042f800dc0bba05df07c881eb4170e04e302778350c002205f70829826ca023305d10328817b40d76069b034c81af40baa05e505e2838740d6206e10373806540bd205e700978336c10be003702ee802dc0e9a0b1305058176201ef000702f7800d4082a05ed070e842440bea05450730817ac005e05e502e88397c0cea06c7007b8230c0bb2019d035b81bbc0dc206e700ca817a40bce025b008c40676212205f50003817bc0d8e08c302ec819740bd605d102f2819d40a8a0699067780674035201b5012d806dc0bba0383050981cd40d9a0f8502ed406de04b601330082842440bea000702f781b1c118605d9032e817440cea06bb034d81a640d7a05d505e2815141c3a06a503548001411120aa102ef82e1c116a0d4300088176c20ee089307c2818740bae06db041d83d5c19ea0bf9018e406d60bb2065d0003817bc0d8e05e5033a81aec0d360699035e81754178a109102fa81a940d520dcb065e808441a8605d705c381b5c0006073f01d681774070e01ae80d4c001c0bde109100d4817d2035f05d9035d81a6c0d3206bd02ea81794178a06a5035480414197a0d43054a82e1a033b000702f781b1c0bca0675035d81a6c0d3206bd02ea82f14212205f5035281aa400c6012f01268372c042205d7036b81cfc075a101502ee83b2c197a0b730805403de000e05ef0363800d4082a05ed034c8173c1c3a109102fa815141cc205eb02e881aec0ece002f02f28397c0cea069b035e81754178a06bf033081944062a06d700ce81774070604c903d681d44066603b3038c80ce40bbe0c2500518217c0b4600f900978093401ee0195003c84052033b000702f7817940cea05d1032880c540dae05eb035d81a6c0d3206bd02ea82f14212205f504338018c025e024d00ca80674035305e7021983d22033b066102f2819d40d76069b034c81af40baa0bc50003817bc212205f5035281aa41d060cbd080a8350c1d6e05a1055782e1a032b06bb034d81a640d7a05d502f282f140dc206e704be8423a006b0e1d0848817d4000e05ef02a2839840bd6002f02f2817441cbe0675035d81a6c0d3206bd02ea82f1409f60cf1026581314003205dd0524800d400aa09e5035b81bbc0dc205e702f4804141d06106700ca819840ca2080704334065620ce000702f781b1c0bca06750848817d40d7a069b034c81aec0baa08c302ec83e3404b60f3f00bdc27b4170d00558003817bc0d8e05eb02e881aec0d360699035e81754178a109102fa815141b660105039c8119c02d6017500bd8336c11ae0d3e801ac17940ba2109102fa8397c0cea06bb034d81a640d7a05d505e28001c0bde05e1033081944015a0867018a803e40069) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8fd02eb809dc02c20a6d036b81e9400660f568059c42440bea000702f7828140bb205ed033a817440d8e0545070e81a6c0d3206b1035b81b840dce090700ca80eb40bd2097d02f381774025e015f009980e1c03a2078b07418001411120a7b05898175a00ab109102fa8001c0bde054502e88024c1cbe00350363838741cc205eb001281a640baa) (ReplayFast.packedGroup 1 0x860baa0005055082224110a0b8702ef8350c002208b503da8224c0042089504d98060c0bb6))))
def a15 : List (Nat × Nat) := [(16,0x1560a484b825811808003f41f20e106b03281820b8056028013c09c04c023811608604201fc0e205e02c015c0aa04d024811008404001a80c005a02200c8048014008), (18,0xf904582000f0071), (23,0x3fc1f20b804c822c0f0071), (26,0x1f20c005c022c0f0071), (42,0x3e41b00b804c022c0f0071), (62,0x5201fe0d0064022c0b0057024811c088008), (65,0xa403fc1a80d0064022c0e205802b8154092008), (73,0x3e417009804581e00e2048), (89,0x1f20d606883201820b804c022c0fe07102c0154092040), (189,0x148064028813c09c04302100b00500278124088004), (202,0xa403841ac0d1064022c0b0055), (206,0xa483e41ac0d0064026011607803881600aa041), (212,0x1a80d0064022c0e204c), (215,0x148070832015808b03601600aa04d01e00d4060014), (218,0x29010006403041700ac04581c40d805802a8134080019), (222,0xa483e41900b904c022c0e2055)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2102e880614006a05ed00cb8002402ea01470097803e4004a02cb02fb819440cc205d5034d81a641856109102fa8001c0bde0545070e81a9c0d46004d028180d4409ca05df0033826e40f7e0437046b805ac02e205d9034a8388400d206e1059381acc12ca096f0713803d4060e04108034c179c0cea0fe70408820540d3606990360817a412fa012d011e807e404060f9500a24019e0bda05d5034d81a640ba20c2b022281104136205e88026c0004020a001502f0800bc004205d100c2800d40bda01970004805d402b2012f001280b2c0bee067502ea81a6c0d320c2b0848817d4000e05ef02a283f9c1022081503608131c09960d8f00b6806e40362016303df825c4103a044502f4825f40bf6012d011c807e40406093b0568400d6004a001502f080b2c0bee002f02e8819440002002100c2817540d3606990615842440bea000702f7815141c3a07af021e813840bd607bf02818067c086e04330265800640bce001d0082827ea002b00010010800bc0ba2018502ea81a6c0d320c2b0848817d4000e05ef02a281af40d4a06bb035481b1c06e6035d02eb8177c0cbe0211078d80134170e0d8100298350c001e0c73063a831b40bd205ed0708822c200030021001781744030a05d5034d81a641856002502c6842440bea000702f7815141c3a05e503758108c000205f701658178400d206c701ae80da400ce09b7044d82dbc0a0605df02ee8179c0ce2014a8000c001c0bde05e5021181bac0042002f02e8806140baa069b034c830ac212205f5035e81aec006a05ed000081b1c06e6035d01b48019c11360b6f06bb8175c0bbe05dd02f3817a416f2001504458324401da0b8706c082d4c0c3e08388000c00d40bda000702f781794084606eb0010800bc0ba201850848817d40a8a0e1d035e81a6c0d3206bb02ea817840ca2007f02f580644006e0147000081a8406c209ab01ea8177c01260b8707f08029c0d6606d1043183f7c117e05d88053c001c0bde069b02ea81aec0d3206bd0010800bc0ba205ed02f081944030a007f02f580644006e036102ef8024c170e0fe101b681774028e00f903308108c1856109102fa815140166046302088029c142e00f502f4817641c760e2104b8402ce0bda000702f7842440bea06a7035181a6c0d32070b0183828ec12de098904b84029e000e05ef07f0803e40bc206610848817d40c4600db04208285c0c2e0d7302ec4024e002a05d5034d81a6418560121063b8176c1a8a06cb030f837d41072030f042c40006006a05ed0017817440bc206510010806140bca007f02f580644006e0159002981984000e05ef021181bac0baa069b034c830ac212205f502a281af40d4e06bb02eb800041e360b8704ea828a4009605df02ed833d4072a0d4505a7837d40cd60f7703598017200ff002f0848817d4098e00d4801ac001c0bde05e50211842440bea0545070e8063c18710001834d817540d760699035e80004170e0025011c809040bc2000702f781794084606eb0010800bc0ba201850848817d40a8a0e1d00c8800240022014700ac801740d5a06b301eb80f540242003504b8810cc117e0e2702ec400d60d3605d5035d81a640d7a0b8702eb800bc0ba205e103288001c0bde04230010806141856109102fa815141c3a06a70351817a4006a061f02ee83164186a0ce5041c8132c12de0047003ec032c0ed1005d82ea81a6c0d320c2b0003817bc212205f5023482c9c088a103102f440006004a023d012081784000e05ef02f28108c0dd60021001781744030a109102fa81514000206ad043183f7c1fda043102f3817b40bd606170086806440012005580a3821aa000305d702f08001c0bde05e5021181bac0042002f02e880614212205f502a2838740d36069901eb80f540002035702648177c20320503006a803740bda04d702f58005400aa04df051d40156000e05ef0375817540d36069902e8830ac212205f504b882c9c1dc6043303598179c133e00a68000c00040bb900358003817bc0846002f0010842440bea0545070e81a6c06ae04c9080c8140c006704df051940006005e05d100008175c0bc206510003817bc0bca0423037580084030a05d5034d81a641856109102fa815141c3a06a7035183164186a04c702628063c0bd60c1f056e817b418b60fdf049881acc0c2a096e8017c0084004a109102fa8001c0bde0545070e81a6c0d320d4b021280ddc06f60f1b02f08175c0596021102fb8179410a606eb067680f5c07aa05e905a98344a004300250848817d4000e05ef02a2838740d3205d5001a800841a960425004280174005e0f1b027d817740bca05f7010881314201202cb02eb82ba4140a0a4e8010c001c0bde003507aa81b1c1c3a109102fa815141cc205eb02e88024c1cbe00550211810540bda0021001981adc032a012f003e81774120e0a1106b7401f60ba20005066d82224142a05de8019c0084000e05ef002a810540bda04230848817d40a8a05d100498397c0cea003507aa838741cc205eb00d4804140066007d0095400ce0ba20e1d0848817d4000e05ef02a2839840bd60033000280154084601a90010810540bda0093072f800d40d8e012f012d80674111205df050a8281c202e0e8a8019c024c1c3a109102fa8001c0bde05450730817ac00aa042300d4804140042041502f6817441cbe069902e781aec0ece003507aa800940b9a06ab035f81774070604c90199814040fd6071907a3813940bbe0c2506f08005400fe0f2d008a804bc031a019d063e824ac112a0b3f01578213c05b100218003817bc00aa04150211842440bea054502e88024c1cbe0675034c8173c1c3a0e6102f581aec0ece00350363800940d7a06bf02fb80b2c140a05d90059806a419de0105030d806d4029a086b023582264004205dd01c18284c0992033307a881b340a020c23019c80e620043018d0099804d4025e01050848817d4000e05ef0502817640cba05ed02e883d540d8e054502f18174c0b9a06bd035581a940d360699035d81aa40041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x350012800540bc202cb02fb80004005e00210003817bc212205f5070e826e40f2a006781a88139400ce05de8034c179c002a05e10017800840ba201850000800d40bda01970004804bc0cea05d5034d81a641856000702f781af40d4a06bb03548041400d20005000181774170e036d06a18175c0422012c8034c00040bce0105000a81784005e) (ReplayFast.packedGroup 0 0x136003205dd002682a741ae6051302858176419460a170254839e200ff))))
def a16 : List (Nat × Nat) := [(0,0xf904581e00e2048), (10,0xf9060822c0f0071), (16,0xf905c022c0f0071), (23,0xf904c822c0f0071), (25,0x7f83e41ee0d6067031c10c046), (26,0x1f20d806b822c0f0071), (38,0x5002000ff07e83e41ea0e407083701b00d006683001680b0057828811607c03c01c40aa04101c00b8040019), (42,0x11907e83841ba06c028013408800c), (46,0x14e08003fc1b00d0050022c0e206e02b8140032007), (51,0x3fc1f20f7070837c1ac0b904c022c092041), (52,0x3e41b00cc04581e00e2055), (62,0xb404c01d00b004101c00d405a0240100064028008), (63,0x1f20d806a822c0f0071)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6270318820ec04920041075c40086212205f50003817bc000205f30363800540dae0f9b0173837940bca067506e58096c0a9a069907eb8352c1c3a06a30354817540dce043304f283ba4201e046b032e833bc0492024b0203811ec058a042b01ef812fc0bee03bf053540056000e05ef0363842440bea054d02ea81a6c0d32000102f983f5c1a9605d106158175c0cbe020f005f836040096024f000a81adc0d9a06db074582a741b6605db02f38350407b60d7d02358280c049202c505c0811040bed0015800a8001c0bde06c7034c800040be60fd706a5842440bea069b00108179c0dce074306d980f4c17e90021800a800040be60fd702eb836040baa069b034c8001c0bde0d4b02e8830ac017e065f01078012c026200530848817d41bca06c7035d81af4170e067107418372c0dd60413082581d0c0bda02c501e8800440bee0de1008f831b2002b000102f983f5c0bae0d8102ea81a6c0d32000702f78352c0ba20c2b005f8197c041e004b0127804c402b6109102fa837940d8e054d035d81af4170e09e502f3819c41d060e8b06e581bac2096102d0162817dc13ba002e8000c001c0bde109102fa81af40d360699035d817540a8a000107eb82e1c1a9605d10615800540bca06eb0211800840bc206c704f280b9c1dda05e702eb819c41d06020f005f836040096104b00ad8093c058a0e8b02fb840b41fda002f802e817b20043000702f7800540bca04230375817540d360699000083f5c1a9605d1061581aec0d7a0b870848817d40a8a0e1d0330819440042020f02eb81a8407aa002f035981b440d960fdf0431817640bb605e7021b833bc0c36061d0338840ec132d002f800a817941c3a000702f78108c0dd6000100108083c0bae06a101ea826ac05ce0289014181a641fae0d4b02e8802ec0ca202d3033081a6c0baa06bb035e82e1c212205f502a28173c00ce004d03b3800bc0bda0011001b8048401f201890077803c41c2e018100bf817dc02c2064f022282b2c0f7e05dd021980e2406da0b2e8017c019c009a001502f283874000e05ef021181bac0002002101078175c0d4203d504d580a0c0d320fd706a5817440ca202d30330817540d360c2b035d81af4170e109102fa815140d4e06a305ec80f14079a066b030f800bc0f7e043702198179c15ba103b037f832ac12dd002f83358001c0bde043d021f800ba009b001502f28001c0bde04230375800040042020f02eb826ac05120283034c83f5c1a9605d1005d8194405a6069b02ea81aec0d7a0b870848817d40a8a0f150218826e40b6a067102e28020c0bda0bd901e282a6c0099008382e880044006e0401003fc062413650067800a81794000e05ef021181bac0002002101078175c135602e7014480a0c0d320fd706a581744017606510330817540d360c2b035d81af4170e109102fa817ac1372006702f6800440242001f007c806241c2e017f0034c11140bed00678003817bc002a05e502f581a6c0dd60bdd0338842440bea042304dc810c40002002101078175c135602830169817540d760699035e83f5c170e054505ec80f14079a0a9b021f801360c3e002f82fb8368c0e79002183308001c0bde001502f28108c0dd60699000083f5c1a9605d1034d817540d7606bd05c3842440bea0545001081e6c1862019900d0817b40bd60bd90218826e40c3e0467054d810ec087e06ad02fb841ac16fd0021801081a64000e05ef000083f5c1a9605d1005d8194405a60661000a81794084606eb02ea81a6c185606bb035e82e1c212205f502a2838741d0e10ad000f800640bbe001102f6813ac0a0a035d01b080d5c0bae0ce500b4817ac024a043103ae400860d32000702f7800041fae0d4b02e8802ec0ca202d30330800540bca06eb0848817d401f2024d001080b9c01de00f1003c830641fa2024b0501819c41d9500218029803e40d32000702f7800041fae0d4b02e8802ec0ca202d30330800540bca04230375817540d360c2b035d81af4170e109102fa81a9c0bae0d8d06a78428c145200f102ef833d40bb60c1906ca82d3c0d6604b507ef837440ce205e6800ac17540d3606990003817bc00020fd706a581744185606bb035e82e1c212205f502a281a940d5206750106806ac1a86001500108198405a60651005d800bc009a105f009681bac0b7e011106d9804140bd6043102638119c07d606b302cc8007417ce024d072183c141a01004d82e8802ec0ca205d5034d81a64185606bb035e83f5c170e0e1d0097804c41d0e10ad000f800640bbe00110307817b4214604eb001ac0d840a09002f834c8001c0bde000107eb8352c0ba20021032880b4c0356020d033a817540d360c2b035d81af4170e109102fa816cc0b56109906e98177c025e10ac8010c00540002020d034c8001c0bde0fd706a5817440d3605d5035d81af4170e109102fa815140bc206c704f28179c004a0135012d800841d16001100078183c0bda05df045880d740bd20d2d043e40096000e05ef036381aa40d3606a502ea81aec0d3206bd07eb82e1c1a860d4b02e8806ac041a06750615842440bea105f009681bac020a0b6e8010c1784212205f5000a8001c0bde09e502f383a0c0d8e0001034c83f5c1a9605d100d5808340cea05d5034d830ac025e025b07458284c0bba08ff083b817ac0c62079903ab81b8420ba05e8800ac00040d32000702f783f5c1a9605d100d5808340cea05d5034d830ac0d7606bd05c3842440bea05450211813e4082a041d06e9817b40bd6012f012d8004411fe05dd000481784120e073f0745806a200130651005d831c20003000702f781a6c0d3205d5001280084005e05d1061580004002a05e10165817dc00120423070881054083a05ed02f5806f4032a00828004c0094002a05e10165817dc005e05d10328800040cea002100c2842440bea000702f7815141c3a069b034c81754006a05ed00cb8002401f20159003f817ac00d206e7021983f7c0f7e09710359811140bd2097d03c58176c00ce05030264813140099) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x102f981b1c002a06d707cd80b9c1bca05e5033a8372c04b60299034c83f5c1a9605d10017817dc058a08770125842740bbd002f82f0800840bce0e830848817d4000e05ef0000817cc0d8e0015036b83e6c05ce0de502f2819d41b96025b009781aa40d3606a502ea81aec0d3206bd07eb82e1c1a86054d06a581744185608f302ef842b4001e) (ReplayFast.packedGroup 0 0xbe0bde))))
def a17 : List (Nat × Nat) := [(0,0x3e4116071), (4,0x320130079034015c0a00490208064010007), (10,0x6082a0116071), (16,0x668304116071), (18,0x52018208b03c81c409a049), (23,0x7e830411607103701b00c0040), (26,0x8003e41ec0f4074036016e0a9), (52,0xe106f822c0fc05f), (63,0x8c83580ec05e02b815408c016)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x109102fa803e400a600f108518353c14520c1902ef8176c02e60f128026c00840d32000702f7800040be60fd706a581744005e065102f2806ac0629004180108175c005e0015034c8001c0bde000102f983f5c1a9605d1005d8194405a6069b02ea81aec0d7a0b870107801040bee0bb702ed82e440bbe0c2b0025817b40cc2109102fa82f640456004d02a4833fc1ba2105a8026c00040be6069b02ea81aec0d3206bd07eb82e1c000e05ef06a5817441856002f0328802ec009605ed05ec80134008205f701158187c08260021000a8175c041e0b9102ef80b4c176e0661070e8119c0f7e06ad0359822640876005d0618806ac11de0b7e802ec00040be6002102eb8083c002a06990003817bc1fae0d4b02e8800bc017606510169819840baa069b061581aec0d7a0b87000f805a413ee015b06ca40136008205f7011581a6c0baa06bb034c81af4000205f307eb82e1c0c3e002102eb800bc002a000702f78352c0ba200bb032880b4c041e0bb702ed830ac009605ed0330842440bea06a50354810c4086605eb02f38068410e6001f02ee8183c2146024f062f8092c17820d0507c440106000205f3034d817540d760699035e83f5c170e000702f78352c0ba20c2b0017819440176004b02f6800840bae020f000a80b4c0cc2109102fa814f40082004d0218817ac03420873000f805a4062a05dd03078182c01e20bd904ee8428c1832024f03598317c210a024b07c4839ea009b000702f7810f4212205f5029e800840d32000102f983f5c1a9605d100178194415c20a9b03df80c54034605ea8020c001c0bde109102fa814f40bce0433057082a6c1e910021834c8001c0bde000102f983f5c1a9605d10017802ec0ca202d30330817540d360c2b035d81af4170e109102fa800840d6606b7036881b5c0d9606d902ec8176c19de0d7d030e80104048e0c0f05d3809340bee061b00258179c0bda043d04b040106004206d9036b81adc0d6606990003817bc000205f307eb8352c0ba2002f005d8194405a606610848817d40d36066b0338819d4170205e706d9817940866093d05ec83bac0bda0037007c8050c0bee0025829e82032004306990003817bc000205f307eb8352c0ba2002f005d8194405a606610848817d40baa0021001281bac1d1200410335819c4208a05e902f383b2c1ae60a9d06d9803e4076e05d90239803bc028607f10069817dc1dce05dc8020c00940d42000702f781bac004206990000817cc1fae0d4b02e8800bc017606510169819840baa069b061581aec0d7a0b87070e817340d560041010680134009605ed020982f6415fa079d030f8017404b2025d0424803bc01e20ce300a18191c183205f707e8810f402a60151033e8193c109601d2802ec1a6c0baa06bb034c81af4000205f307eb82e1c000e05ef001281bac1a9605d10615800bc0ca200bb00268012c0bda0bd9030f8387408260041035082bf4004202d30330842440bea005d06a0808d4047e007900778057402ae0802802ec00941c3a000702f7800040be6069b02ea81aec0d3206bd07eb82e1c1a9605d10615800bc0ca200bb00268012c0bda04130375801040d420afd05ec8008405a60661002e808ec1fa210590033c306401e1005d834d817540d760699035e800040be60fd705c38001c0bde002503758352c0ba20c2b0017819440176004d0025817b417b2061f070e80104041a06a1020981e7412220afd01078008405a606610848817d4048e05490765830c4215a05df049f81bfc00ba015d04018054c02a2013f021f8223415b9005d8012800040be60041010681a84000e05ef0375838740d3605d5035d81a640d7a0fd705c38352c0ba20c2b0017819440176004d0025817b41222020f0010830c4215a05df049f81bfc003e00130848817d40a920413059580f2c05a6066100788050c1c960c1902fb8177409e20a3d01aa832c2009b000702f7800940dd60021034c800040be60fd706a581744005e00bb032880b4c0cc205d5034d830ac0d7606bd05c3842440bea06a70351803e4049a00ef00788050c00f20c1902fb83f44048e0ecb0725838640bba061f04208186c1bad00418003817bc004a06eb001081a64000205f307eb8352c0ba2002f005d8194405a6066100208013401f2024d00788092c18320fd08026c0084000205f30026830c4212205f50003817bc1d9605490020800940dd6069907eb8352c0ba2002f005d8194405a6066102ea81a6c185606bb035e82e1c009610ad000f817b40bbe060b06e78092c04b2029d0424803bc01e2014301478186c183205f70554812c41c75004d80208001c0bde0025074481bac004206990000817cc1fae0d4b02e8800bc017606510169819840baa069b061581aec0d7a0b870848817d4179a02590126803bc01e20143060c817dc1fa2053d0025817b417b20ae1030f810c408660ba702f58179c0342061b06e68143c1c75004b80cc8228a0083000702f7800941d1206eb001081a64000205f307eb8352c0ba2002f005d8194405a606610848817d419de0d41003c8086c01de0d29007c80964052e05dd0443817ac086200410680801ec1a8e0e3e8020c42440bea000702f780a5c000205f3001780b4c0d320fd706a581744110e05eb0218803e4207a015d06a081bac017606510330817540d360c2b035d81af4170e0549011b840cc186207bf02fb8007c207e028f044c821fc002606110401830840bda013d05b08055417b10025801081a64000e05ef0000817cc1fae0d4b02e8800bc017606510169819840baa069b061581aec0d7a0b870848817d40bca06750106806ac1b960009009b804bc0532025b02f6803bc01e20143074380a34051e0087060c817dc0bba053d055483ddc15460d2b012540086000205f3001780b4c0cc20fd70003817bc0d8e0021017383e6c0bce05e5033883a0c004a104f012d81bbc0485002f8000817cc1fae000702f781a640bc20015017381b5c005e106706a383522005f05e100108179c1d06109102fa8001c005d) (ReplayFast.packedGroup 2 0xae0c76066b0338819d40bce0d7306a0836cc0bca05d9052f824f4076a0bd90775817740ece05ed00b482754006e00ef02ef8014c052a00d3002481df4005608ac8020c001c0bde004d002e81bac0081005d8000817cc004205d70107800540d32000702f783f5c1a9605d10017802ec0ca202d30330817540d360c2b035d81af4170e))
def a18 : List (Nat × Nat) := [(16,0x2a4116071), (18,0x3fc1fa0e106e033c140060), (21,0xfd070830015009c04c024811608604202000f2071034014408203801800a4040019006002000e004), (23,0x22c0e2040), (32,0x22c0e2050), (37,0x11804c01e40ae0380100064010007), (51,0xa0030017e08002080e0060020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x225050f81ef411b606cf02eb838a4046609688018c177400620cca8049c00041f9e05f102a78387413fa036101ab8175c0bba002d80168332a010f062f034c817f41a9605d1004680044010e05ec8046c18cc0c5e08bc8043c1a640bfa0d4b02e88179c000205f1076583b740a9e0e1d0007800340bbe04eb0041827f40a06036101ab8305c0bae05dd06728268a010705d102f08179c000205f1076583b7401a202c30377828740bc605d3035e81a8c0d8206bb035481afc0baa0c3101328229411420821040d8208c102e08250409817e41472080f040f82894185e02a704c28089407b90079801f80014055a0297007f81784009a00070319818bc000205f1037783f9c10220815050e8178c0ba606bd034d81a640d8206bb035f817540be60fcf061880b3c170e0d4b02e88007c0096000d0307817b417b2041303328179c1d960d8b076e80994114a0883006880a441042068d0411820940bf2080f003c817dc145a08a1051282884103a02a700c3817ea00f306690314818d4000205f103778387415be054103cf8176c0d660063847a801b2007f0005015680a5c01fe05e100268001c0c5206330317800040be206ef070e81af40d360699035d81754007e0fcf061880b3c170e0d4b0856817441d0e001f0025800340c1e001302f682f640826066903328179c1d960d8b076e80994114a0ce500688018c00f205f702a081e7c15c206b304c2801ee143e02a0803cc0994059e028d014881a3401a205e302e9817340d560da3006c828b411420a2102eb8288c0f49006382ef817841832000102f8838740baa054f027580d5c069a034b02828133c00c605f700718176c1ca2048f05234018e0bbe000102f8838740baa0adf021e82d0c0bb607f70299400fe0bc2000102f8838740be60423001f8368c1ee205f701b082b7c0bbe00db02ed400fe0bc2000102f8817cc0a9e006302ec80344084600050080803f4009a06ef070e8175c007e06cf02ed8036c01c605df02fb833ac1aba0357070c817440bba06650013840bc1b15003f82eb817640be605e1031a818b4000205f1070e81af40d360699035d81754143e04bd025d826441b220e3702ee82e1c06ae05df006d800fc08220ea907144018e000205f1070e8321c0daa05e70332817a41c32095702fb8038c0bb5000582f0801340c6a0633000281f4a009b000102f8832cc009a05f300158175a000b000102f883874000a05d9036a82434000205f102ec81b540bc20633076e8179c1ee60665070c817dc05860fc507e3400160bc200070319818bc0c5a000102f881bbc1c3a0b63006881f1c0be60cad060d80b0c084605f7056f838640bb60665006d8179c1b1605df0643833ac1aba04e302e880d8406ae050302eb81774182e0cdb000280644176605ed025d801060d660fec8003c18cc000205f1070e803e4000e02e702f08013400820da302fb82b7c1c3205db03328036c0bce0ecb02ef83b740bea0b6302f983cbc06c20d5c8020c001c009a02e702f0803e40c6a06330000817c41c3a07d302fa82bfc008205d9050b81772009b000102f881b641a6205d1017381784017600bd02f983cbc1ee10041800380b9c01f206350000817c40dde0e1d02a483b2c0cca0e1902fb839940be60f2f048d4001e00c602b50316800040be206ef070e8175c000e05e105fd81b1c0db60551025d801040bb60eb9024e812840bee05e90334819940cce05e7076583b34190e05f505d8817741202006b01c58177c009a08c5044c807440f76041302f640136000205f102a88387404e2027b013e817cc11660369027e40106000205f10003817841d4205d102a881b6c0d8e0e1d05fd8175c00ea0053031a818bc0d7a069b034c81aec0baa004107e7802fc170e0d81002780134004e05dd048080c9c00ba02330464801ae071e0b98802ec0c9c000205f102f483864093e05f7007482322009b004102eb8014c000e05e1031a800040be20ea102e8802fc1b72020900ff81a6c0baa06bb034c81af41f9e0b870377838740aa206db025d81b1c17f600750154817641d6e0ecd0241817d40cca0fbd02f483864093a049f02fb8232405821075061183f0a0083000102f88001c0bc20ea102e881b6c1c3a0bfb02eb801d400a60629031781bbc0be60423075e8061406ba036902ef81774007209a10766819941cfa05e902fb81274005f049f06694001e0bae00530317800040be206ef0003817cc0846002f036d83af406ba036901d180e9c00d605de8017c175c000e05f300158108c000205f102a78023401f20635031981bbc1c3a002f0020817d40fa602c302fb82b7c1c3205db03328036c0bce0d8b02ef83b7419d607e502718174406ae050302ee8305c0093000504d1401060be6002b0211800040be2054f004c803e40c6606ef070e82bfc1d9605d90332817a41c320bd90598817dc0bda05db00758285c0bba00850678813240ba2035702818177c188e089e8017c175c000e05f30015803e40c66000102f881bbc1c3a002f02fa83b2c0cca05e9070c82cc40bee07fb02ed400be0bae000702f9800ac08460053007c818d40c66000102f881f1c1c2605d902ee81b5420920d3102e8400ae0002069907ba802dc1a9605d08003c175c01f206350319818bc0c5a000102f881a641f9e0cc906a581744000e05f5016783ff400560fcb05b183b320057000102f88175c000e05f5034c83f3c1a9605d1007c818cc059e0ffd034d817540d7606bd05c3801d40552063503778387417f606c702a881d0c0976002103328179c1d9a0d8b02408034404ca0fc1015040086000205f102f483864093a049f02fb8176c002b00e304644001e0d3605d5035d81a640d7a000107e782e1c0be20cc9003a803e40c520635031981bbc1c3a05490765819940bd20e190598817dc0bb602c7001d81fec01c609670036400060b9e06bd034d81a640d7605d50848817d4000e05ef0000817cc1fae0b8706a5817441856002f033080b4c0ca200bb00108175c002a020f0020818b40055) (ReplayFast.packedGroup 2 0x8782f0817dc058600790211800040be2054f001f80014055a0101007f803f4009a0007031a818cc0dde0e1d035e81a6c0d3206c1035d817540cd2066503338179c1d960d8b064383b7401a2008705c38029c044a0a1f004c8236c0d6606af0049811a4191203d68053c1784000205f1076a83b42013305df0000817c40a9e06ef070e81a6c0d32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc5b061d838c400da05eb02eb800e4098605df01ab83162007b05f70000817c40a9e0635031783874044a021f03de8236c160a05d705918176c0052004f0465800f41fc5) (ReplayFast.packedGroup 0 0x938249838dc0bb6))))
def a19 : List (Nat × Nat) := [(0,0x116071), (2,0x5001c20c9060022c0fa051), (3,0x1190708324116051), (10,0x12e05701fc0dc04101800bc052007), (16,0x12e077838411604e02080c0052007), (21,0x1f20e10458104072029), (22,0x13405a01f40aa03c01c00d4052005), (23,0x25c0f1077833c15c07f01b80bc05200e), (24,0x13405a022c0fa05501e00e005a005), (30,0xbf04a01fc0f9070833c11608003e81b40ae05101f00e005a005), (31,0x3841920c004581f40a203f), (32,0x3fc1f20e106b8324162060), (36,0x2680b403e81d00aa03801a80b4052019), (38,0xe1064822c082039), (46,0x25c0ef07082fc11604e01800bc052007), (49,0x25c10007f83c41d00d005802b809e03e01800bc04c00e), (53,0x30417e03f), (60,0x3e01c20c9060022c0fa051), (61,0x17c08003f01e20e806802c010007d03a017007802d), (65,0x2f8118070830013008b03f81f40f205502600e003c008), (67,0x7f03841920c004581f40a204f), (70,0x46013005502880e0032016), (73,0x4b823010007c83c41de0ed07403601a00cf064830015c0ad051026011607803801b80ae04d01f00e006002000c8038010005), (83,0x4b01f20c906002b011608003e81b0040005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb870002817941b9205f10333838640bee066d0765817d40bce06350319818bc0bc20edd005f8332401f202ad000f8003401050045834c80004002605f307e78352c0ba2069b02ea81aec0d7a0b870002817941b9205f10333838640bee066d0765833a40bea05e902f3819cc0c5206350319818bc0dde0e1d035281aa400c203ef022b81164086a045102158321c07c603e702ec81234093a049f024980fdc07e603f502ed801140bc200bf06648038c01f200ff00368183c19290045870e800040be20c8702ec817cc0bea05eb013280b040bca0dc9034d81a640baa06db025d8287c0e86047905fa828d4013209e703e180112013305f302fa817ac04ca05cf034d81a640baa036501ac8134c171a08fa8022c17640bea0e1d0000817c40db60a1f02ed817440d3605d5035d81a640d7a0fcf05c380b0413ce02a1015480aac121205df002283e0c0ff1004581d781ffc00d60cc70022801b200c3069900008004c0be60fcf06a5817440d52069b0352800140bca05d5035d81af4170e0d4302f8819b41d9605f50333838640bee02c106e4817a40bce06350319818bc0dde06a301ee83d2408fe040b02ec817b420a2026f0008811540886017f00c580aec031200bf0025824240db60cc900618177c1d3210968009c00140bca066d0000817c40dde0061020e8004c1e9100618059800040be2000502f28199c1c3205f7033683b2c0bea009b02f080b0c1c3a05e702a78321c0bb20673031a818cc0dde06bd035181a6c0d3206bb03548175400c208e3023380f740ba206b30240802fc013204bc8030c0014000205f10377817940cce00bb0828838640bee066d0765817d4013605e10161838740bce054f06438176401a206350319818bc0c5a06990217817ac08a600bd06938339c1f22105702eb803bc005200fd0080820b400c20031016e8000c143e036f035780ba2017b00bb02f6802cc013605e1070e80004000a05e503368179c0be2054f0643817640cce0e1902fb83b2c0bea0635031981744033e00bf007c800dc016e00bd07b88175a017f05e10161803440f8e0da507bc402ee0166000102f8800140bca0667070c817dc0cda0ecb02fa8026c0bc202c3070e8179c0a9e0c8702ec803440bd20673031981bbc0d7a069b034c81aec0baa0e530458812740d6605db025d8287c0fe60099871b803fc1daa009905c3402ce000205f10002817940cce0e1902fb819b41d9605f5004d8178405860e1d02f38153c190e05d90068817a40ce606350319818bc0d7a069b034c81aec0baa0fcf061883324170e0d4b00778174401f202ad000f8012c001a05ed0041810ec082a05eb0053c10bc0f7d009b870e80004000a05e503368179c0be2054f0643817640cce0e1902fb83b2c0bea05e9033981bbc0d7a06a5034d81a640d7606a902ea81b1c0db6074304df8287c0bd60f49021a8004c0f7608b10221817b41fba008707e780b0404ca0b8706a58350c0ba20bf5000880dcc136609e706424021e000205f1036d81bbc0d8e0743034d81a64000e0ebd01b982fd20027000502f28199c000205f103778105408a210508003c00040be206db03778109406ee0ebc8002c18cc0c5a000102f881bbc1c3a0007000280b9c0db6055107508175c097605d10009817cc08460ebd00c280da40bba0087075f823340bda0bd903328179c1d960d8b07668321c0bea026b05d94021e000a001302f9800040be206ef036d8108c1d7a035d02ef83a840ba2018501738175c0aa20e1d05fd8001c0c520635035e81a6c0d3206bb02ea82e1c1b02106d00468362c0cca0e7d02f482f640bee049d024f817b40bb60fdd0073801b400f3009b05804004e00020e1d02f88001417f606ef02a881b6c0976070d07508174405ce05d703638001c0c66062f035e81a6c0d3206bb02ea83f3c017e0b870025817b417b204130334819940cce0c6704ee8275c0bce0d8b0775817dc08f203db0046842b4003a0b2305ea8004c0bbe0ce50256828d406a6003d81c5832da000b00070319818bc000205f1037781af40d360699035d817540bc2004d0002817d41d96066505ec817b4007a05f307e782e1c1a96004b02e8400f6000205f10002817d41d96066502f4819b40cde05490377838740d320423001e81acc0d5e046903ab823ac07ae0b37001fc0f8411b5003d8211800040be2000502fa83b2c0cca0e1902fb817840dde0e1d02f482cc40bb600e305ec817b40a92004d0003818cc0c5e06bd034d81a640d7605d50698812f4097605d103868124c08ee0a350260800f4170e004b004c838dc0a06009b01a881374119e05de801ec00140bea000102f881bbc1c3a0549025d811dc097a070d02ea83b2c0cca05e90249828d409820d3102e88108c17b205ed02f080134000e0633031783f3c18b60e370281817ac1c620717038a810c418aa0c588002c1784009a00070314818d40c5a000102f881bbc1c3a06bd034d81a640d7605d50002803f401fe0101001f801e40a9e003d056f838640bb6066903328199c0bce0ecb06c58321c1dba00d10043834c4143e08f502e8801b4011a060f05c3836441da2003101b68175a010f04230000817c40a9e06ef070e81acc0d5e0863048e823ac1db603db0023c124411b5003d803c8108c000a00ff007e81784009a00070314818d40c66062f0000817c40dde05cf035e81a6c0d3206bb02ea817dc0586008702f482f640bda003d05c38352c0ba2004b0008802341b160099035981abc0db206d5069182e7c0bae05d905de8011c106d009982f4800040be2054f02f0818a40c6a06ef070e812f40976095707cc800841c6e05db02eb82a5c206d00938000817c41c3a022106fe83122007b000102f881bbc010e0bd902f6817a40bc205f70161801e4007e0005015c803f401f6004d03198024c0bb2003d00534024e00020fcf02f881bbc010e0bd902f6817a400f2042302a7800fc000a00ff02f080134000e0629031a818cc0c5e0e1d02ea8321c0daa05e70698812f40976095702e883e640125) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6a9034d81a94000a05e502ea81aec0d7a0b8706a1817c40cda0ecb02fa8199c1c3205f70160837240bd205e70339818a40c5e06ef070e810bc086a05eb01328018417f606c7036d815440f76049d024f822c40976044302ed817b40902026f00088270c161609eb00218081c1fc50061834c80004002605f307e78352c0ba2069b02ea81aec0d7a) (ReplayFast.packedGroup 0 0x11834c80004002605f307e78352c0ba2))))
def a20 : List (Nat × Nat) := [(2,0x708324116051), (3,0x1f20e10608264116078), (8,0xe106e8360116051), (9,0x7c8384116051), (30,0xf306b83041700b705a82bc12c036), (31,0x8003c41d80e806f833c18e070), (34,0x708364116051), (35,0x4001fe0f107603a01ce070), (60,0x12f05b01fc0ec03801b80bc02c007), (67,0x3e41c20d80640304116078), (73,0x2000d004581f40da04d), (83,0x4001c20de06c035419a060), (95,0x140060022c0fe07d01800b4040019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf905c3801d4163a035702ee402ee0bc2000d02f9817d40166000102f88153c1c3a0995036c8175c00560ecb0351811ec0d5206ef021980f7c022606b30643817640cb6069904e083f7c10c60a37020a813140bda0c5d0029802de01a608d28059c19540ca20cdd02e84023e0072000302f083874000205f10006817cc0a9e0c8702ec8196c0dde06bd034d81a640d8205d501618023c0c6e06550328827040ba205eb06938109419ce0363066e8335c1eba0f1b068d813f409f605d704fe82264089609e90357813a409b600290393801841736095d0056c236c013704cf004cc12341c59008f82f08000c05860e1d0000817c4001a05f302a78321c0bb200d1032d800140dde069902ea8023c1a4e042501b183e440c2a0d1b07db803ba011f05e1000180b0c1c3a000102f8800340be6054f06438176401a2065b037781744017e00f9007d803f4020202ad001d8175c0056007501a880d5c0bba0a57001382684177a102f034883b2c0bd60d8b07c3810740bca050301058305c1fc602a6803ac1784001a05f3001d8175c00560039000183874000205f102a78321c0bb2065b03778175413fa05ed00298346c09fa08c1035981b3c09d204db00308176c11b600e30591826bc00db08990032c070c08d100618000817c40baa0ece802bc11c414690053870881074006e05ea801dc1744000205f102f98153c1c3a05cf035e81a6c0d3206bb036c81ef417fe036107b8827f41c22041d02f6817ac0ece071d001b802dc1e9500398001817841c3a000102f8800340be6054f0643817640cb60005037781af40d360699035d8175415be0e1900308176c01a2006501618188c046200e302e881944017e0c2d007f8185400da0b87067a800ec152e05d702ef81ef4180e0361023c8290c0a5e08de8001c17841c3a000102f8800340be6054f0643817640cb60005037781af40d360699035d817540bee0adf070c8176c0c4600610032817440ca20003036c823d4007205df048f803fc10060a970027c1854170d00398000817c4001a05f3000181ef408e205f702ea811e4147e06ef06038290c0bc20e1d02a78321c00c2006502e88194415be05db02ec8196c0b9e06bd034d80d841ee207ef0606827f41d920e110389817ac0bda05dd038e802b419b600f9048f81f4c072e034c8001c1784001a0e1d0000817c40be6054f0643817dc00c2006502e8819441c320adf02ed8188c0bb2065b000281af40d360699035d817540bae002b000181204003a05df0027818541bee00388027c00040be20e19070e82b7c0bb6062302ec80014145608470038826440bb900398002817841c3a000102f8800340be6054f0643817640bee0adf02ed838640c4600610032817440bae001d02ef8000c08e205d5023c828fc08f6002b0328803440cb60a1d02f18174c0d7a069b034c81b040d7606bf030a8186c0c320b870410800e40fa60cad01cb8038401ae08230412817e4101e081f051c8204c102e081b00298013c1342005702ee801d400e1005382e8800040be20e19070e817cc0a9e0c8702ec81bbc0d36005300388020c0bd60d8b021782f7c0bca05ed008b8269a00e3000102f8817cc0a9e0e1d06cf80d5c0bd607e504fe83844006e05ec802bc176c0c4605f702f981b040d7e00570013801c40bba023301ab814d41d920073814f814220073061b02eb800040be205f7070c8387415be05db0311817cc0a9e06ef007d803fc009e09a1002b8177400e2007306cf80d5c0466039703f2814cc0846045107a4400760ca2065b006d800e4123e00fb007f8200c0eea09d08001c1784001a05f302eb800ac1c3a000102f88153c190e00610032817440ca205d900688386415be05db03118196c0dde06bd034d81a640d7605d5046d8126c00060615030d82e1c1ace003b02f58020c003a05df054b803fc123d001d82f980d5c0039008382eb81774004e09a10047840ba003b000102f881bbc1bf605f3070e81fbc0fca06fb0211835a20007000102f883874001a05f302a78236c092e04910377812ec0d5e06b302f0800ac190e00610032817440ca205d900688386415be05db03118196c000a069905158200c123e0cad02ef827041db605eb00cf80074006e00030672817b400ef035704fe40196000205f1070e82b7c0bb60e1902ec8196c0be6054f037781a6c0d320d2703628109419ce0ceb030a8175c0bbe0029006d8274400ca007706c8825a4044a0c4a8030c00040be20e1d056f8176c1c3205e10006817cc0a9e0c8702ec8196c0dde06a30354817d41d960995023d810cc1556061b035981b6407be05d70089800ac00c205d10212833741e66065505d08345a00c305f302eb800ac000205f1070e8153c11b6049b02fa83b2c0c360e19056f8176c0c460005037781af40d360699035d817540ca20a93002282e1c1e6a002902368274c0a420e8d028e401160c36065b04228175c0bb605f3070e800ec152e0a7d02ef8177409c6004381ab81eaa001b05e10002800040be206ef070e81af40d46069b034c81aec0d5205d507e783324170e0d4b02e8830ac0ca2000d057f815241d960995023d810cc1cc605d9030d81b640d9e08db01ef8175c0bb6003b030e8386c14fa0bd304018084c0bba07b305b2817940bee03b70009c12441479000d82f081a6400020fcf06a5817440ca205d5034d830ac0d7606bd05c3817c419920c31000283874143a05e302e981b040d7e05f5076e80b3c0f8e065b0068803e401fe015d01568007c0c16060f000682f4c1006061904108208c104a05f904078004404ca008302fb82b7c1c32054102ed82a2c103e0a3904098205c103601b3015080a94044a067f053f8236a002300050000817c40dde05eb06c58404a000b000102f881bbc0d7a06a3034d81a640d7606a902ea818bc0c6606350002817940ce6066d03338179c1d9605e9070c817d40bee001302f983f3c170e0d4b02e88011400220c6701ee817841dba00bf0664803e4009605ed0729810ec095e07be8008c01140021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5cf035181a6c0d3206a902ea8023c0bea0ecb04ca811ec086606d901ef8175c0226002b0059801d4084a0363066e8021409f60e6101668313c017b04c5051b401d60bc2000d02f98023c0bea00b30001800040be2054f070e826540d9e05db007181b640bae002b0643817641d96061b032d800140d7a069b034c81aec0baa00bb01668348416b6) (ReplayFast.packedGroup 1 0x7583628339c1f2205d70714800a413a200fb03e98348419ba05f48015c000c000205f10006817cc0a9e05e1000281bbc1c3a))))
def a21 : List (Nat × Nat) := [(1,0x1c20cd060022c0fc008), (2,0x384116051), (6,0xe10668300116079), (8,0x5041c20cd04581600a804c018008002e007), (9,0x3fc1fa0fb07883bc1c80a2), (14,0xc005702a00fa05002080dc05e02d014806401c008), (21,0x1c20cd06002dc116008), (28,0x1fe0e10668300116008), (29,0x11807082dc15209804581e0082020), (33,0x8003f41f20f607402dc16a078), (34,0x10007f83f415c0a804581e00dc050026810407002d0100038010007), (39,0x51027813808604200b401a006), (41,0x11807c83841b2098045815c070020), (43,0x3c81e20ed073039019a0a2), (48,0xf2076839819a08b), (50,0x10007083781b00d005001fc0be057), (54,0x8003841b00d005001fc0be057), (56,0x2300ff07082dc16a09804581e0070020), (57,0x7e03ec1e40ea06d02e80fa05b), (58,0x3f81f20f1070834019a0c005b026411607f02080f806e0300168080010005), (59,0x8003e41d00e106b82dc16a078), (65,0x2d015008b03e81540780380168098032008), (76,0x3dc1ea0f1077839019e0a2), (77,0x7c83dc1ea0f1077833c16a0a2), (86,0x4001f20f707a83c41d80e806782d4144070), (89,0x3f41f20e1066822c082021), (91,0x11906002f408203e01c00c005a020), (93,0x70833418009804581f00c003e), (94,0x7e83e41ea0d40640314108044)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x102f88387415be05db02eb81b641f2e008f035481a6c0d4a05e5034c8350c001a05d10377817841c2a000302f38002c007200cb02fa8247c0bbe003b01b0804bc181a00c68065c17cc000205f1037781b641c3a072f02f28002c000a05d5057f82eb40bb204d7030d83c3c100a00c7865e817aa0167000102f88175c0db20e1d03d18125c093606ef039783e5c1c32008f035481a6c0d4a05e5034c8350c0bc20e1500018179c0016000507f382044102a06c102ea830c4007200a302fa82bfc175a05d903428186c0ffa080500a9804ac02520689003a4028e0bc2000102f883324059e0d9a801cc00040be205d7036c838740f460497024d83864011e06a9034d81a940bca069906a180044000605e702f08002c000a013700ae829441c6900118000817c40dde05e102eb81b641c2a000302f38002c000a0e1d035e81a940d360699035d81aa40baa0e8902f2800440be60fcf061883324170e0d430047800e40bb20aff02fa80b3c014605f7070c83e5c0f46049b024b8366c1006013700ae829420147000302f3800040be205d7036c83a240d3605d5035d81a640d7a001102f983f3c170e008f001c838740bb20aff07b9817d4044605e106d380b3c0d5206a502f28350c19920c310006817440dde0e150005800141cb200f9009b80ab41c0e004b0743804ac197a020700fe817b418d205eb07f18102c054e02a301348099c0f7202e102ee4023e000205f107058187c0c3a054102f48176c093a0e50801cc000c0bce061b02f08196c0d52069b0352800040be205d7036c83a240bca069902ea81aec0d7a001102f983f3c170e0d430664830c4001a05d103778385400160005070e82f4c108208030402817d400960e170095832f4137a072d02f6817dc18d205eb02378102c175a04910014c0fa4179d00118000817c40bae06d90744800340ba206ef02f083854000605e70005800140d7a069b034c81aec0baa054f000883f3c18620b870705800e40bb2065b030d800a41082036104848177a007306a9034d81a940bca069902ea81aec0d7a000107e782e1c1a8605f102eb81b640a9e0e0b02f083324186207bd05ff81c34000605e7000281bbc1fce0811040a838740d820aff048a817d4059e0039032b83e5c0bb605f707cc81274092a0e09072c828d402ba0e0703428054c040e007580fe83e52007305d702f0800041c3a05f1057f817d41b4e02cf03de8120c0d52069b0352817940d3205d5035d81af41f9e0b8706a181b640a9e0e0b0664830c40dde0e1500018179c0016000506cd804dc055a08030703804ac050e002b80a080a82005306a9034d81a940bca069902ea81aec0d7a000107e782e1c1a8605f102eb81b640a9e0e0b02f083324186207bd05ff81c340dde0e1500018179c00160005070e8196c0c36080505e98200c197a05f5070b817ac08ee04c702fb8107400470a3f028240046000205f102eb81b6417fe07bd02a783a240bca000d02e881bbc0bc20e1500018179c00160005070e8173c0b9a06bd035581a940d360699035d81aa40baa001107b883844082a041d02f6817ac0ece071d008283d2c00a600f900978051c02560cd907968350c0d1e0f2b070c838241f8e0b8702fb8176c058600eb074b8185c0bea00f504188210415fe047d0345818840bb2021505dd8031c003f00cf042640046000205f102a78175c0db20e89037781d0c001a05d102f081a9c0d46069b034c81aec0d7e018501b080db40626030d02ef8177408c60411032b838bc001f05e502eb800340ba2000102f881bbc0bc206d9070a8000c0bce000b000281af40d360699035d817540c360a1704018382c170e0107058a40036000205f1037781b1419cd000b8000817c40d7a069b034c81aec0baa0c3305e2830ac0bae05e502e881b641a6100038000817c40d7a069b034c81aec0baa000d02f98000c18660bc506158175c0bca05d1036c80dec16a9000382f083874000205f10006817cc0a9e0c8702ec8196c0dde06990001800e4005605df0005818dc0ca200b302e8817d41a4e0ce7006880b0c0bae0e290014830520017000302f0800ac0bbe00df001c83874000205f10006817cc0a9e0c8702ec8196c0dde06bd034d81a640d7605d5003a817440146008f0692803e401fe010300088007c01860b8705a88003c04f6027d066a8008c0bda0e110005813f40a0605eb019b8130c1c0a0381035981ef417fe006107cc80084092a09688061c03f40bb200d1032d80014000205f10377838740c2a0fb7050f83642003f001100158177c0bc2007502e88028c000600df070e800040be2000d02f98153c190e05d9004783494057200f90161800e40dde06bd034d81a640d7605d502eb81b6417fe0a1f07cc8007c001e0b87073a83b541ee1001f8000817c40be605d703de811e40db20bff02e88028c1c3a054f0643817640d3205d5000f8008c1c220ec7000583dc40d5a05eb01b6810bc0bba07bf0548822640e0a09f300308242c0bd9001180158177c0bc2007502e88028c000600df070e800040be2000d02f98153c190e05d900478349401fe00f90161800e40dde06bd034d81a640d7605d504058043c0bda05eb020a8242c002205d7036c81ef417fe0f71050f801841f320493024a83b540bd205db05c38188c152d00118006817cc0bc2007502e8800ac0bbe00a300018037c1c3a000102f88153c190e05d900478349401f2080b02f681054021e05eb0081803f401a2065b037781af40d360699035d81754004e07f507658362c1f9a05e5030a80694170e0011066a4009e0bbe05f3070e81af40d360699035d817540052002705c38177416a204d1005dc13b40a05008f80158177c0bc2007502e88028c000600df001c83874000205f10006817cc0a9e0c8702ec8196c000a06bd034d81a640d7605d502fa802ec1d96099501668186c0db200f102eb838a401f60b5b04e8800a4170d0075800181784005605df006f800e41c3a000102f8800340be6054f0643817640cb606ef034c801d41a4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19f00cb83dc40bd605ed00c280d8406da090b02ef8177401660c57048a817640cb6000e8059c00040be206d902f081754099a04c7051a817d4092a0e5905c98176a007305e502eb800340ba2000102f881b641c3a05cf035e81a6c0d320e1903d181244092e0e030059817cc00720e1100cb83dc40bda0361021e8138412be0404801cc02cc0be6) (ReplayFast.packedGroup 0 0x32e001a05d1070e817541c22))))
def a22 : List (Nat × Nat) := [(1,0x70833418008b), (5,0x384116009), (6,0x7082a413208b), (7,0x4001c20c8060022c07c03801a80c005a028), (8,0xe10600280116028), (15,0x16902d010407a03a016807802400a), (17,0x2000ff07c83d01d40e807203601700a2), (19,0x26c10006c035c1aa0b604581e007c03801680a404a019), (20,0x3f41e60ea07303841b00d706a8310144054), (21,0x2f80fc04001f40e806c026811407800d), (28,0x3fc1c20c8060022c050007), (58,0xd8a0da03c81c80d20640278134096049), (71,0x3841900c0058022c01e007), (81,0xa0030015208b03e81e4060020), (89,0x3e41ea0f207783a81aa0c0054822c0fe06e01c00dc01c007), (93,0x8003e41e80e806c035c0f0077), (97,0x28210007082b011607d02080a4040005), (99,0x14806a0320116058026812408c008), (101,0x4001f20f107783a81c20d006403001600a904581fc0f0070037016409204101f00a001c007)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x19706ef001c8175c0db205f305ff83e640f7a070d02a7817840bee0da300478032c0bc9
def a23 : List (Nat × Nat) := [(101,0x1e20e106403001160780380164050007)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  exact h24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2137 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2137 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2137 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 2, outRef (192+i.val) < 2137 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 194) : outRef (i) < 2137 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_2 : i < 128
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := routePg1 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases hp2_3 : i < 192
    · have h := routePg2 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 194 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 194 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 194 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 194 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 194 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 194 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 194 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 194 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 194 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 194 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 194 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 194 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 194 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 194 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 194 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 194 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 194 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 194 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 194 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 194 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 194 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 194 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 194 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 194 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 194 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 194 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 194 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 194 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 194 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 194 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 194 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 194 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 194 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 25, newAt (2112+i.val) < 194 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2137) : newAt (i) < 194 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
  · by_cases hp17_25 : i < 1600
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
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases hp25_29 : i < 1856
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7560
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7560 < 194 := by omega
    have rr := routeEq (i-7560) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7560+(i-7560) by omega]
    change Replay.Sat f (wantedMask (i-7560))
    rw [ne]
    exact good _
