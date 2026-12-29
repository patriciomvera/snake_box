import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x274c9d0271c26228f4a3c097025b0968a3028b4258095ca24275c121047c9dc276c11d046c119273c9ce046011727243140c5833a0c945d419405c31708656194823a08cc22e08ac653193c64d08a8229089c647191822617545d217b40f903d40f0174c5cf17380ef03b80ed17200ec else 0x1dc47c11f00b402cf476f3ae076b2c7876d1ebcb301e70b1d3a6dcf07315cb318446122830622184c6182905cc472c858d167c59427a05dd17a89e22784e2d38ac4e427f84e514004ef28fdcb011a0469121847112ec4bf12f8bcc27644b92f28bc82f1dcaf2d043750dd83790e70385) else (if page < 3 then 0x4a3927449bd26e465d19546451d947611d7474d1d2460dcac47502a10a6c2970a551d60a511d10a4d1d072fdca94669192050413f04f1cfb73c5ce4735dcc672d08d423708d9400c8913d4889335a0d673d30d7e2240f512248d6635d8f4b4020c8b4018c9e3b04ec02190c893f64eb9 else (if page < 4 then 0x1fb080f1fac8051f9c80449f480c1fa480a4a0c80349f1439741dcb952791c118dc62b18cd4aa19d466e479d3ef741944345d85ac17d45fd17d11a917e85f317e53ec4691d0572dd1be143c511149c51c150d1e3150854147844a412751a174352c2740d2a64a443c70f203cc0f703d1 else 0x333935832ed653332535757e963f5878b6f4a80b6e2e4929f2db0b8f2e395f82db4b912e41603747dd177421cf673a5ccc72e891f248892f24a492754314d24ee089b22753ad22653ab4ea5540227d3b622693b552a089c52993aa4ec1d0f5458853544c873513c87051314fa204c7ed))) else (if page < 7 then (if page < 6 then 0x3e514dc58d563158cd4df58c14643c20f663dd14b53d94f6d3dbcf645d04f7052c4f6e74453fe3b6545b3b5cee03ba14593b9cee6515dd267481d097401cf773a9cde7335cbb37a4deb37ecdf337b562a5868cf7366cdb04f14d9936a0dac4f10d9859e0daa4f013bb58153bd5954c0b else 0x67a860162bd8ae67a19e762b512b44e1123450912544c15d0451912744d15d244f15d65bf114744a570644d95d444f95d85bf914457757025ec1d3b7431cbe40dd03540d154659f554559edd0b3fe0ff73fcd51a546151b5958fd13f896425c69d3974c5d197429cce72f0f8b3e80f98) else (if page < 8 then 0x2ee0bb42eccbb22edcbb66b7cbb06b059232968a556484a596b799202961adc647dadb6b189f927e09f763349fc63309f66b1d8ca27e9ac46325ac3654070c1c3470e1c7471620ac82a2091a0a68259e519f9910643867c19eda0c19e190d6431a07642c608180c60262cd8b11814604 else (if page < 9 then 0x3f11a3568f1afb68d0fc168e5af768c9b646bd8fc268edafa68cda3a6be5b6068ddaf53cf4f2e3ddcf756865ae6684da186b94e793a10e7a39fcef167d19f86d519f66d49b5134a0d3d34d19c86c41ae16b80c4d3138c6131659a966acbea6c3cbe82f99b0c6c2d95a2b04ace2b18bba else 0x70ad3884e653904f31314657123948e924148f92b66f352af6ed5bb46ecd1f364b91f864b1bd247c592b64a9bce47d59296f2dbca63551b563498d16eedbb669f50d3433d14d454114e455514f6d19a676cd5b376de1b3369adb383ff4ffc4085b1f69390236955b246da1b676c74fa3)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x6c09beb56b15ae56b5a86554da715539c1269cdc155549a707111c1171515075419528696da576969c397149c3753b14f0690da496909be869194ed6901be56915be469214ee6905be7691dc406f99a4470d1be370cd484523d4855229a20688d431509d41c509145e67f9a0251859fb else 0x6e09c4971f9b80726dca05c7d7305cd1b6c5ccdb6b6db5c3a6dc5c3e71d9b6f72656ec5ba57095c45c245c39c8e72016695a096855a1db3c7061c1a5a116866ced68a6d09c1b5a21b3e705dc7b6d01c19723d6616cad6606ca9b2d6cb1c836bfdafe6c11bed6c05bea6c01be96bf5bec) else (if page < 13 then 0x61818636ea58656eb1c6871a5c6b7255bae71a98686ec1c6c7259bb171b5c97729184d612184761198456e8985361558565ffd7fd5fedc5c6059b9f72417c85f25c587231b835eb57a45e817a35e857be6e31c855f05b8d727dca25ce974a5d3174e6df5b7b5d2d74d6df1b7e7119752 else (if page < 14 then 0x2dd0b732dc8b6b2da8b692da0b632d70b592d58b4e2ca8b282c90b1a2c20aef292ca4827bc9eb207481b20587f81fdc7f61fd47f41fcc7f21fc47ef1fa87e81f7c7d41f3c7ce1eec7b41e907861e107831e0477e1de87781ddc7761dd47741db87691d8c75f19845e217845e06161ba8 else 0x4bd52f14bb12e74b992e047f916b45a516641d105c3c2cf023968e503418cf43094c0d2a1ca7e29a95b62651328264856855d85654c98562112c4474aad2944a4d2924a1913f44dd13144b512a446d0fd43dd0f43d80f533b44ece3904e3d3608ba62e90b8b2e28b802de4b772dd8b75))) else (if page < 17 then (if page < 16 then 0x1d507461d2489812d04b217604b05400fe422808753f788664f8495424f04ce13144b60fd454c14f452f12bc55214f052e14b0216084821013444c112cc4b103580d403443f8098c23608b4214084420f04880fa03cc0d5034c0d00ab01530111d73758556255814634ff536f4be52f6 else 0x670d96266819ca641d905640d9a2628d8a16495911643d906641190263c58cf62d18b262918a2628187739153f65c64e442f8d2d52f892d44b4d640293560427b89f146b95fb27c15f75c6d64357f13f44b453f353ed2d053e53d549d52734ced3a64e952672f68bd8381cc873584943) else (if page < 18 then 0x6bb1bdb6badbda6f65bc86f1dc74722dc7d71e9c7571b9bf870b5c2c7145c1e6f89be16f79c10703dbdf6c45b126d5db8e6d1daf46bcdb1c6c6daf06cc9b316bc5b1a6a11a3068bda4d68a5a6368b1a5666959a16e4da726971a4a64d1b486a15a8365a596765959b566b99a6674d9cb else (if page < 19 then 0x362c39a5e5057655e8fed4360e7b1cf83e753084855e144d05d9c9000e5d4863d657804bf12e24e4502556d0f28160096f5e0579825e8dab4338708490050b1c8592f2b411405ba16eb049949112007144e35394378539b37e8c4f0e7cb9e20044206d69c2f7269b156c5dbfc7219ae9 else 0x368cd2b42a8f925e3470f3a08011268178b0eb16ba2ff8eea5b4897c3a8d0263fbd11168f88c8236c4f80d08f9628213a425808bb48d52560ecc0015b415cc5ae03365454f861954c56678835e5e9cb255578de623b0644309c6e23410ede107041960256f05ba8f7d56d52465ea071c))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x10a8428109c424055c016005c01500500132ef04d413584580b242c0068019c0664198065819a067c195069019b0168065016405f155c881261088a215873b3f58fd453d94f54cc933457355ce75b9d6d75a9d677595d64758dd60757dd5c36155a80d842c50c658415b948c1655cae9 else 0x50a8d100b48f8a57219984bbc7a9082481a1dec62c09e19b81ef817358346f9645d8e161f8cfb367856d1efd371062484350c861e220098548f10d04e9c6f7642987b1ee0ec65e688d260d434d317c6263cd559a55ec3590d803b4294c6775cb163e25ec97925d497225c497025b8010) else (if page < 23 then 0x321538e0e50ebe5630de34dfd6f839e0d24246847c35c96f219981063854d7840b426f09150322c254b439b824752697ab63c147728b0b0b1d9d8c209907651c0994461e53a339f8d6f33800cc3a4d40e487188309403b936315cb552cc1035b0dde13985130d413956240cc21ed9495 else (if page < 24 then 0x1d315a50c799510b7c2e73708e105af0b2d5e0cb8334352eb4ba48fa48f530c4b797f90a6861a165d0bc62092df5e9861c4cc41d90a64c0a0ef475560fca2b06484f443155a76d2d02f4774dc747f048242d11cc2de980847793292c401dd3ab4ddc29f487464c4ac72b2123f03ec2a3 else 0x508942b2e1820a493c4df114cf4f12f158a55f52472ce8916139d6ca4e880f7525c5206110eb12ae177607719b660d0c51525862534a8d315e589c0084c6f346e0ac563bcec763892a452251e9354839b2e7d53d5ad08a81c8836248d811362ad8783b3001c13b1795243d95216d88cf))) else (if page < 27 then (if page < 26 then 0xa3d4561ce431524cd0c45665018442cea52115d5e48dc17756583800e356f304a02a269ed0c022cc62451cd79b5bb59263638e8351c052464e15c756f863023687515649253072559131a81ac16787a802dc38f16703910d1148d070c9142e757930e88ebd54883a60ed46100ed8253 else 0x24b918d23a17b81c1046500e14723038b395aac59063982e86abd3805b908364acc1506ab543f6a55aac6aa898041591624581aa8472188609c80b96b643820e4d220487921d0f04d7d3330cc336bd39711b12e122bd60927105ef5e2979e51551093d68e870a0559053dc1a91d00741) else (if page < 28 then 0x2eb88fc5b1122b1a7426949e46bc5bdcd3230f47291ba82850a10df841a10a2562d5c55b14298562158d00dc02849dd04e4df8c4113a540a62796ce4bcc215376c8506074d3b34bd8be221c6e63874a06630ced22a682566a950a906dc1565f5510d0bbc09736510a62c149b86a65840 else (if page < 29 then 0x47b0f5c251424e58a027746bc5c021341bf0c115ec07109b640e484f2598fcf185425562304134420ac20aac62e502c8fd64e46b446f01800a9d6a818e028952f10d25b5521961d09b32c886ba13f522748e0eed57a85094e58110321018c52018e7374d22514a53c2169d2293ab00d8 else 0x36f5a3f12acb993a216cd36f8b374e3c9ff0519a03350c738337d474560d67632e83844f5d5824f692dc5a9d68151bcb971bf99001a7d03841c40a7024c14a28d831a51d4dbc0c743223795a9d3d5482e637d4bd1b10b980a8031b166463920b56d45b3cb9b086c1c608916a914a96c6)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x2fd8bf741cc8cd18306e91b6524823406fd02c53e014146dd1ad514a4f6d5591c8c1242d948cc0a34c205570e6b68ad9df0918dc44f5948e316d61c062c2381cc42481ad873235386b91c0cd6d5c0009b69e40da59c8f9b6af991d6d858dc63f0946245555754c4d1934b8d441c68705 else 0x5bd18e52ba072e2878a1728658de16f52bf6fc5a6507415c402c12543c9432b0b754160cf94e2443c2ee260865c3374290303d278122c10e07045871c4d5642add6c9280048446cc61b10b484c27cd04601bcd0c3378d6b22f8a54550d2226a6987a06ec26a1b78c0438ec1ff151c54e) else (if page < 33 then 0x621cbb150814e648b4e8f2b24a0214f995b5ad40762fcc21e336d22c51e0d300414d2151c436b34883bc4df58716360e282f14a3a4f7cccf66a96374524a47411d3305cbc7970dfc8c0489978718d45af5b1da825add6d91c7c73725580265ac918700cc17600c895c456415f008589b else (if page < 34 then 0x3ebc174428c86f05e81812ac110e28349123aa423222fcc525df155b190c33f02995ab65609311c781485e5d71d2ff462f16747b336359011e7d6222d9d4995dd424c4e8422323a9483563c4c628588b8028cfa25dbcd375015a9e1be06c65d794b66d396ad21f5b3d5a95aa35b097aa else 0x5d7d76a5d988f85e1890d0e8423922f4c9335d168e5a35aae22b176e602958744487685e083df5d881b85d7001e08c14a3234cc755ca0aa52dc035855f94d813f988904580a22ab153e0e2c9d61bad43b23e411424386ff3cb539355086fb05357451bf18c645c99404e198855a61199))) else (if page < 37 then (if page < 36 then 0x788e0a081aa06777e56b60c3177b5a30ec80f094ab4148271077c1d65e897615ce175d1d0c7245e3d789570cf68079875b56602d40b555ee32e03705e640ad43ac3ce2b54d9d3bf01071ccd79d5e717705afd6d12cd42a60a18f613a995c6246577a24c05a8367c7f00c7c0bf1f98734 else 0x80ce0c58006086802209a77320287ba9db47d8de317f65e7e7b9de8c7cf9f36777204c7fba0c781e604682ea0bf81edfb8824e0a5797ddda82860ab7c25ddb7fc5fcf82d5e1b82e60497969e55809a04d75f5e417901e3f830e0c1828dd877765e4b831a0c0828a0b6822a0b27a0df6b) else (if page < 38 then 0x84661bd83ea04e7bb1de576d5e827ba1ff38351fa381add9f7c7600d786a0737d15e817b69dc47972085785dfd37949e507b01dff75fdd9c79dde0a77ca0927c6deb47d79dbd8279e247f91fef821e0d68161ea97f69ec477f1e4777ddeaf82a6050818603681b605681b20838221db9 else (if page < 39 then 0x8e063678de23ab8d7a3e78e0a3898efe3ea8f2e30889ce3308c8e32a8bca31d8c6a30788a62288bb62f8894624b898a24f8ab231c8afe2838a2627b8a523288a2e2ec89fe33287fe1da863e1d4853210c86de13e87661518632205849614d849a0e9883a0fd849e1cd860a1cc861e159 else 0x90923768df63708eb63da8f523fe8f0a3848f463f68d8a35b8d8e3718d1e352900e34f8f964228ff6339900a4178e563c48d4e4158eba34b8ec23ff8cd63e98fa236b))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x115830e58058904c9e803ca51c21a1fd3d3c94d50889a4e19748450de536961c0698714015338d7324c172e211f49468c883210d200e858846060132c820820c7244950659c0f00780e021985b03023 else (if page < 2 then 0x1f96f039283182c1cc6b109831957488a44415c089624420f00216724a9e9e91017048274b613053040ac2623c3402f568811dc3a07e11599041518f209560f91b7128c28d21126aaa540d5f1ffa05a4 else 0x4785a0d46046036024ee175ab7520a218215ac2a0acd50b88747402014143e400646b7004b3959de4884e15417334ad11d600c00619d191587c7e4aa405987224da81dd8bd795ea16328030ec964a9b2)) else (if page < 4 then 0x190746284a5b45f1d90f851264d40a6a0b506d3a0a2b8358dc3b4ea480ba7916c7a8b0268db1ec6e7d09920ca91e469519eb4b9862c57765e3f428ef7bd5c1c6590f475491231e085184e31795f2b852 else (if page < 5 then 0x924623965c39a1b9fccc300b429cdaab81e072af649e24551732e79a2a9a5024c8acbc33cc20fca4680395495996cbb2a2436200b0b4a128a071c8f53cd0e0444b04a347ccc5609cd450445401d4965a else 0x578d96a34e3b25e0e4f92918da6)))
  (v >>> (10*(i%64))) &&& 1023
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x9093596074195a3d4b14ae97b4ba5d2e96972d2b62a7a57ac296efa5d2e974b0052d640e2acca05317889412114e0ec44a80842e1a5f1b9f488018b3d1726b03259523f422a946a6 else 0x199fc369270d2db6c72bbe594fe3cc459a35a5b82974b3c52db54b4a80ceaffa0cf98abc7d30d6e65012fa974ba524d3a51303029623a5a7a9661863f08e644c8485504a59de974b) else (if page < 3 then 0xa5d2e97248d3a2974ba5989e5365103daae4a5b05345ea5a41b9199ad2c6d2024c4e294ba5d2cc74ba5b8dbc5da2a08141aa59a4163aa5d2e974ba5d2c5c18562cd8d4b6e93cb015 else (if page < 4 then 0xa5d2e974ba5d2d4f4ba5d2e214b878c6966c682e1d74ba5baa9614a5cee7b4b6252e974ba5d2e96ec714d2974b103b55d4ba3d2e965b91885373895a143e17061ee114b1ec883d37 else 0xa5d0c654ba5bc2974ba5d2deb4ba58e6974ba5b5e974ba5a06847ca5bda02c96427c90e9a5afd574b2652d28bb9652e5b05a5d2e96667c4382d4ba5b46966da5d2ce252a5d2d1f4b))) else (if page < 7 then (if page < 6 then 0xa5d2e9643a5a1d114b6a52e9674a5d2e974b3f52df6e658d22974b3514e974ba584e96986152e96cea5966383ea593a974ba5c769703a5d2c614ba5d2e974ba5b66974ba58be9727 else 0xa5d2e974ba5d2e974ba5d2e974ba5a02974ba5d2e974b5b52e96f3a5d004e400cd2e971fa5d2e9608a5d2e968e69d2e974ba5cbd4b4b2852e974ba5bf697171235a974b3b41e974b) else (if page < 8 then 0x2152e974ba5d2d234ba5d2e96df84d2e974b67d2e974b6c3969638a5d2e96e7a5cba974ba5a81154ba5d2e974ba5d2e96b5a58ae974ba5d2e0d4b0ed2e968da5d2e964ba5d2e9670 else (if page < 9 then 0x6952e965ca352e974ba5d26970aa5d2e974b44d2e974b92d2e974ba5d2cde6ea59cc394ba5d2e96269d0d0594ba5a1a96f7a5d2ca94ba5d12974ba5ad2960d8952e974b02812974b else 0x9cd2e974ba599e554ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e973c8dc01983ca5a86974b1452e974ba5d2d1926a5d2e7f4ba5d2e96728c52e974b)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xa5d2e974ba5d2e96ee5252e974ba5d2e974b984ce974ba591a974ba5d2e974ba5d2e968ba59a2974ba5ca2974ba5d2c8b4b16d2e974ba5d2e964aa5ca6974ba5d2e974ba5d2c834b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b) else (if page < 13 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else (if page < 14 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b))) else (if page < 17 then (if page < 16 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b) else (if page < 18 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else (if page < 19 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b) else (if page < 23 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else (if page < 24 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b))) else (if page < 27 then (if page < 26 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b) else (if page < 28 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else (if page < 29 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b) else (if page < 33 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else (if page < 34 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b))) else (if page < 37 then (if page < 36 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b) else (if page < 38 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else (if page < 39 then 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b else 0x2974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974b))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1520690148097480e4052025d202901380969c06e027003d380dc05e027ce037017809f7017809c00f4e029013801f380a404e007a701b80a404f9c06e029013ee029013801ef014809c00fb80bc052027a905280a404b4a03501280169405a025002d280d405a025ca03501680975016809400b4a0290128017280a404a005a501a80a404b9406a029012ea0290128016d014809400ba80b40520258c016007002000c80580280088c026007002000c80580280088c02600b0038010006402c0088c02600b003801000640280089902c806402b3203900c805e6403201700ad900c805c02b3209700c805ec815c0320179702b805c00f2e03700b801eb80dc02e007dc03e017003cb815c0320179701b806402f5c06e01900bcb806402e007ae01900b801f700c805c00f5c03e01900bee01f00c805fe01900b801e6412a01900ad902a806402b2a05501a80565406a015002d501a805400ba807402a0059502a806402b2a03500c8056a80d40320159500c805400b54032015002ea01900a8016a8074032015e806402a005,0xc610c320c040bd60ba70b780b4a0b1d0aee0ac00a910a630a360a0909dc09ad097e094f092008f208c5089608680839080b07de07b10784072006bc065805f405c5059605670539050a04dc04ad047e0450042303f403c503970368033a030d02df02b202860257022901fa01cb019d01700141011200e400b50087005a002c0000) else (0x3c80e4052019b902080e4033e408203900cdc8104072029f204101c80a6080e4052019b903c80e406bc80d40520198203901a80a7901b80a40330407203700cc101c80dc053c80dc06a019e406e035014c101c80dc06b3709acdc2533708ccd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b7e037019809e6a1299a8466680b401e00e006a0320120052680b403a00f00700350190052680b403a00f00700350120052d40ea035012f501a809402bd407a03500af501a80cc04be80d4066025e603701a80cfb01b80d40672e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d5e03f017809e5a1199601b007803001680a804800c9602b007803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cda02d0128036b405a02b006ed01680ac01b5a03d01680aeb405a02b012da02b0128036ac07602d015eb01780b4057d80bc05a02b948467c81a40720299401a007003001480980480089402a007003001480980480089402a00d003001480980480089402a00d003801800a404c0089402a00d003801800a4048008,0xfb20f840f550f270ef80eca0e9c0e6d0e400e120de50db70d890d5c0d2f0d010ceb0cd50cbf0c5b0bf70b930b2f0acb0a670a3a0a240a0e09aa094608e208b308850857082907fc07ce07a1073d06d90675061105ad057e0568050404a0043c03d803aa037b034d031e02ef02c2029302650238022201f40190012c00c800640000)) else (if page < 3 then (0x3240d2059024e481a40a2049c902c8144093a40b2051024e481a4092045d2059024811748144092045c9034812408f92059024811f48164092047c9028812408fa40a2049023e9024811c08b4708bd902b812408f8e057023801eb813c08e007c7024811c00f9c092047003e3815c092047ae049023801f1c09e049023cf024811c00f5c09e049023d1424b4508ae48314092045b205502481172813408a005c5024811400b54092045002d0426f4109ad0425f41096d042534108cd0010004101f00f007003001050018008002080f807003001050018008002080f007003001060810407e03dfe03f017807efc0fe03f01bff01f80dc03f7e03f01b80bff80fc06e02ffe03f01d80dff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02f8203f01d80be080fc076037c105e810407b7a03d01a80b6f40fa04101efd02080f405b7a04101e80d7e810407a0358203d01a8076080f406a02dfa04101e80ee080f4076035,0xb5e0b2f0b000ad10aa30a740a460a1809e909ba098c095d092f090108eb08bd088e08600831080307d407a607770749071b070506ef06c0069206640635060705f105db05c505af05990583051f04bb0457042803fa03cb039d036e0340031202e402b60288025a022c01fe01d001a101720143011500e600b8008a005c002e0000) else (if page < 4 then (0x3c8164092019f206102c806708164092019f205902a8066c8154092019c205902a8067081640aa049d902c815c033640ae04900ce102c815c033840b2057024d902b8154033640ae055024e102c815c0ab570a0d5c233840be05902bd581ac07602f01600ae0520235581ac07602f01600ae05200b5581ac07602c015c0a404600b5581ac07602f01600ae04600b6b81dc0be057ee05f02b805ef815c08e017ee05f02b811fb817c0ae053aa8507081740b2055aa03500e805c02c01540a4044aa03500e805c02c0154088014ea0550228057a81740aa015ba0550228057a81740aa045ea0550298056a814c08a015ba0550298057a81740aa053ba05502981169e141a784669c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c09e047007e781bc09e047de04f023803ef813c08e00fde05f027811e980cc03601700a004d0250032980cc03601700a004d02200336817409a045a58516d813c09a04ba48507a4192069024ec83240b2049a401a00b00500248118088008a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008a403200d00580280124088008,0xeaa0e7c0e4e0e200df20dc40d960d680d390d0b0cdd0caf0c810c530c250c0f0bf90bcb0b670b030a9f0a3b0a0c09de09b009820954093e091008ac0848081a07ec07be079007620734070606d806aa0694067e061a05b6055204ee048a045b042c03fe03d003a2033e02da02ac029602680252022301f40190012c00c800640000) else (0xed03e81b405bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bf40e206d032fd03881b40d70207903881a7c81a4092029e903881a4093c40d2049014f903881a4053e40e2069024e90328124053e40d2065014f10348194053e40e2069032e90338124053e40d2067014f1034819c053e40e2069033d8429b610a4d842836109ad8425f61094d842336004001840bc05c02c01400416007001840bc05c02c01400416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c206102f81770817c0ba059df03f817c09ffc0be04f00fff02f815c03fbe05f02b813ef815c09e01ffe05f02b813ef816c0ae04fdf03f81840bffc0c205f00fef81840be04fc205f027807ff81840be04fdf030817c0af840be05700fff030817c0af840be057027e102f816c09f5d0a2f083740c205dae03700f805d02d015009801cdd03e81840bbf40c205d00eee81840ba055c205d02a8077e81840ba055fa06102e816f640f205900cec8164092019,0xc140be50bb60b880b590b2b0afd0acf0aa10a720a440a1509e709b9098b095d092f090108d308a508770849081b080507ef07d907c307ad07970781071d06b9065505f1058d055e0530050104d304a504760448041a03ec03bd038f03600332030402d502a70279024b021d020701d801740145011700e800ba008c005e002f0000)))) else (if page < 7 then (if page < 6 then (0x17807c02000f20740340160071f20790348167e4102079034fc81e40ea069f903c81dc0d3e40ee07502cf903b81d40d37607b01f80f007703901980ad7607b01f80ee072033015806dee07702b80dfdc0fe07701bfb81fc0ee057fe07702b80dff81dc0ce037fe07703980dfc81dc0ae037f703f81e40effc0f207701bff03c81dc0afe40ee07301bdd428b7407a01f00f007503901900a9ea07502a80d7d40f207502af903a815406be40ea06501afd03c81d406bf40f207502afd03a81cc06be40ea07301af903a81cc0ab710a7dc429b710a0dc426f7109adc425f71096dc42537108cdc010007103701b00d00500185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187882040e20698103881bc0d36e07701f80de06a033013805dde06f02780bfbc0fe06f017f781fc0de04ffe06f02780bff81bc0d602fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067027ff03881bc0cfc40de06b027f883b40e206db603b00f806d035019009802c,0xcf50c910c620c330c040bd50ba70b790b150ab10a820a530a2409f609c8099a096c093d090f08e108b3089d0839080a07db07ad077f0751072306f506c706990683066d06570641062b061505ff05e905d3056f050b04a7044303df03b00381031d02ee02bf029002620234020501d601a80179014b011d00ef00c1009300640000) else (0x6a82d41320959904a821402baa09904a8216d4132095042ea8274132095b504e826412b3a09904a8216020810308106020810388106040e2061020c04102079020c081e40c20418103c81c40830207903881860208103e8106040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718082040fe0418103f81840830104081fc0e30207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe171bf8506fe119bf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03eff03f81bc0bffe07f03b81bff81ec0de05ffe07b03b81befa141be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03a01b00b803cfd03e81b40bbf40ea06d02efd03d81d40bbf40f6075036de81f407c03d81c80d405a01d7d81f40f603bfe07d03d81aff81f40f6073bc85c6f2157bc8526f2141bc84a6f2119bc02000f207603a01a00b0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038,0xcd70ca80c790c4a0c1b0bec0bbd0b8e0b5e0b2e0aff0acf0aa00a710a420a1209e309b409850956092708f808c808990869083a080b07dc07ad077e074f072006f106c206ac06960680061c05b80554052504f604c8049a0484042003bc0358032902fb02cd029f023b020c01de01b0019a0184016e01580142012c00c800640000)) else (if page < 8 then (0x2e41620a9014f482a414a029b90548294053620a905280a7a41520a7014dc82a414e029e905c82a414f520a705280a6e41520a7052f382bc14e087b7057829c04f520a7043809f9c1520a7043db82a414e027e705b82a414f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829ee416a0a9052f2829410a025b5052821404b5a0a504280979415a0a5042da82b414a025b5056829410b520a504280979416a0a9052da82a414a085ad054829404bca0ad0548296b41520a5042da82b41520a5d805c028013209604a0222e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8264033b20a104c8066e413209500cec8284132097b9050826412f4209904b82575c16e09700beb82dc12e087d704f825c10fae09904b805edc13209700beb82dc1320979904b821c02fae09904b821edc132097043db827c1320979f04c825c10faa0b504a80575412a08500ada825410a015d505a825410baa09d04a82175413209500ada826412a015,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c061605c0056a051404be04680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x7c82e4132039f905c82a4133f20c105c8267e41820b9054e082e4152099b905a8264073f20b905a8267e41720b5054dc82d4152099f906082e416b820b905a82a6e416e09901cfc82e416e099f905c82dc153720b70548267041720b704ce082e416e0a9f905c82dc16b720b705a8266e416e0b5054fb02f81700b7059029806dec0be05c02dc14c09601b7b82dc12e037b7059825c06fee0b7059825fdc16e0b3053db82cc14e097bf05b82cc12f7e0b7059829ef01700b50590290128034f405e02e016a0b204a00d3d01700b50590290128034f405e02e016a0a404a00d2d414a09501afa82d414a095f505c82d412bea0bd05a82cef416a0b304af982dc16a0b3bb05b82d41677c0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177782bc15608fef05f82bc157de0af055829efc15e0ab053de02c015a0aa0520230059d80b005682a814808c0167602f01600ad0550230059d80bc05802b414808c0167682b414a08dbd05682ac11bd60af05580afac1760af055f582b415602baf05682ac057d60af05682aeec15e0ad055f402e01600a90530290111d00b805482981480880147402e01600a90530220051d00b805802a41480880147482e4152029,0xe570e280df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a5509ff09d009a109720943091408e508b60860080a07b4075e072f070006d106a206730644061505bf0569051304e404b504860457040103ab035502ff02d002a102720243021401e501b60187013100db0085002f0000) else (0xf306d835c1a7bc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777833c18e04fec06803341940c40460133a01b00d00648318188088d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e9064831c093d20d1064831f2418e0c5024f4832418e0c5d9064831c18ba20c906383175c18e087023f3835c18e087d7067831c08fae0cf063821f9c1ae0cf063e4831c10e047e7064831c10fae0c9063821f9c1ae0c9063e7832418e047cf064831c10fce0cf064831f5c19e0c9063f2835418a085c9062821408bca0c90628217541920c5042f283541920c5d5066832418b0006082f81780b80580282000c105f02f01600a00204001820bc05c02c0140040808304142041808304162041c105c82c40830106082f4083820bd0588106020c105e82c7fc17e0af04fff82fc16e0afff05f82ec15ffe0bf05d82defc1760b7057ff830417e09fff06082fc15ff80c005e82e816809c01e7e030017a0ba0560270079fa0bd05a80f7f417a0b5056de82d415a09dfd06082f407bfa0c105e8277f41820bd056fe830417a0b5fd05e82ec16b7a0bb05a82b7001720b605a02a0130038,0xe100de10d8b0d350cdf0cb00c5a0c040bae0b580b020aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505be0567051004e004b004810451042203f203c3039403650336030702d802a9025301fd01ce019f01700141011200e300b4008500560000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1e20e907382a7c41d20e7064f083781b80d806802800c10007083781b00d00500182000e106e03601a00a003070837c1ba0a1ff06f835c0bffe0df06b827f7c1ae0cf02fff837c1ae0cfff070837c13ffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833ffc1c20df06dfe03801ba0da06602700b9f80dd06d035019809c02e7e83741aa05dfd06e835413bba0d50668277841ba0d504efe83841ba0d5fd07083741b7c20dd06d8357e41b209902cfc8364192059f906c8324133f20e106c8267841b20c904cfc83841b20c9f906c8354133b20d50648167641aa0c904cfc83641aa0c9e106c8354133c20d906a8327e41b20d704cec835c192059d906b8324133f20d906b8327841b20d704cfc83841b20d7e106c835c193b20d706a8267e41b20d706aec835c1aa0c9e106c835c1abbc0d806b834818c09602b7b03781b00d706902580adec0d806b834818c09602b7b03781b00d706302580adee0d7063825fdc1be0d704bfa03701b00d506903100a9e80dc06c03541a409402a7a03601aa0d206202500a9e80dc06c035418809402a6a831412a055f506a831412bea0dd06a8257741aa0c502aea834c18a095,0xdbd0d8e0d5f0d090cb20c5b0c2c0bfd0bce0b9f0b700b410b120ae30ab40a850a560a2709d1097b094c091d08ee08bf089008610832080307d407a507760747071806e906ba068b065c062d05fe05cf05a005710542051304e404b504860457042803f903a3034d02f702a10272024301ed0197014100eb00bc008d005e002f0000) else (0x1fe0f907b82dffc1f20f706bff83e41ee0e7f907b83cc16ffe0f907b83ce020fd07c83d7f01ea0f20720350168074f506a82d40ebfa0f506a81d7f41ea0d505afc83d41aa075f907a835416bf20f507282d7e41ea0e506afe83e41ea0b5fd07c83d41abfa0f907a8397e41ea0f305afe83e41ea0f38003c41dc0e806802c00e10007883b01d00d005801c2020f105881c6020f107681c6020f10778347c41de0e9038c041e20ef076f883bc1da0e9f007783a81cc0ce05701bbbc19e0af037ff83bc15e06fff077833c0dffe0ef06782bffc1de0e7067ff83bc1d60cff107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7037f883bc1ce0aff1077839c19ffe0f1077839fc41de0eb057f883bc1d60cf8083f41e20edfd07682b40dbfa0ed07282b7c41da0ad036f883b41ca0adfd07683ac15be20ed07582b6020f907883a7e41d20c9054f883a41920a9f907883a4153f20f10748327e41d20e5054fc83a41ca0c9f10748394153e20e90728327a41ce0c9054fc83a41ce0c9,0xc650c360c070bd80ba90b7a0b4a0af40ac50a960a670a380a0909da09ab097c094d091e08ef08c00869081207e207b207820753072306f4069e066f0640061105e205b305840555052604f704c80499046a043b040c03dd03ae037f0350032002f102c2029302640235020601d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 13 then (0x2020f90608206020f90708206020f90708306020f90788206020f90788306020f90788386020fd0788386020fd07c8386020fd07c83c6020ff0788306020ff0788386020ff07c8206020ff07c8306020ff07c8386020ff07c83c6020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83dc1be0bf8083fc17e07f8083fc1be07f8083fc1de07f8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07a03b01b80bc03e7e83d41da0ddfd07d83d40fbfa0fb07a82f7f41f60f5076fe83ec1b607bfd07d83ac0f7fe0fd07d836ffc1fa0fb075c001f20f607a03a01b00b88003e41ec0f407403600f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41ea0e903cc041f20f505cc041f20f5074c041f20f703cc041f20f705cc041f20f707ac041fe0f907bff03dc1e40e606b02d80edee0d705b81dffc1ee0b703bff83dc1ae077ff07b835c16fee0f306b82dfe41ee0b703bfc83dc1ae077f907b835c16ff20f707382dfe41ee0e706bff83e41ee077,0xe320e020dd20da20d720d420d120ce20cb20c820c520c220bf20bc20b920b620b320b020ad20aa20a4b09f4099d094608ef08c008900860083007d90782072b06fc06cd069e066f0640061105e205b3055c050504ae0458040103aa037b034b031b02eb02bb028b025b020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 14 then (0x3c41920a90388124053de0c905481bc092029ed06482a40da049014f0832415206102480a77c1920a902f8124053ba0c90548174092029d706482a40ae049014fc831c15207902380a7e41820a903c8104053e20c105481c4082029e106082a40c2041014e4830415204902080a7e416a0a903c80d4053c20b5054818406a029c905a82a4092035014e482cc15204901980a7c415e0a903880bc053f20ab05481e4056029f9064829c0f2049013e4830414e049020809fe41920a503c812404b920c10528124082025f907882640f207100cff83a413207f0348067bc1c2099037818403301064826410204900cff832413207f0248067e419209903c8124033ee0c904c81dc092019f506482640ea04900cf883241320710248067841920990308124033be0c904c817c092019dd06482640ba04900ceb832413205702480675419209902a8124033f20c104c81e4082019d506082640aa04100ce4830413204902080671c1820990238104033f20b704c81e406e019c905b826409203700ce082d413204101a8067e415209903c80a4033ea0a904c81d4052019f105482640e202900cf082a413206101480675c15209902b80a40339e0a904c813c052019cb054826409602900ce482a413204901480671c15209902380a40338a0a904c8114052019c1054826408202900cdb82a41320370148066cc15209901980a4033920a704c812404e019c9052826409202500ce782a412e04f014805fc415209503880a402b9e0a904a813c052015c9054825409202900ac041fc0fc07803801800808083c41c20c1,0x123611ed11a4115b111210c9108010370fee0fa50f5c0f130eca0e810e380def0da60d5d0d140ccb0c820c390bf00ba70b5e0b150acb0a820a3909f009a7095e091508cc0883083a07f107a8075f071606cd0684063b05f205a90560051704ce0485043c03f303aa0361031802cf0286023d01f401ab0162011900d0008700300000) else (0x7c03300f004cf006601c0099c00cc0300133581980560266a03300a804cce0660138099980c80260123e00f0043e0030010f30098043e00600180081980c002601038016c06001b6602d8098036e005a0180069980b402600d38015c0600176602b809802ee00560180059980ac02600b3801500600146602a0098028b405400d0051c00a3030700180047980a3026660130047f0078009f0024c0c1c0060009e6024c0999804c009f001800179804c005ff83e419207f03c8127bc1c20c90378184093f20df06481e40be049f106f83240e205f024f0835c19206102b8127fc1f20c103f81e4083fe0f106081fc0e2041f907883040f2071020ff83a418207f0348107fc1c20c103f8184083fe0d706081fc0ae041f906483040f2049020ef832418205f02481075c1920c102b8124083f20c905b81e4092037c906082dc09204101bfc832416a07902480d7e418a0b503c811406bf20c905981e4092033c906082cc092041019e4830415e04902080bfe41e20a903c81c4053f20ef05481e40de029f107082a40e2061014f7838415206f03080a7c419e0a9038813c0530106482a4102049014fc832415207902480a7dc1920a903b8124053ea0c905481d4092029,0xe170de80db90d8a0d5b0d2c0cfd0cce0cac0c8a0c680c390c0a0bdb0bac0b7d0b4e0b1f0af00ac10a920a630a340a0509e309c1099f097d095b0939091708f508d308b1088f084607fd07b4076b072206d90690064705fe05b5056c052304da0491044803ff03b6036d032402db02920249020001b7016e012500db009200490000)))) else (if page < 17 then (if page < 16 then (0x208084033080740330807c0337c07e01fba01d006fa01d006fa01d00af402a00ddb02ddd80ee7c03f3a01db603bec03ba2051a1010e2021a200dc401b0803740134401f8803e1007f80363c01f3c05e00f9e01f007de01f007cf007801ef007801fe00f003c68036680b401b3403a00db403a00d9a00d002da00d002f401a00592019004c7013801e3805c00f3805c00f1c01e0079c01e007b803c00f1404a0058a015002ca015002c5006801650068016a00d002c3801e1400bc00bc08ddf7e8bcffc0e003f0183e01c00780307003580c0056e006a01800a9c00ce030013bf819807e0267e03300f804c,0x7560735071506f506d406b3069306730654063f062a0615060005ec05d905c405af059c0588057505620551053d052a0517050604f104d004af048f046e044e042f041a03f903d803b80397037703580337031602f502d502b40294027502540233021301f201d201b3019e0189017901610149011a00eb00bc008d005e002f0000) else (0x50823e3c1131e08dcf057823f3c11e087af047821e7c11e087ad04e8236b411a0859d04682171c14e087c704b821e9c12e087c7047821e9c11e08797047821e5c112087c505282171412a085a504a82171411a085a504682165411a08587042f703980cfb81cc0a7ec0ee073ea073019fb03580afd81ac097bc0d602bde06b025ed035812fd81b40d7a40ce027ee069033e502280976819404bb40ca045ea06d032e90328097681a40cbe6073eb035f28197d816c0a77c0b604bbe05b029fb02e816ee816c0977c0ba05be2061028f1028812708144093840a204de2051027e1028813e8813c093ec07602bfc07602be2041018f101880b7880c405f84082021,0x7ff07ea07d507c0079e077c075a0738071606f406d206b0068e066c064a0628060605e405c205a0057e055c053a0518050304e204c104a0047f045e043d041c03fb03da03b90398037703560335031402f302d202b1029c0287027202510230020f01ee01cd01ac018b016a01490128010700e600c500a400840063004200210000)) else (if page < 18 then (0x7b839c14fee0e7063f7839c14fde0e7063f4839c18fea0e5062f6839418bea0ed072f983afcc1cfd60e7f3072f383976c1a60cbdf06d834f741b60d3df06e836fc41c20d1f10688327841a20c9d10668327c41a20cfe1068833f4419e0c9bb05982aef41760abbd05d82cefc17a0bbf106082c7c41620a9c105882a7c41620adc105882b6c415a0a9f105882bf041620afb105782a6c415e0ade1060828784142099c105082678414209da104e82678414209fa104f82677417a09ddd04e82367412a08ddb05ded827f6c13b3e09dd0058028011c08c0446882c744143620a1d1044d8822684113a208db1046d082374411f6208f,0x7a30781075f073d071b06f906d706b50693067e06690654063f062a060805e605c405a20580055e053c051a04f804d604b404920470044e042c040a03e803c603a403820360033e031c02fa02d802b6029402720250022e020c01ea01c801a60184016f015a0145013000e700d200bd00a80093007e00690054003f002a00150000) else (if page < 19 then (0x14e06701c40bc050027811805ff00a804001e40ec06802c00e00600290130022000ff07c83a01ae0c905c01e23006102b80dc05201900a4001c20de06803241400990305f01f808003e81e40d806102a80f3fc1e20c105f02e0140040fd05c02d41640a404a00d35c1920b70548280132018a403200d005802b814009e0490045801c008003081780b80589602b00d803501800b405400c8003e41ec0d806a830416a078d0058028011c088006c001fe0f9074035c17009903c5801c006102f016c0b00500268082500a803c81240700300148098011fe0d806b834818c09602b5e01f008003c81a00b005702080de000f907403541920b805a81e33010c0840266602b80e206f0278133fc1e20de068033c18c08e0275f81fc0e004001d80e206002b813c07dfa0f107083601aa0a00307f83d81700b7057829812c036e006a02000e806102e01600aa05002200800293303901a80cc064021008bf41f20f106c03241700b503c7e83e41e80f106c0324170078ba81c80d40660320108045fc0de068031811c07103780bffc1820bc05c02c0140040b804c825812808f0440063a01aa0d00648318110048fe06702000fe07603881780a004f02300f801df20e105c026412c08800c7f83f41f60e6072021fe41e20b80548298110028f007002040f2041ff07883b01d00d005801c3f41e20ee07403401600709402a00d003801a80c0052005ff07b036c1b00d706a82580ad2c05601b007803501800b405200cd805b82801320940440063fc1dc0d7068033c18c08e0277703781ae0d0067832411c04eb803c010007f03881a009e030ff07703741b60d0067823809d4107802000e206e0360140061fa0b005682a814808c0164a01f20f107480e00600290130022000f1076034016007903480a6c00e004001e40c205e0280067280d405a026012c08403a00f007002400af306982cfd41e60d3fb07a83cfac1960abef07582afb41d60cbef07683af9c18e0a7,0x16751611157a151614bf145b13ea1394133e12e81277122011bc1158110f10ab103a0fc90f730f020e9e0e6f0e260dc30d450cef0c8c0bf50b9e0b3b0ad80a810a1e09c80972091c0885082f07e60790075406fe06a8064405e10570051a04b7045403f0038d032902d3026201fe019a011000ee00cc00aa00880066004400220000) else (0x5f81fc08003f81e80ec05e017dd82dc1600af056829811c02eff078830416e0990205841f008003c81d00d005801c7f83e41e80f107402e016e078b805b827c1320940440063f41e80b805a82b415209401a4601c80d4066032013008402c011007001a00a0024a015007102480e0052024ff07c83a01c20d805c02dc0f12805401a007003501680a4011fe0fd07883a01600af05681c3f01d80c005a02c015a0a404e023007802c8003e41d00d806a82e00fa07501ac001fe0f1074034015e070bd81c80d406603201080454003f81f40e206102080dc06b7e07f02000fe076038818409e03ebe03f010007f03e81bc0d805f02e00f2e00f004001c40d80680280107e41e20d8068032418c0c404cd0018008003e81040700350180082800c003e810407c03801800825c0ae03f81c406e02f013003a300e1050816007001900b0022f00f803e81e40ec06802c00e25c0ae038813c07c02f01377037819e0ca063013bd00f807503901a80cc06402a0108068022a0030010007d02080e005a020d806483181880a10440123a01b00c906303100912805401a007003701780a40112805402100d004401c00a80480140060024001e20ee074034015e0708003841bc0dc06c0183e41e20ec07082a40e16c09803b016007c03801b809804001900b0023741aa06102ede01f008003f81e40d005702480e25c10e01900bf602ec1600ad0520230059b80cd05e028013a0948c02600c205701c00dc032008ff07e83e41d00d706a81e2f00f804001e40d005802a80d4053c009904a82140f20750305c01e008003881ac0d00500185000fe07102080f80780380107c835c1700a004c8220030017fc07803901980bc05802b414808c03600b3601aa0b8050026411008500c7002f81600aa05302380c002ee407002d01580a5042018006bfc0fa07b033019008402200f007002400ae406a03301900b404201d008803c01c009002bf01da0e706602b00fbfe0f107703a01c20b00387f83e41e20ee0740340160070a0030010004101f00f0071fe0f107083601ae0a00307403601ae0cf0648220091fe0fd07c83d81d00d806a81e3541700a004c8258110018,0x18bf185b17f817af174b16e81692162f158b153414d1146d140a1380130f12b8126111fd118c110e10aa10470fd60f720f0e0eaa0e460def0da60d1c0cb80c620c190bb50b2b0ad40a8a0a4109aa097b090a08db0885083c07d80782071106bb065705f30590050604a3044003dd035402be0275021f01bc0165010f00b900560000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x15d02d00e803c01c009002a8e05a01d00780380120055140b403a00f007002400a92816807401e00e004801547047013805c01e007802800d4b046013005801c00680280096d046013005801c006802800945046013005801c006802800925046013005801c006802800915046013005801c00680280094105d01e807c03c01d80c80551904f017807c02000f805801d4104f017807c02000f805801d1904e017007802000e80500196102800c004000e006002232050018008001c00c00455c10c046013005801c008003d2410c046013005801c008003cd410c046013005801c008003cbc10c046013005801c008003ca410c046013005801c008003cdc10c046013005801c008003d5410c046013005801c008003c6410c046013005801c008003df410c046013005801c008003d0410c046013005801c008003ca41080440120050018008002d841080440120050018008002c641080440120050018008002d041080440120050018008002d922b48248025740b4a0a204f008803d798b7a0a20115bc2d3827803d698afa09c00e5922be8260031930c460ba01d64830f82e8075bb8d8a0da02d6ec36183680b5a70ce60cc0266770660133811bb41c0060dde0e00306c434eec234de9a339e48310e222fde202fce1e2fbdf82e8df62e7da42bedc01e007f03881a00a0041017c001fe0e106e033c1400608c02600c205702080dc032008a08140060020007003001180098040016008203c01c00c004001900a0022000ff07b03b81b60be03f4001fe0f1076033c160070a0030010007f02080e005e020d806a82e016a0a004c8258111e20c905c02a414c028,0x12e1128a123311dc1185112110bd10590ff50f910f2d0ec90e650e010d9d0d460cef0c8b0c270bc30b5f0afb0a970a3309cf096b090708a3083f07db0777074506f906c706950663063105ff05cd059b05690537051204e004bb04a3048b0473045b0443042b041303fb03e303cb0367031002ac025501be0167011000ac00490000) else (0x3d01c20d806a831016a09d02a7f03c01cc0ce05f02c015e0a604701fc0e202eb8814009e03000f8064018008bc03e010007903a01a00ae0388003f41c20de06c03540c1b80bc050027412808ccc05601f40e206d0265e01f008003c81a00aa03500cdc414e08602300dc03200e003de01f008003c81d80e806800cde01f008003e81e40d00550148066ac0d603f81600ae052023005a500a803400e006e030014801f7817c0a004f825811d7807c02000fa0790340154070019a3035c19206602b012008e0420037c03c01d20e605402940d1ae0c905c028013208804380635c1920af054826410fae0c905b829811c088043e802c014a0a0047022010bd60d006783181600af053023809c02eb803c010007f03881a00a002f8c02600b003800c80580297807c02000fe079034015c070019fe07803bc1cc0de068033c18c0ae04701b809dae0c6053027c1100870035bc2be827813801e00e7e83d01b60d806b83541880549b02d80fe07601c00dc05e02900b64c2d382e814409e01d008803d888b7a0a20116c035c19e0c90620220091fa0c105f02e01600a00207f03d81c00d806b833818c09e04b01fc0ac04fd805c02dc140099044021c031920c605782a412c087d506482d414808c0440216f00f804001fc0f206802c00dc0337807c02000f206802c01540820358003f41f20e806c0354170078a0030010004101e00dc0600208003fc1f40f906f02ec16e07e8c02600b005502080d40400190047e83b016a0b005682a411802cab03580e605802b815408c03700b7f83d81760b805b82d412c0368003e41c20dc06482800c10007083701920a004c818230098030815408203500c80223009802c015c08203700c8022500a8034010406e02f0148022a414e084013cc825c108017f505a81e40ebe20e9034ddc0e406a0330190084022b781c80d406603201080455d03901a80cc064021008a9607203501980c804201151c0e406a0330190084022a281c80d406603201080452b03901a80cc064021008a300b404c01d00b003c01c0090034014004,0x17a6174316ac164815e4158d154414fb1497143313cf135e12fa1296124d11dc116b111510b2106910130fbd0f400edc0e850e140d7d0d270cdb0c780c070ba10b6f0b190ac30a2c09c90980092a08b9084807e40780071c06ab064805d70574051d04c6046203fe039a036b033c030d02eb0294023d01e6018f013800e1008a0000)) else (if page < 23 then (0x5c00fe07d03881b80d005001800b7b81b60d0067831811c04e9402a00d003501800a404c008be03f010007f03e81cc0d803c01ac001f20e106e0340132060b803c010007f03881b009e030ee06f035c1a00cf043813a000f107703b01d0070f907a030416a0ad0520250069fe0ee06882dc15e0870175801c008003e81e40c20550280083c015808003e81c40d005002080b404800ce605b02b814e0a204780dc05ffe0f1074033c182070d6066026009803700bc6013005701a80a4040019002f403801700b005782a411007103000c6fc0fe04001fc0fa06e02b80ec05f7e07f02000fe07a037015c07d2e05701b807c03001780a400f29043015c08c02f014806400f7e07f01fc0fa076037017807d8e0ae054029c14408601780a6000f9074036017007f03b815fd01780b805a82c810a0349402a00d003701800a4032007f607983781b60d806b83180ad0007e83e41e60e806c035c0f1ae0c905b82bc110087f606f03601ae0c905b821c0ad980ae02600dc052027e605b02b81500a705100bc0532805401a006e02f0148067f41b80b5050027410b4e06701b80bc050027809c00f2805401a006a02d01480676016e0a9050026410e018e106802c015a09d0470223541920a404c8230110085ee070835c19e0c9057813bd01780b705a8290128034bf03f810007f03c81c40bc037017ff03b81800b605802bc14c09e04701fc06e02eb882100880350168064018005fd07a02ec1700b705a8290069e80dc06c03541920b50428153601a00c906302541100850246a832415a0a904a022010b5606b01d80bc05802b813c0320079402b414a08503400e006002900453819c07f02f014009e046017c001fa0e106f036c1b0060e106f81fc0bf780b0056829011807103681340597e07f02000fe07602f013c06e02fb803c00fe07903881a009e0309702b80fe03001780a804c00ea703380fe050027812808c00ef804c02000f206802b80dc0400190047703841ae0cf064823809daa0c905a82b4110085b803c010007d03881a00a002dbc03e0100079034015c06e019f606f03741b00d706a831818a056,0x184317d2177c171816a7165015ec1596154c14e9149314221398133512ec12a3123f11c2115110ed108910250fc10f5e0efa0ea40e400ddd0d790d300ccd0c840c210bca0b810b1d0ac60a700a1a09c4096e091808a7081007ac074906e60683062d05bc054b04e70490046103f10380031c02b8025401d70181013800d400700000) else (if page < 24 then (0xa003000fa04101b80c005e02000cff83c41c20d806782800c11803c815c0700370100064028008d806082e013209604a02228204f02480c005e02000600228207102780c005e0200060022800c003c818408203e01c00c3300980318003e41e20e506802c015a070c505a02a014a0a201a80a6000f907983a01b00b805a81e2f00f804001fc0fa07902c015c0aa0298003c41dc0b005782b414c08d03800bbb81a00cc04381fc0c205f0266a03300fa06102e8132c00e006602000fa05802a8140098020e806b83401920c40440123301320890266602bc11e04e0264001fa0fa076035417807cf10688330098047003cd816c07f03b0104070037013005a680b403e81d008203801a8090029fa0f106082e015a0a00206202b41520940440217c41de0cc05781380990007c83cc1d00d806b83540f13605b01fc0f204101c00dc04c016b260cc02646013007902c00dc040019004001f381980c7026011c00f980c9054825011008502a01300592805b82bc14e06801c00c0052008cc02600840330007f83e41dc0e106b82f80fddc0cc05f02c011c04c01b80a404f6c08603b011807c03801b809802c00e004001e5c0ef05701fc07c030017809801d0007f83041780af0500102000e106e036c19e0a00307d03d81e80f306902cafc0fe04001fc0ec06e02d80fba01b00d0066015c09e04c023fc03c010007903b01c40dc06802c0140070030e806c03401980c604401300912c05601f40e203c01a80b405200c8003fc1820b70548280081d00d806b834019804c024011fa419806902600a7f01c20dd06d035019809c03ee6032418e057026011f901980c505602a014a04cb803c00fe079038813c0600298c035819809802c013007002000c802000f7807c02000f207302c015c070035b803c010007103601ac0a004f0187403301700b00530220098028d406601840ba01de106782c013208e0460223a01820b80548290110028f106482e01520a404400a3e41e20d80648310110048a403200d0058028012402a005a403200d005802b8140092007,0x179c172b16d51664160e15aa154614e214c0145c140613a2132412a6124311fa117c112610f710bb1064101b0faa0f390ee30e9a0e510ded0d7c0d570ce60c9d0c2d0bbc0b8d0b290ab90a2209b1095a090308ba085607f3075c06f90688063105ce0592052f04e60490042c03a1033002bf025c022001ca0174011e00c800640000) else (0x1e80db06c035418809402a7a03601aa0c405e82740a97807c02000f207603a016005341030815c07c01f007001fa01ae0cf064826409141030815c07c03700f803a8204f02480c00400190070032fc0fe04001fc0fa07302f00f806f2805401bc07002f01680ac05200d8003841bc0d706802640c100070835c19e0a004c8183e41d00d70678324110048bc03e010007903b0184092038014d801c008003f81840b804f0104b815c03b01b80c005e02d013003a000f1074033c1600af0387f838419e0c6057813b601700a004c822006a015002ff83cc1bc0d706a832418c056a703380fe06e030814009e0460077f83f41ec0ee06f02f80fd7807c03d410007903b0160070035b505682a414c09904400a2000f907b03d01b00a903c5202300c804c01a00b005002480e0040019004001ffc1bc0af050027c12c08e8003fc1f40f606f02bc0fdfa0bb05802bc15a0a404600b3d81e60de06b83541920c602b4d816c07603a80f807a03801b80d402dfe0b005782a814c08e0177f83c416e0b0057829811c02ef907a03c41c20d806482e00f18a0b405602941440249b02d80ec03e01c00dc01e007e106b82641280880438063a01b00d00648318110045e805b82c01520a404400a35c19e0b7054822010f7807c03d41000790340160082035d706782dc14c08e044021ff41e20ee06802c00f2069024fb03781ae0d506302580ade20d706782bc0be047f106782f815e0a60174a016e0a704381a00700300148098011fa0f1077034016007903480a7b81a00cf06302380fe06102ffe83c41dc0c905481c3e01c008003f81e40c205702480e0052020b2457d06c02e014009604400623009803c815c08203700c8023c41b00c906202a41100489a02d00f205501e00e006a024002e88310148094042e2029012808c0440216a80d402e01600aa05202200d78014408403001080440120024b815c06b01f00c005e0260077f83e41e20d706482e00f16007002000c205802b813c041c20c905c026412c0940446e835016809504902100294006001fc0e204101c00dc060020,0x17cd1777172116bd1666161d15c6156214f11480142913d2137c130b12a7123611df1196113310d0105f10090f980f420eeb0e460df00d990d360cd30c550bff0b9c0b390af00a8c0a3609e0098a094108d0087a081707c10778072f06b1064e05eb05a2051804b2044e03f80387034b0302029e023b01d70181011d00c700710000)))) else (if page < 27 then (if page < 26 then (0xa403200b005002781240880078003e41d00d805c01f40ea06902af0832417009904b00625205801c008003201600a0022c00e003f81c40c205802b8082000ff06082e015e0a00204001fe0e106b8324140060c105e81f407b6007001e40c205c02c01400837807c02000f206802c015406e035b7857d06d8078039738b4be20d806483181520880246b829813208e044021c08e0068003841ae0cf06482800c128054010406e02f01480900112805401e40920410148090011f20f107703a01a00c10384a015007903400d4060029002d2019006802c013c092007ff07e83041780b805b82c0141fe0fd06082f01600af05001028008003f810407803801b80b40413605b01fc0ec03b01c00dc06a016f606f03601ae0c604c821c0adfa0f907b03c41b00d505c01e3e41e20ee0760340160070f6077039c1920a9043d3819c07f030814009e046017fa030416a0ad0548250069ec0de06b8354192096043815a9c0ce03f81b80ae04f024803b3c1920af0548280118088fd07c83841bc0d806a8183e41c20de06c0340182060ab03580ec05e02b815408c016fe06002000fe076037017808203e01c00c00416007002000c205e0248080033fa0f1070836013a060f906c03401920c605481228208602300bc052016004001e000e106e03601a009d0307602f015a0aa05200b28208602300bc052016007002000f3405a01d007603801b80d405a014bc03e00fe079034015406a019a404a019007903401600a004901b80bc052008002ca00d003801a80b40520260044d016807d03a00e006a02d0148052500a801c00d405a0290130022d815007601f00e006e03001480980480160047b03781ae0d5067832412c056ce04301b80bc050027811804c016004001ec00e004001fc0c20580278083fc1e20ec06802c00f2069014c001fa0f907403541920b803c4a00e206501c00d40520260045f01f808003e81b00c205501e00d7841ba07d02eca00d003701a80c005e02d0148023e015007d03c81d80d005801b80bc0520089b02d807603801b80d405e02600b4a015007903400dc05e0290044a00d003801780a4048007,0x186818041793174a16e61682162b15d415a5154114d014911479142313c01369130512a1124b11e71190112d10ca10590fe80f850f220ecc0e830e1f0dc90d660d020cac0c560c000b9c0b050aa10a580a02099e094708fe088d081c07b8071306af063e05da054304e0045603f2038f032b02c70256022701b6012c00bb00570000) else (0xb003fc1be0d704001840b00500106a033010e04c0248117f41e20ed060021c10004c02080e006a020f807b83c81cc0d605b01e75c1aa0b8050026410e018c005602000d804101c00d405a02901000333010e04c0027f83781ae0c905b826410e056fd07883b409802cbc03e0100079030817c0ae04902380e0053fe0fd07903c41d00d005802880e13405a010407603801b80d4048014c605782a412c088043e0020009e04902080e006e02f0100030011fa0f207883b41cc0a2ff077035c1a00cf043813bfc1fa0f1074033c160070ddc57d051016808403a0110078039cc0d6067032018e049e406a033018a055002ff83c81e20ef072028b681ac0d406982480ae055ff07b83a81c80b70517f83e41ee0ea072028bfc1fa0fb0730390145bb8b260a2021008bf81f00f005801a00c005002401033b19340859c8c92042f207503981c80a2e606b033818e0860236b83541700a004c82581100859402a00d003801780a400f48094032015006802c014009203801800a4010005f607703a01ce0c60534a015e0a704380e006e03001480900112805a829410a03801680a404c008e806b83541a00c90440214091e20e806a83241320880428123a01aa0d006482641100850245200f2058028012408c0440148022fc0fe04001fc0fa06b02f00f805f0007883a01a00b003e81b405b7c07e02000fa07a03a017005b0007883a01a00b003f81bc05fdc0d7068033c19408e0274b015807d01800b405402400678834409c04ca0030008203e01c00d405a020b803c010007103701b00d12e05701b80da03e01800bc05a026012de01f008003c81d80ba05802a80e002b0007c83a01c20d705c02dc0f10007c83d01d00d705c01e2000f9074035c17007d03a81a40ab6004001840bc05c02c01400837e07f02000fe06e02f015c082037fd07a02e016a0a404e82640692805401a0082037014801ffc1e20e106b82640c1c08d8a0da02d50410c057024809802c00e004001f841aa0b50548264031c20d705b82a4132018,0x172016af166615dc1586153014a61477141413d8134d12dd126c12231199115010fa10a410310fe80f9f0f560f000eb70e6e0e250de60d760d510d2c0cf00ca70c440bed0b480aff0a810a1009ad094a08e70876080507a1073d06d90683061f05f0058c053504b7043903d5037e030d02a9023801d5017e01350103009200490000)) else (if page < 28 then (0x39816c0ae054029c144084014d801c00ce06602000c205802b8130041fe0fd07883a01a00ad03874035c1a00c904c821c091fa0f803f01e40b004901a8063a01cc0b005702a414808804280a000fe00e00288127541980b8050026410e0560260062000ff07e83c41d60e80387702ec1600af053023805dfa0ec06082c015a0a404280b3841ae0c105b8264110018e106a82e013208500c4b815c06e02080dc05e0079b02d80ec05702080e006e02f003dc01fe0f007782000e206802800c2000e106483041700b004c82481100600204001fe0c105e02dc1400990204001fe0e106b83401320608003fc1c20dc06b83540c1fe0fd07883b81a00ad0386b0338092047003c001fa0e106a8340132060fd07883841aa099030660210098004a804200a00099c0cc0288127fc1ae0a004f821c07fdc0de06b833c1920870277602f015a0a904280b25c0ae02080ec06002f016809801de80dc06a832413208502a6a83101480990460216000f1074033c15e070d606602d80f20770266602b809800f003dc01fe0f007782000e20680280138061b807c03901a80cc06402e81680a804c02100880390007f83e81ec0ee06782dc13808503f7f83b816e0af054823805ddc0be05782b414c08e0177f836817e0b704e0216ee0de03f017c0b4056027007b541920b7050026410a018ae05601c4063e00ae04001c40d005002780f805e026fd06a82f014009d042ea03300f207502600d7c41920c1054826411c08804280a3fc1e20b705802bc11c02e014809c00ffe0fd07b83c41da0d70517e83c41820b504c8102d810c07902b811807c03801b809801c008003f702380fc06f035019809c02e00f003c0140068003fc1fa0fa07a03541820bf05e021c0f96007e83741aa07903081600a0041a0823c0a0030010003001141042011006a02d00a002000b7007802000e2068028013c05f0007f830416e0b004c81025c0ae038813c08203701780a6680b403c81cc07803801b80d4049fe0fd07d83c41d20c90514001fe0fa077035c17c07e,0x175216ef1671161b15c5156214e514b6144613ef1399133612e01297124011cf115e10d3106f10180fc10f6b0f2f0ed80e8f0e600e310e020db90d630d1a0ca90c530c0a0bc00b770b3b0abd0a19099b094508ef08a6084207ec07bd074006f706ae063e05c1056b0522048b03f4036902f802a1023d01d90182011e00ad00570000) else (if page < 29 then (0xe806c035c1a00c904401a408f7e07f02000fe0790370178082037d506482dc13208502080863006102c015407003701a806400fb00c906303100f2071034fc02a010007f03c81a00b003801b80c0052007e806b834019208804281a408b3605b01d80ea03801b80d404c01600ad7d07002880e406a03301900c004201d00880397902c00e004e02000c8050010007f004001c40d005002680c005a02000700238183a81c80af054829c0d406603250410c04f023009802c008003e002d010007402080ec07003701a80930017e0b605702ac13c03edd857d051010807402200e6ec2d2828813a04201d008b1183300b404c01d6002d810004101d80e006e035013005ba01520a4044010006e028013801f3c1920af0568280110085e406a03301900b404201980ac04401e00e004801560070033819808003c81840b005702a8140083d00b805682a41480880146b02d813c097042801eac0d6030816c0b005702a811802dfa0f407083541920990428152c00e006b03381980800308160098020cf06482bc15a0a00460223a01b00d006482dc1400990428120031b00d606803381920c40440218090046e0042818000d4e06701b80c2057028013c00ffe0fd07d83c41920b005101c2ac0d603b01840b605802b815402d5606b01e40c205802b813c06e007d605b027812e08502bff83f41820bb0580280081fe0f1074038415e070d806a03401980c90630220108048e406a033018a08496038015807103001340780300125e01f007d03c81a00b004101a80a7a01aa0d006482e014009904381200312e05701b808203701800bc05200ee706c03401920a9044021c091ca0d806a83401920a904401235016809c04a821006bc0c0e406a0330192e014e078033810007103581780a004f018003bfc1dc0d7067832411c04e9401a00700300148098048005b803c0100071035814009e030016d040a004f0180080018008003fb03cc1bc0d706a826412c056cf06482dc152099044021ee00f004001c40d60500278134061d00d5064823c11008702453819c07103581780a004f026803af81600af05302380e206f027d501a807703a017c0b005702a8110029d00d506783241100870244a01980a804381a009803801ae602b001a005,0x19c4196118f0189a182917d3173c16d9165b15c1155014c6145313ef1372131c12c3126a122b11ae113e10e810450fad0f570f0e0e9d0e3a0dbc0d660ce90c6c0c3d0bd90b760b050a940a4b09f509ac093c0900088f081e07a1073006cd066a062105e2054a04f40490041f03bb035803020291023b01ca016700e90093002f0000) else (0x7c03c010007f03c81c40d0058028013c0700370187403941aa0d00648318133ba0cc056023410e00cf106c03401920c604401e40d2029f405e02d41640a404c80d3f41e20e8068033c15e070f806001fc0f206803081600820370185e01f008003c81a00c205701b80a7bc1d60de068033c18c08e0277f02b810007f03b017809e03e01b80c005e026e8068032418c088034815408a005d506482e016a0a004c825bb817c0bb05782b411c02ee106482d413209600c7f03b81800b605782b414c09e04701fc06e02ef6070835c19e0c904c821c0adfe0fd070833c1920990306d834019e0c605782380fe071037dc01e008003881a009a02df805402000f2076034016007003001480900119c0cc0308147fc1e20e10678324132060f106c032418c0880348147fc1fa0e106803241320600270133fc1fa0f107383241600a20387883bc0fe06ff606c035c1a40c904b021c0adaa0d0064831815008803c81a4053b00c105b826411008700c6b832414c099047021f401700b4058029c140099044021c10803500c7f02fc16c0ae04e80fbf41c20c906082a413209203001028208402200d405a02400c802000b4106602b010804401a80a4028008002e4831408a005a704380a404fac07902f01600ae04601c00dc04001900a0023d81bc0d7064826410e056f806002000fe07903401840b004101c00dc061f008003c81a00ae03801b80800320140044600ee05f02c015c07002000c80500117007f83c01bc0d0067831811c08003881a00be0500187f83c81de0e4067828afc0fe07782000fe057027810406fbb8afa0a203d816808402b0110078039ae0c9053025811c088043eb02fc16c097042815f841be0d6064831413208502b8063c41b00d0064831011007903480a7601a00c906202200ae047003fc02000f207402c015c07003701000640280089683f41820bd03a00e006a02400a5581ac07f03b016c0b005702a805b7715f414405a02100bc05a02b01100780390007f83c41d80d005781c2000f1076033c15e070ff07e83c41a00af03c81a40531805402140b005701c0080032014003d0411e086023009802c008003cd816c07f03b00e006e02f00b001e000fd07903c41cc0e4068033c1600a20385381d00d806b834019c0c904401b80d205e028013c01dfa0f1074038415a070,0x1a8319df1989194018d0187a182417a7173616d3163c15cc1576152014d7144013dd1387131712c0122911fa11a4114e10de107b104c0fe90f790f230eda0e430dfa0d8a0d190c9b0c6c0c3d0ba60b500ab90a2f09b108ff08b6084507c5076f072606b6064605e3054c04db046a03dd0386033c02d9025b01f7018600fb00490000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x3f01d80c005a02c015a0a404e02300820350167e03b01ba0c005a02c015a0a4046010406a02ca104c8180081e00c003f81e40e2068027810407003701800830016c07f03c81040700370180098040016d706482dc16a0990428063601a00b7058028013208e0440214031e20e706c035c19208802450018007f03c81040700370180083601aa0b705a826411008700c7802a0100071034013c07003001780a4040008002f80338198051ce04001fc0e206c03401780a004f02300c001dae0b505482801320880428063e41c20c9054826410a04800c7f030017e0ba05b02780839c0cc0388147c01c00a803c81a40c1f20d806a82d41400990440063c015008003881a009a03801800b4052005d806803241520a7044021c090029fe06002000fe076038818409e04101c00dc060020f106b83241820a904c8214082007fd07002c01540a40460180059a20c90380183d01780b5054826410a034ff06b82bc14009f04ceb83241700b7050026412950086034015c09e03701800a4032007f807802000fe07903881a00b005702780e0061d00d7064826410a061028fb03841b00d7067832412c056fd07882d415a0a404600b3f41e20d005801fc0de069c004001fc0a004101c00c005e020006002000f700b7050026412808802b805c00fae0c905b82d413209400c4d816c07601f00e006e02900c801fa01c20d006482e01320850240063841920b804c8250031dc0be05782a814c02ee806a83401920b5050026410e04800c6b832416a0a004c821c0317e07f02000fe076030813c06e02ffe07002040f20718c01600aa038010006402c008002c001fe0c105e02e015e0a08c01e40ae03801b8080032014002fe83c41d00d005781fc0e006fbc03e01ee0d705b82000f206802c00e3d01d80e80728310149e20e805c02a414c0a4043ff83f41f40f306902dc16be20d00578280118088043e602b013808d043ec02d413209604401040436007f03801ac080030816009e020dda0e407001c80d40660320183f81be0da067026412e08702f7f83841b40d005782b414c09e047022010e02eff05d82bc15a0a604700bbfc1dc0bb05782b411c02ed805a828013209604400635c1920b7054826410e018,0x195a18c3182c17fd176616dc1686160915b3154214df143b140c1375131212af1259122a11e1117e10f410840fe00f700f0d0ede0e880e3f0de90d6c0cd50c7f0c1c0bc60b700ad90a690a1309a2093208e908a0082307cd075c072006af065805e70584050604bd0467041103bb037f032902b8025201ef0158010200ac00560000) else (0x1e20ee0740384182070cf064829812c088043f2832415a0a905300a38419209904b0250031cc0b605702a014e026e605b02a014e0860137302d815c0a7043009b1814c096047022010fa80b404e026012a014ea06d033019604aea06d03381980cbe106b82dc15e09f8c02d413003801a809c04a02000c802000ffe0f107083701ae0d50307403801a20c9054829010e07103001400820300140080010005e506c03541920c60548123d817c0b705a82a414c09601b46013009704380e004001900a00230010007f028013c08203801800bc04000c0047983701b00d706a82d41280548c035413009504280e004001900b0022640f2059b803c00f207103601a00a0041f004001c40d005002780bc04000c0045d02be828813c09c0115f81fc07f03e81d80dc05e01b809c02ffc0c005b02c015e0a604f02380fe071037810406e02ea403200d00500278124088007bc05682a410a0710368134059e00cc0288126980cc036016c0a004d02200b4019800b403e81e408a04101c00d4060020002e0021810004602080e006e02f01000580100079a02d00fa07902080d405202400a7c83601520a004c8250110018fe07e83841b00d706783001400800307c83c41520a404c8220051e20ec074033c1600af0387f02b810007f03b018409e03701800bc04d2c07682b00fa03501680a4019aa0a404c823010a0459b02fc16c07602080e006e02600b7f03e81ec0cc064030817408402200f0048015bb8afa0a203f817c0ae04201d0088039d00b005682a414c0880348097f816c0ae02080fe8208402200d4052014006002000be20ee07403401600af056829811c08d03800bbf81dc0c005b02c015e0a604f02380820370175f81fc08003f81d80ae04f01b80bff818008003f81d80ae04f02080e005e020c906302bc12c087013ff037c0c205ff107283601920880428123c81da0e6072032c145880b50548264118088042d0410c07702300dc06600e004001eb815006e03400f807003001780a400fb00b505482801320880428063f01d80c005a02c015a0a404e02300fa0410165f01f808003e81d00e605c01e00cea010c06802300e0060029013005801c007ce066021409800fe006702140c000f,0x1955190c18c3187a183117e8179f1756170d16c41688164c16101585152f1464140e13ab133a12a3124011c211a0113c10bf10730ff50f440ee00e7d0e4e0ddd0d530cbc0c4b0be80b6b0b150abf0a3509d10988091708810801079e076206f1065a05c3055204c8047f045003fa03b1035b02ea026d020a017301020078003c0000)) else (if page < 33 then (0xd506482901420990440217901680ac0540294053f20f306c035c1aa0c404a0153c418007902cf883601ae0c9054821c091aa0bb05c02dc16a0ad05200d3a016a0b0054829814a0880146702b80fe05e028013c08c03e01800bc04d7e07f02000fe079027812c082037007f402dc16a0b005782a4148088f1076039c1a00cf05481c28208402200d4048019006002000be80bb05a82c015a0a404a023006802ca082780fe05e020808003e016003eb8330192088043813006c02ee806c035c1a00c9051021c091fe0e106c035c1920b7043815bc41d60af056829811c02ea0832418c0af054026010e06801c00c005202000c8017fc1e20b705802bc10e02ef6070835c1aa0cf04b021c0ad800a803e81a008203801b80bc05202000478839c1760b0057821c05d28054029c10e06801c00c0052008ee070835c1a00cf063021c09d980ac04e02341099c0ae04f023c10de40ba05b02cc065d40ba05602ac0554e087017009f8019c0cc028f683300da02dcc05e829411bd20c903c81a6020e104081069c10e037013df810407f5a419804cf907a81f40ebf00c003e81e40d005802080e006a03000ce002a010004101e00dc06002f0148090011e00c003f81c40d805002080e005e020e806a832418c0a604b022010e048ff07c83c41d00d505c02dc0f15606b01d80c2057027812402d5406a01f40f206102a8110029fe0fd07883b81d00ad0387f83c41c20dc06d8360141fe0f907883b81a00a90387e83e41e20ec06482c00e1f20d505a826412c08800c6a83241700b504c82580312a05501a807402c015808a480a403200d00580250027c83c41dc0e105802a40e14406201900a804c0240116880c4032015009804500251818c06602b013808e006a203100c804c02401140093205901c8074034019808a940ca035016809804b02145812c05601b007802e0068a02500a803400e0054009aa0c90520250118085,0x15f0159a155114ee14bf1469140613a31319129b123811e2117110f4108310200fbd0f5a0f040e520dfc0d990d0f0cb90c480be50ba90b6d0b310af50ac60a970a680a390a0a09da09ab09890964093508ab082107a4073406d1066d060905b3055d050704b1045b040503ae0357030102aa025301fc01a5014e00f700a000490000) else (if page < 34 then (0x3c419207902080e75019804c024811400d0006082d415a0990205801c008003081600aa05000ee60218098006e0043018000dd00c705c02c01520870145801fe0df06782000c205802801066c0b603f81cc07c03801b80d404d6007001fc0e206102c013c041740b605a02cc06e035d805c028013208801b805c00fe00c003f81c40d005002080e005e020bb05a82bc15a0a404600b2000f907a03601ae0b705a81e2000e106e03241320700306c02dc16a09904a02200300178c02d412a08501c008003201600446013007902a80e00400190040016000e106f03541a00a00307083541700b504c82581116007001f40e206102c0154041ae0d505a82a41320960440063a01b00d006482200aa045002fe83e41e20e506c03241700788003f01f20e807203601a80b805a01e00e9f80ec06203001600ad052027013208804280f00595606b01e40e605802b815408c0169a02d00fa07901a80b4052014ab03580ec05e02b812408c03700cd381de0ce02f014009e046017ff838416e0a004f823810f7807c01e40ec07102a80e006a019b0054829814808803c81c40d37007802000e206e0280124053f20f306f03601ae0d5063015a000ff07c83cc1b00d505481e23204601b80bc032007f1070835c19e0c6057813aa00d004f02480e006e030014805800fe00c003f81c40d004f02080e006e020ff07c83601ae0cf06302580adf20f107083781ae09903050018007f0308104070037006e382d81500a7043009a800c003e81c408203801680823009802b815407002000c802000b0007c83d01d00d806002d015009803c00e2000f907a03c81e20ea07203601ae0a203c4001e20eb07403401600af053023805d0007e83dc1e80f306e03601aa0b905a81f00a9f20f507903a81cc0d50517c836016e0a004c822010e018f106c03541920c005401840b20188003e41d00d506482d4132078fe07b82d80ee057fa07c83d81e60db06a82ca000ff07e83e41ee0f10740390144070ddc57d05101f40c205d02100e804401e8003c41d80eb074034015f0007c83c81e20e8073034015a0a20387c83dc1d40e406b828a000f107583a01a00ad0387f83e41e80f107403601ae078,0x190a18ce1885183b17d717a81779172316b2164115dd1594153114b4145e13fa13a3134012cf125e120711b1114d10ea108710240f990ef50e840e200daf0d4b0cf50c840c210bbd0b5a0af60aac0a5609d9095c08f908a3083f07f6079207210696060b058d04f5049f043c03cc0368032c02d6025801d80181010300ba00630000) else (0x3e41ec0e806c035416a09903c7f83e41d00d706082640f1fe0f907883a01ae0b804c81e2c00e004001840ae04f0248083fc1f20f106c03241700b703c5801c0080030815c0aa04f0104a01f20b904c81a00600290130023e41c20b804c825811005700b801e800c004001e408203701800bc0414006001fc0fa04101f00e005b4006001fc0c204101c00be000f907883a01b00d005c02dc1600a203c01c2000f907883a01b00d005c02c015e0a203c01c3d41e40ed075039814540060010407003701a80bc05a020ff07e83e41d40e807203601aa0a203c7e03e41ea0f2072035016807dfd07c83841aa0d004c8182e00f003c81c40dc0680280106800c003e810407c0300148067f41f20e807083601700b503c52019009903c81c40920460047f83e41d00e106c02dc132078a082180ae04601b809801c008003c001f20ea07403601ae0b505102640f1f008403c0108024004d806b828013209404400dc02e007b2457d03c81640af40060020008203b01c00c0041bb815802cdc06c035418809403e81e40ebd00c105a82a410a0288003c41d80d005801a40920298c02600b005502080d4032008f907883841bc0a004c8183500f206102ccb815c07f03700dc05e0290076b83241820b705a8264110085b805802a414c088014009400b4808c033c1900a604c022010e06802c012407002000c802000bd00c105b82c015208804380a3c41dc0cf06302380fe06102fca01e20e906480e00600290120023b41500a504280a404b648afa0d506482e014008500c5801c008003f81840b805702ad801c008003e81840aa0490104d016807d02a80f00700350120016c00e004001fc0c20550278083841ae0b804c822010e018f306b82e016e0b5053025806dfe0f1070833c18c08e0276f833c0c205fd706a82d4152099044021c03148064031c10e06802c0140092005f705b81e40efaa0c605b82a41320880438063f41b40bd05a827810b4806401a00b00490230113c419e0af0500230111e20eb06f034019e0c6057823809d880b50568250110085fc07c03c41d80e80680284132080038628214092045,0x183a17d71781171e16ba165715f31582151214a1143d13e6134e12b6126d11fc117f111c10c610620ffe0f9b0f370ed40e630de50d9c0d2c0ced0c890c640c010bb80b540af00a9a0a6b0a0709a409410875081207af073e06f5068f062b05c7055604f2049c043903e303b4035102e002b1024e020501ae016500f500ac002f0000)))) else (if page < 37 then (if page < 36 then (0x4600b004101b806402c01400470835416e0b504c82581110007c83d81e80c905b82640f10007f83e41ae0c905482640f19006802c013c09202600b003800ffe0f9078834019e0a90384b818008003f818409e04101c00c005e02d013009401c0088003e41d00d806b82dc16a0788003e41e20e807303601ae0d506802b41440780385f01f808003e81e40d805c02080d6900c803c81600a004902300a40110007083601a00a003f817c0af820bf01fcb815c07f037010406002f014801e3009803c815c07002000c802000f4105402600d005801c00c005202000c802000ffa0f907b03a01b00b803c4001fa0f9074036016a09903c7f03dc1cc0d605b02cc0ed0007f83e41d00d705482640f1f20d506882d4132018f906a82d41400990440063e41d00e106b830416e078f907883a01c20d705c02dc0f1fe0f907083701ae0c90305f81fc08003f81e80dc05e01bc601c20a102c015c070019004001e680b403e815407803801a8090033fe0f9070835c1920a00307802b015008003881b00a003801800bc05a0290120080018008a084b02500ac05401b00a003801800bc05a0290120080018008dde0ea07303900d40660325c01e008003881b80a004d016f0032010006102c015c09e0490220080011f20f307403601ae0d505c01e38013008003e81840aa04901b806401000580030417c0bc05c0102900c802c015c09e0490220023e41d00b505682a4110028b803c00fe07103401840a002f8003fc1f20e806082e016e0b505302800f004001b6002d00fa07902080e006a030012006400bf20c906082641280188003f41f20e807083541700788003e41e80e80708354170078ff07e83e41e40f107783a01b00d705101e3f41f20f106482b40e1fe0f907883a01a00af0385e01f007f03c81a00b004101b80a6900c803401840ae050024801e9c0ce03f81840a004f02480bc00f7807c01f40f207103401600aa037bc03e010007d03c81a00b003701ac001fe0fd070835c1aa060b0038010006102f01640aa0500107f83e41c20d505b82d40f16007001f40e206102b81540415406a01d00b805702a81100297007803bc100071034014005f6007002000c205e02480663009802c00dc04001900a0022900c803401840aa050024802000b6007002000c205c0280124033648afa0e106482e0128018,0x1aa71a4319ed1989192518b5185f17a0173c1697162615b51551152f14be144d13b5135f12fb12a5124111f811a2114c10e91093102f0fbe0f4d0ef70e2c0d600d070ca30c190bb60b2c0ae20a7e0a2809c4091f0895084c07e8078406fa06b1065b05ea0586051504a4043303dc036b031502b1024d01e90192012e00bd00590000) else (0x1ec0de06c035c14e08702b7f83f41f60e1050824bfc1c20cc06302bc09c04cff07e83b81bc0d705b82bc0fd7007803841ae0cc047021c10007f03781a0099ae0c905b8298144092047021e500fd06602f41500790340130060005f006601840a3ae0b804c8250110041010ec035414009904b022006a015002ff833c16e0b0057829805d2805401a006e03001480900116007001f40c20550248107601a80b805a026412c08804200600296007001fc0c205c02c01400415606b01fc0c205802b811806e016e106d02d41600af056829014209c04900b3b01ba0da05802b414809e04902300595a01ae0cf05b82a4144092005001bf41e20e106f036c14009203074035c1aa0d006482881240880247403601a00c906303101440928003f41e80ec06f837013c09c04901f2000e106c035c1aa0d005d02781380920307f837c19e0ba04e024bf41b40bd0568278125fe0fd07a03b01aa0c105e827812407cff07e83c41c20d8060828012406002074035c1aa0d00678324144092042e803041600a204c824811c08cad00c9063813c08e00aad00c605b82bc132088005001a88132092044ed02e81420990497402e01600af05682a414409201456806b833c16e0a9044002800dd00d806b83541920a205082480910006f83741820b80580280124040ff07e83ec13c09c0495680a403200d005802b81540a00490050023841be0cf05d02701250007083781b00d506802e813c09203056809402a014a06801c00dc0600290055680a082b015006c01e00e006002f01680a404800aea06d033819605b027ff83f41c20df068030417a09203056800500180095a009200a004d6801480280135a003200a004fe83681820bd04f024bf41c20dd05d0278125920a20490226b40210014004ad0086005001abe024802400ae805c02c01520a60520288125b40c105e82d413c092a90510248113fe0fd06d03041700b50580280138092a20490218109b40ba04f02701253405a01d008203b01c00dc06a014a703380fe057028013c08c02f,0x174916f316aa165415f1155914f61478144913f31383132d12c9127211f511911120109610190fa60f430ed30e700df20d670d1e0cd50c580bdb0b6b0b080abc0a560a2709eb097b091508a5083407eb075e0715069706170570052704b704850453042103ef03a6035d032e02fc02ca0298023501ec01bd0140011100d500640000)) else (if page < 38 then (0x2300d7068832414c08701c00800320140044001a20c105c010007f1804c00dc06a02000c80500100078003841ae0d006782640c1700b405802b01520a60440210050024d70578298132087023801be41aa0c104c822006a015002cd016807d03a01040700350190052c00f007603801b80d4064821410007d03081600414806a033019008703401600a004c024fe83c41820be05e02e01600a0bf03f810007f03e81d80bc04101dc001f20ed07503a01b00d705c02880f14106402600f206802c014009204100c802000be00ae04001c409e04d01f00c005e02d0156e03601980c904281f40f207502656809402a00f2068024811c08a04101c00a4014008fd07c032413208703cdc01e007d03881a00a0041016cd016807402080d405a02900a5001fa0bd05682000820380180082500b505682940e204901c00a400b5a02500a8038812408e04501c00c005200a8003fc1fa0fa07c83d41e20ea06f02880fd5a023009802c011c07003501000640140088003041780b005482640815a023009803c81600ae04101a80640155a02500a803400dc05a02900c802ac00df06b833c10007f03081240334806401a00ae050024806400fc00a2030010804400600246013005502480dc04001900400169c0ce03f81c40c204f023003a5c0bf05701c409e037017801ec208602300bc052016004001fa01700b505802a414c0a20490217e41aa0d0064826411008503881a40537806482640f207603a012407002900cf582bc15a0a604701bc05d2805401a006e03001680a400b920c605b82bc12c087d606701d80dc05e02c015c09e04601c006402c0140047f83841be0d80648310110086024011be41a00c906202a41320880244001fe0fd07c83781760b703f7e83e41ea0ea073028a000ff07e83ec1f20f105c02dc1440780387c835417009904b022010a018b003800fe06102c015c0a0041ba057d051008803c01cb2457d070835c1aa08501b805c00f5a02500a803400e005e029006802ac915f423009803c815c070020004001f841920b705a828813209200c5b82d414409904b8254125fe0e106e03601a00a00304001fa0f1074034015a070f907503901bc0d806b831814e0a204b015bfc1fa0f907883a016e0b503c4001fe0fa07b02dc15e07e037c001fe0f907883bc1d00d806b83541440788003fc1ec0ee06f037413c09c04901fa000ff07b03b81bc0bb03f5201a80cc064021c0ae0500248118032005,0x1bee1b631b191aa81a5119d4197e191b18aa18051787172416b31635159d151314a313fc13b3134f12eb127a1209117c10f11064100d0f8d0f1a0ea90e450def0d7e0d1a0cb60c520be20b650ae70a910a2d09e4093308b6085307ef07a6071b06b8065406080595052204a2043f03e90393033c02b2024f01eb016000e2008b0000) else (if page < 39 then (0x70032414808c042818006a01900acd016807403501980c805a02100f007003701a809004401e00e004801518068832414c08703c81800700370100053e41920b505682a4110028b8814009a03000e806401c008e006f81800be04fe006a832415a0a9044018006a01900ae883240c0018ff07e83e41a20c905b82bc14c0a204c81e005dfe0b705802bc14c08e03881bc09ff00f007001e40e206e03401600aa05002080d7441920b805201e40d2060a703380fe07102d814009e04d0077f83c81de0e4057828a000ff07e83e81f20f607a83981bc0ab05101fb781b40be05d0280138096049023ba40e20690247f83e41e80e806c02e00f1fa0f9074035418209903c7903581a605b02be8832416c0680300060010006d4066031414a055002dc01e007f03881a009e041d1064818009348034015c0a004f0248110032008ddc0a905282140e2050026810406a03001000380115a01520a7017809c015648afa11804c01e40b004100a0023a01a20c105b82b41520a204900a3fc1fa0f907403541920b803c7f83f41a20c1054826408002efd07c03441920b5054828813209203c8062f010107c01f40f206802a80a4033aa0c9052023010a0158c83f41e00b0056829011808003881a009a04101c00c0058020e106a82dc16a099044021e320f803c81d80e205501c00d4033fa0e106082d4152040fe07e83841a00c90568290140099049023010a08103c818008202c00c7b83d41de0ed0517c83c41d80e10680324160070fe07c83601ac0d4066032418a0b805b02100f0057024fc83401920c40548264110079014d801c008003b81840b805802b811fa01b00d006482e01440a004c825c1240880240063a01a00c906202200d2057023801ef01600aa03e01c00d404001e40e806102e01600ae05502200e2f01600aa03e01c00d404001e40e806102e01600ae05501c0053a01b00d0064828812e0950490122c915f41c20c905b82d414409200c7c83c41c20c905c02c015e0a90510124053fa0f907403841aa0c905c01e2b4046013005802b815407002000c802ac915f41d00e106c03401920b80510248090018ad011804c01e40ae05501c008003200a8c02600b004101a8064010005ff07d83981c80a204f02701259c08603f81b80ae0500278098032008003d922be95a023009802c015c0820370055801c007103081600ae04f020e3025811c08804380a404f6007001c40c205702a813c083d00c105b82bc1520880145801c0080030815c09e019,0x1c771c071b211a961a4019dc19a0192318f4185d17ed17561700168f164615ae153e150f14b91463142713c4137b132412f5128411dd1191111e10ae104b0fe80f5e0eed0ea40dd80d820d110cc80be30ba70b440a930a2309b2090e089e07d20706069606230599053604b6041c039c033802d5024b01cb0167011100ad00570000) else (0x3f41f00f007003441920c105e02e41600ad05001a00c0050024010005e02cb2457d08c02600f205701b8064029d00d1064831816c0a604f02601080600120053a01c00c906202d815c08403c81b80c004d02400f8070030017809804801900a003b441920b90340180080029d106482d40c0040d10648180073f20d10648182320d1064821410006803001040700350187002d412a06000c8057fc1f20b805b82bc14c09601b7003601800790300167c01c00a804001c40d0060028013c07003001780800115c0a004f02080dc06001f00b003001128054029407003501800a404c008ddc57d0a7033814407f038814009e04d02100e804401e00e003a300d705b825c07002000c8050010007a703380fe07102b814009e027003fe83e41d00d706482e016e0788c015c0aa04101c00d4032007f9074035c1920c40438123f41e80e8072831016a0add106483140c1410540260070030014809804001900b002000bfa0f907403601820b503c7e83541a20bc04e8252800e00688298100071037818009e04101c00c005c020d106482a414e0870300104061d00d1064829013206001a80a000ffe0df06b82e8138092b803c00f20710370140082029fd07403801a20c105201c40c005501a80a004001900a003801800797038015c06e030013c07c0300157e0344192060e0054029c0c005702780e006002400c8013801a20c105501c40de060027f003441820a904381c40de060027f403541a20c9054829010a06001a80a004000c,0x114a10580fe50f4e0e420dec0db00d810d520cc70c7e0c1b0bd20b210aa50a34096608e80877081407b0075a070406d5063d05e7059e04ec0489041903d0036c0294022301f4016a010700970000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2534 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (9253+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9253 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9253 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9253 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9253 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9253 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9253 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9253 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9253 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9253 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9253 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9253 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9253 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9253 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9253 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9253 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9253 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9253 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9253 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9253 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9253 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9253 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9253 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9253 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9253 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9253 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9253 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9253 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9253 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9253 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9253 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9253 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9253 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9253 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9253 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9253 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 9253 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 9253 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 9253 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 9253 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 38, refAt (2496+i.val) < 9253 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2534) : refAt (i) < 9253 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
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
          · by_cases hp28_29 : i < 1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases hp30_35 : i < 2240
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
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9253, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2534) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9253, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2534
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76b09c484dc40e8a074703a781dbc0ea20a2906a68290c0e7e1211046b81dec11a20785044a8222404fa027b03ad8122424760dc5020d811dc242a006101f780014016e078904a880ce4279100b7846c81d1c0ea2120703cb8223c099e0acb09e3402a6055a08d9046881e141e9e009303c680a2c277a078b002d809bc11b60f5d013384d4426be13c103b181dac277e139f09c481cfc0e8a074703a781dbc0ea20a2906a68290c26e2121d09088235c0ef60895044481f8c100600c7024484d1c24760767023b80b74024a00b708df80aac04fa0dc5020d8481c242a006101f7802a4000a0274805bc23640126078d03a381d440ed613bd03c583d3c00b6026709a884d7c11b60f5d03f18234411ae0a2903c281dbc0e9e077b03a281cfc2422137106a68290c243a13c103b1809bc018e134703b38049405ba080303e580a2c277e088f044180cf40576137704a882c4c175a0789011a83574016e0cd1006b8008c005600770751843d2055b08d9046881e141e9e009303c680a2c277a078b002d809bc11b60f5d013384d4426be13c103b181dac0e7e074503a381d3c0ede075105148353414861371090e8484411ae077b03f181d7c0f960803006384d1c0ece02dd009280ab404fa02ab019e80adc26ee0b1305d680cdc27160235075240ab60fc608d1046b8236c1e9e08d9051481e140ea2076f03a781dec0e8e0745039f8484426e20d4d052184874277a078b002d809bc0ebe009303c681dac04ce135109af83d7427820763006384d1c0ece0125004780b7427120489040181f2c051613bf09cf8225411120dc5020d8481c242a0061096e80014278a00770054809d6135e0869073b84f1c0406039f0568803860f12033904a8402a611b2009303c681d1c0ea2076b09de81e2c1e9e005b013384d4426be08db07ae81f8c11a208d7051481e140ede074f03bd81d140e7e121109b8835341486121d09e081d8c04de00c709a381d9c024a02dd03e58223c11060ff107518490c0f1200998116824e2012708d909de81e2c1e9e005b01378236c1eba135109af84f040ec6076b09df84e240e7e074503a381d3c0ede075105148353414861371090e8484411ae077b046881e14112a088903f18224c0cc20ba303b38024c127e0cd5025a84b340ebe11e7024d80a44100600c70047802640556027d013a8371408361207090a8018407de03c1000284f1c099e04d103c4824d4229202e109e48191c060e0c54804cc1f8c11a208d7046d83d3c11b20a2903c281d440ede074f03bd81d1c0e8a073f090884dc41a9a0a43090e84f040ec613bd03c58016c04de089309c481dac112a0093066a81d7c018e0661025a8126c23ce0f5d096682e8c0ece135109af8223c056202b7095e8272c1c8210f50961801dc000a0fa709e484f1c012f04cf03c44023e1006029103e581ef404f612e308df8023c057e02c1057d84ddc01310093846c81dac11b613bd03c58016c1eba089309c48198417460767044a838d41e9e025501378097404ce135109af84f040ec613bf09cf81cfc0e8a074703a781dbc0ea20a2906a68290c26e2121d09088235c0ef608d103c28223c1112088303f1812240916048d08a2820140f7a027b006381d7c26860cf5024c8025c1c1e11bf05ba80a4c1c12138309c280f7c07de120709098304426fe002307f7802e427020e1f03fe828ac1cc200930823825a40c6600a906c084f240f1100c788a2809ec0f7a080503e580a44165211be803ac3a4c12d1005b846c81dac277a1389039f81d140e8e074f03b781d4414520d4d052184dc4243a135109088235c0ef608d103c283d3c11b6089503f18224c1a960661002d82af4127e0cf5097e8126c0912075f090d845141b4e07cb014881fbc0f7a027b015680adc15f61377074984e2a00b71389046c81dac112a089309a884ef40fc608db06a5838d40cc213c103b184efc0f16139f09b881d140e8e074f03b781d4414520d4d052181cfc242208d703bd823440f0a0f4f044782224110613c303ab82e8c08ee0767003a81d7c19aa049902448122c091a1145040281ef404f60097058880ab4050a02890149838242706138501f980f7407be03ef09038484c1822137f001183fbc270207fb03fe84a7414320a1d05108351c14460a25005c8016c1c3e0a2b073081f9c01260a310823818d4141208ef06c0835e200b70a29024484514100a048d002d80b341d2e0e2c805cc0b64058a00b900638038401a5009787a78236411ae077b051484e240ed60893044a8335409121145013d81ef4100a048d0245812640cc20ba303b3811dc1c6a13c103b184efc277a078b09cf81cfc0e8a074703a781dbc0ea20d4d052184dc4243a13510908823440f0a0889044181f8c056202bf015d80b04056a02b9057d825a41c5a0059002e8303425860f8109bf8008c26ee13c9056881e2404061391017a835740fde1367004b8486c05260e0906268315c07e6051504e040bd6016e0809065380bd401a90075846c84f040ec6076b09c481cfc0e8a074703a781dbc0ea20a2906a68290c26e2121d09088235c0ef608d103c283d3c11b607e303e580a44100600750244845140f7a027b015682ca6057e02c1015a84ddc15f60b2904b4401d61e9e0803046c823440f0a029103e581dac27121351044a84ef40fc608db06a5819840e7e074503a381d3c0ede075105148353414861371090e8484411ae077b044983354096a11e7003a845140f7a027b015680afc058202b709bb82bec27160b298047802661aba009780c8806640123081b00d3401d611b2076b044a8224c2712135109de81f8c11b60d4b0330812d423ce0cd507a78200c11a20785014881f2c2786075705d181d9c2782076309df81e2c0e7e074503a381d3c0ede075105148353414861371090e8484411ae077b09e581ef404f602ad015b80ae426ee00ad095e84e2c00ee0075072084b0c012e00990047802441ff60b2906c283984028e0f0c89e5c23640ed60895044984e2426a213bd03f18236c2795) (ReplayFast.packedGroup 2 0x9d60f1a078b016e81e140516026f039f81d140e8e074f03b781d4414520d4d052184874242202ab019e80c4405760951019982eb4217e0789011a81e1c0a420e7702678481c24260f81001184ddc024b0cd106ae4031e11b2009303c684ef40f1602dd015683d3c00b6026f046d83d7404ce135109af84f040ec6))
def a0 : List (Nat × Nat) := [(45,0xd106481a00c0040), (58,0x37715f42580ac05101b00b404201a80c005e02d011007803800c), (71,0x1bb8afa0f0067033015c0a204001c40a004f026810807c02f0168088032008), (72,0x14e06701b80ba05b028013c09400e), (73,0xff06883240c0040), (75,0x1c00c9063821c0c0056), (76,0x7f033810007f03b01c40ae050027811807c00e), (84,0xd1064818008002f), (91,0x3a01ae0d106482d814c0980420180048014), (92,0x2d816807903980f007003701a809802c014), (99,0x68832416c06d030010007c037), (112,0x2320fe0700358100076038818009e03e), (146,0x37715f426c0b605101fc0ec05a02100e006e0350110078038016), (314,0x7f03e01e00e006703241880b603881b00d2060028013407c03801b80d4060019), (342,0xd106482b80c0040)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1017980b6424060e6e805fc2364277a078b046d8016c1262137103ff83d3c100e13bf09cf84e240e7e074503a381d3c0ede07510514835341486121d09a88484411ae077b046881e14112a088f044481f8c02461207090983e04033203c5001184374026e02b105308383c017e07bd03dd84d7c04ce025d012a842f426d2075b055384504087213a102cc8451c22de0e6103af839a414550123804784dc400b607ff07a78201c277e08d909de81e2c26a20895044784e5426f602b10091802fa011f08d909de81e2c11b6005b049884dc40ffe0f4f040384e7c2712073f03a281d1c0e9e076f03a8828a41a9a0a43090e84d44112a088f004981d8c011e13b900cc81e24240e12dd09ca82c2c0247135f0133841cc2179009389b88016c0ffe0f4f0403823640e7e074503a381d3c0ede07510514835341486121d046b81dec11a2088903f18002c000a0787060684cf41f02134c8047c23640126078d09de81e2c11b6005b049884dc40ffe13bf09cf84e240e7e074503a381d3c0ede07510514835341486121d046b81dec11a2078507a781d8c27720199090384854099e000703c3814840bda0e7700478048c0255019981e28304a02570807044a81f8c1126012b009a804c4206e06610243804be08d604b68095c28a4228a07bd03a781dbc0ea2013b0506838b40f8a079f09614048e11b2076309de81e2c11b6005b049884dc40ffe0f4f040384e7c0ea20747044a8223c198a03bd088282ab4240e02bd09ca842f4017d008f846c8024c0f1a137103b184ee4011e07f309c48124c277a078b046d8016c126207ff07a78201c277e073f03a281d1c0e9e076f03a8828a41a9a0a43090e8484411ae077b046881e140fc600bf015e80ac4057e013308a3845bc02360d5d03f78048c228a07bd013d839ac1f8607c50094c1e8425850123846c81d7c0ec61371002d81ffc1e9e080709df84ef40f16139f09c481cfc0e8a074703a781dbc0ea20a2906a68290c243a088f04418224c220a09f309038485408de139506e48436c1e0e07870063c4e64240900bf846c84ef40f1608db002d824c4271208d703bd83d3c112a088903f183f4c1db6027d055381d6a011f08d903b184e24092613bd03c58236c00b60931039f81d140e8e074f03b781d4414520d4d052184dc4243a1211046b81dec11a2078507a781f8c11260661023583314025e0f2308a28023c0ebd0093846c84ef40f1608db002d824c426e207ff07a78201c277e139f09c481cfc0e8a074703a781dbc0ea20a2906a68290c243a1211046b81dec11a20785044a81f8c112602dd008e8024c1dfe0b1107bc807e422920203015e80cf4062202bf03c381e24133e0aed0246817bc158e00bf03b1811ac018e13b904f984e640a1611450904815640f7a027b0735841bc033100c7846c81d1c0e8a073f090881d3c0ede0751051483534277a078b046d83d3c00b60807049884efc0fc608d103c28024c1dfe114903c482c4405620fd509b881ffc1486121d00238008c018d00bf846c84ef40f1608db002d824c426e20093016e823440f0a0f4f040382c4406220aed03ff80474277e02bd04cf81d1c0e8a073f090881d3c0ede07510514835340fc60eff08a481e2405620fd5052184874017e12fb0063c43d4272a12fe8049c016c023a08d909de81e2c05ba08d103c283d3c051608db049884dc40ffe080709df84e7c2712073f03a281d1c0e9e076f03a8828a41a9a0a43090e8235c0ef608950447822240fc600930099804dc057a030b08df80aac0eb6027d055381d8c217e078709b982fec0f120521073b84ed4099e00490054c008c24250093846c84ef40f160f4f013384d4426be005b008e80b7411b6093109b881ffc100e13bf09c481cfc0e8a074703a781dbc0ea20a2906a68290c243a1211044a8223c0fc6009309038485425ba112f09ca83f8c080a03d703b18001400c2137b005b804dc01ba078904cf8452400520c45074c4024e11b213bd03c583d3c04ce135109af84dc400b607ff040384efc0e7e074503a381d3c0ede07510514835341486121d046b81dec11a208950447822240fc60e4107c0845040046076309a6842f4186a139309bf801e4179200dd097d4016e11b213bd03c581cfc0e8a074703a781dbc0ea20a2906a68290c26e2121d09a88484411ae077b046881e141e9e08db044781f8c0ed6005b09af8099c1eba026f004981e34051602ad098181d9c018e01230094802a41f0202b5009584514237e02c109bb84eb202571371046c8223c0ed60f4f09a88016c26be13bd03c58099c11b60f5d015684c0c0ece00a907208008c056a08d107c08214427120893044a8024c0f1a00c7009582af408ee02dd03c280a2c04de13c103b184efc273e073f03a281d1c0e9e076f03a8828a41a9a0a43090e8235c0ef607e3024482f3c077e000d085e83964261a07890070839dc24860aef08df83f1c055500e183c58080c0a420ad1099b81e1a015308d9046d84ef40f16005b07ae81dac27120893044a8024c0f1a088f07a784d4426be0267015684c0c0ece00c7009582af408ee0123016e802a411a2078501458095404de025d09e081d8c277e139f09b881d1c0e8a073f09088285419d20a17050d81d3c0ede0751051483534148608d703bd8220c0fc61207090a80f6c000a10bd057e8265c00c208e70268802dc132a0e77055b84f1c0f12040b0101826bc113a13c90116828d4067201af00f080ac4060e11cd00ed8351c1726082505118289414620a2b070f8383c0fa60e0a8063c23640126078d09de81e2c05ba02ad07a78016c04de08db07ae84d4426be13c103b181dac277e139f09b881d140e8e074f03b781d4414520d4d05218235c0ef6073f046881e14112a088f03f18031c04ea07df040282d7c0eb60477015a8481c242a03db000283e9c016e00e109bd40ad611b20f4f040281d6c0fa607df03ed8236c277a078b002d83d7404ce135109af84f040ec6076b09cf84e2426e2088f072082f3c077e000d09c084e340f0d) (ReplayFast.packedGroup 2 0x1e60fc60f4f046c828a411ae077b039f81d140e8e074f03b781d441a9a0a4309b88487400b607ff005f81d8c100e08d107c084d341c82002304288023c277a078b046d824c4277e139f09a8848440f0a0895044784d7c04ce025d012a842f427260079097d82944019602b105308490c02be0e0f03dd839dc0f12))
def a1 : List (Nat × Nat) := [(45,0x6883240c0040), (60,0x3441920a904281a40c0037), (71,0x1a20c9054818006e015), (73,0x1a20c9054818006a015), (84,0xad008601b806402e00a), (95,0x1a20c905a82a40c0037), (99,0xfd06d03541a20bc05d0278128092), (148,0x7002880c0045021008802a006), (151,0x80030417c0bc05a82c01520a0), (204,0x1a20c405a82a4128085)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1035039e848840e4a06b30390811e41186062b096080afc0c5211df03bb849fc0cf60677033f81e040bd2072303bd832d40efa076101278277a059b1035039e82f1c0e8207430908828e400461213043182d8c099e052d091181c4c01d6071d05de81b640e4a074d090b8488417e2060302fe83fdc0f0606e902c980b342582131103bb81d842366095909cd81d640cf60677033f81e04021a0df303be8334c04ee028d048d40b360dd2074d03a18485c0b260b89036a8230c10a201190389803ac0e3a1035039e84884067200dd006b81c5405e60897092a830dc059a07bf081f8291c1d8208a10438812dc000a0c3d030d8110a05e70783046884d440eea0353079440b360b26085103a681d0c242e0897061b81efc1e260a4709bc80b16000a07608160c2f1c0e82073d03a18484414720bbd081a848840ef20b6300f7826d2057f059303748101205770bf1093481d52057308d109ab8236c11b20775098481df2056f077d015ac0d7c16d207588159c242c0c7a05f28158c43dc0e86074d090381dcc0eea0f8300a9847dc14ba02ad80a48061204fb05dd021a82eba04f70153013ac13641391026b81358099422fa077e812ec1df41f8a11b1056981dec06a20c6a812ac1a540809025382aa826aa0407081304b04076e06c2020504b54007e03da07c7000f8087414d2004880d3c15342041011183da801640142010500888364c236d0197892582f62032b00e308b140646226612f680a3c205423d5012b83b881d24229900618029801841b99012383db8094c028e0197041a829220203006101e681d4a01c3081103e58200c14c500bf83f78235c097204c90913813d2016f038d04de4024e01020b1d01e980f5420f9007983b080f4c1b9d005b846d8234411b207e307a781d1c1452078503a881dbc0e7e074503a7835341486135109b8848742712139f09de81e2c277e005b040381ffc1262007903ab83d742766075f00498481c242a12dd005b8015c01020139004680acc21b60b1108ad81e1c0f1a029309cb82db410d603ed03b3830640f120521056f82702016f08d9046d84ef40f16007907ae83d3c00b6080709df81d5c11ae077b049881cfc0e8a074703a781dbc0ea20a2906a68290c0126121507ac81d6c27121207096e84dc40ffe121d0908822541112133b005b8020c01020eb703cf84bfc008e1349001b81e22012708d9046d84ef40f16007907ae81d5c00b6093109b881ffc1e9e080709df84e7c2712073f03a281d1c0e9e076f03a8828a41a9a0a43090e8235c0ef608d1044a8223c111207e3072083e041cd6075b004983044267600b7004181eac21ba076300068011c1faa0048805bc201c112a088903f1804e4056612d7058a83f4a012708d903f183d3c00b6080709de81e2c11b60931046b81dec0e7e074503a381d3c0ede075105148353414861371090e801e41eba07ff046883e041cd6075b0720821440f2a078509df84ecc0ebe075709c48225411120883044980f2c163a03d103b1804e4061202b3057884b5c16220fd308ad81e1c0f1a027d014984e5c1b46041d0782801c40846138703c484e4418ae12790047c23fc1fe9007989b88016c0ffe0f4f040382364277a078b039f81d140e8e074f03b781d4414520d4d05218487426a208d703bd82344112a088f03f1801e40ece008f07c08024c26be0267061a80f14269a07628049c234411b2008f07c0801e40ece13bd03c58236c00b6093109b881ffc1e9e080709df84e240e7e074503a381d3c0ede07510514835341486121d09088235c0ef60785044a822240fc60e6b03ad80efc1ea2009301ec80f9407c6075f01488362c1b4a02bd016080adc26ee1037008b80484023e12d70058835740f1a041b0208806440b3e05c900d38354c26ea0c568049c023c111e139f046c81f8c1e9e005b040384ef40f1608db04988235c0ef6073f03a281d1c0e9e076f03a8828a41a9a0a4309b88487411a20f8103ff839ac0eb60bcf004982224271203bf09df8225426760e41003c81d9c242207850449802dc1faa01f908a48080c276a004703c381e2409120deb022f81eb419ae027d02cc8167c241e078d02738160c1ece0d4509ba81834188d00b780478223c273e08d903f183d3c00b6080709de81e2c11b60931046b81dec0e7e074503a381d3c0ede075105148353414861371090e823441f0207ff073581d6c179e0093044484e24077e13bf044a84cec2422078509a483e44166609a303b181e1c05fe136b018580a44272d00938047823640126038903b14023e11b2007903b384ef40f1608db002d824c426e207ff07a78201c277e1389039f81d140e8e074f03b781d4414520d4d052184874242208d703bd823440f0a0895044181f8c240e1215096e84e5424ea07b703c484524011e0f4507e881e340ebe04a305b6838241bc20ba901588184c2596004503b1800b41fbd008f846c81d1c0e8a073f090881d3c0ede0751051483534277a078b07a78016c100e120709ca801e40ece0883093a81e2422921389096e8290c242a08db049884dc40ffe13bf090e84d4411ae077b046881e14112a088f03f184d7c04ce025d012a81014225e045903b18001425960a0b015880c1c02020107070782e4c1cdd0079846c84ef40f1608db002d824c426e207ff07a78201c277e139f039f81d140e8e074f03b781d4414520d4d05218487426a21211050a8235c0ef608d103c282254111e07e30047802fc0ec60079090384854272a07b709bd804dc019602b10183829841c1e07cb09cb8456c237e02ab09af8097404aa10bd03ad80f0c1ad20a4700ca80384016e078905c98387c14560e61072f8041c14c900b789c482364277a078b03a381d44240e12dd04478220c15b200b68070c1d1c0e8a073f090881d3c0ede07510514835342292020303c48133c1ced0079846c802fc0ec6008f09de81e2c11b6005b049884dc40ffe0f4f040384efc0e7e074503a381d3c0ede07510514835341486121d07208008c00f213bb08ff83f54008d) (ReplayFast.packedGroup 3 0x67b0bbd011f84b1c1dde0be4819cc1e0c06aa052d081a81cf42442067b046c830fc1aca077d03ba82c24051a0561056640afe01d604cf06b98164c0a5a0bbd03a681d0c242e1035039e8488417e20d1501aa80c44230e004503cc826bc1fe20ffd044081dd41b9602bf07ed40c46177a017b00fd805fc0ef6067b061f8439c0ef902f583c1814b4023a0851054b80f6c060e0867017a835cc0b260bbd081a81cf42442074103a18484417e20bc7096081ddc26161311093f81d840bd204710318818ac06aa116f039b83bb4049e077509638415c0ef5030785f8805ec03f601ef00b781dec24fe056102b3841c40ee902f586b98164c0a5a0bbd03a681d0c242e))
def a2 : List (Nat × Nat) := [(15,0x4f01840ae03e01c00dc05e02000f8064028008), (45,0x344192060), (48,0xa8052821006a025), (60,0x1980a502600d004a004), (71,0x1ee0b6054029c10c026), (73,0x128054029410a06801c00c0052008), (91,0x6a82d40a804201a0088038015009002800c004), (95,0x3b01d40d5066832418e08c043816c09e04c), (112,0x5840e204f0178080018008), (128,0x15a0a805280a004a005), (136,0x12c08003fc1fa0fa07a03541820b8056021c0f806c01a80c005a005), (145,0x2c20cc04201940b80500268050010005), (149,0x7c02100f0004), (163,0x14806401e40c20580248118052008), (200,0x1700b405802b01520a60440210050005), (202,0xa0030008203701a80bc05a020), (203,0x4001fe0fd07d03d01d80d5060827812407c), (211,0x3fc1e20e106d83601aa0a0), (237,0xb003800fa06102f016c0b0041), (257,0xb003800c205e02d816009a020), (297,0x1aa0cd05e028013a094), (298,0x1d00c105c02c01520a604c8220082019), (302,0xb803c01ae0cf066028013207f034013009202f), (309,0xff06b833018209903881a4098049), (314,0x3b81bc0d7067832809c047), (317,0x7703781ae0cf065012408e007), (318,0x7d03e41ec0f306902f416a095), (342,0x14806401a00b2055028012408c008), (344,0x3381980c804301a00aa050026009802c008), (345,0x3ec1ea0e406a02f4168074), (346,0x3c01980ac03e81c40d0050026010404800c), (347,0x1e00cc05601f40d0050026010404800c), (348,0x16006883301920b603401600ae04c0208060010006), (349,0x94033015006802600dc048008), (351,0x4601f20f406b83301920b8054829813008703f81e009804902080dc05e019), (352,0x3581980b604c01d809804901f00e006e026), (354,0x1980b4026006402a005), (358,0xf907b83301920c105c029c14009803b016009804902080dc05e017), (377,0x5f81fc0d106603240ec04c024810406e02f), (378,0x2300fe07c83d81ae0cc06482a414e09804381d809804902080dc05e019), (387,0x7b03601ae0cc06482b814e08703f816409804901f00bc04c019), (392,0x8083e41e80d8066032417007f03c016409804902080e005e019), (412,0x2020fe07c83d01cc0e106b83301920c605c02b811c078026012408203801b80bc04000c), (414,0x5801d60e006b834019e0cc063023810e08003f81840b00500270130092019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd15061f80c440cf6067d03be80aa4215e075d014782cc40ee903e5807581cf4206a121d05de804e417e20471023981d54137e0d0b03ae8484c2446032182678416a063305e90075814c4177a033b03a681d0c242e0bf100fd807f403ea01ed04c28495c0eea08db03be80db407c6046d018c818bc0c1205fd07aa81e0a06330139039e840d4243a00eb03a681d0c242e1257044480cec130a077502f48236c0efa03e3023881d5407de046d023980db411b20895044183b5c177a024f030e80c640f06098303c080c84136603e501f9c0894048103ef83a681d0c242e1207087b82c1c156a006901f6c34dc0eb103e5826782c042745032183aa81d340e861217092b8225411120883091b817a401d6073d081a8487402720b2506e78255c099e13a3025d80c84079605170765824a4009e00570026815c40a020759083384814091e0af48190c1d540e7a1035090e82ef40276013705f881d3400560867002384e740012079f03cc801941fb2075d062184d941a760d450206810541a460758818cc03ac0eee077d01b681dd41ae60797039e840d4243a0bbd015e8093c17e2011d01108247c18ca025704d980c640c96064903268330c1772002b09ce40c660eea077d05f880af4123e0b75041680a2c067601b103b681d2c0d060335065b80c84103e083d042582a2c13c20a8905438084415c207e500d680c64200e0637031c83faa07c7077f01b6834540c560619030481e0c07bf011d04ee40f4e1ae601f1000381ddc000a0761039e840d4243a033b009b81d340e86121703a084844178e03d309858283c1832053d03bd81dfc0b26047102f48381412b21157061f818ac0eea061903c081df405da0783008e80a2c07af022d05aa40f4e1ae601f1000381ddc000a076103cf803ac0616024f03a681d0c242e0041029d80f4c10d20ce703be80f5c0b260b9f03bf80d9c160503d783a681d0c242e04ed07028016c11b203d5898481dd207a7053b023781cf4206a121d05de8093c0272074d03a18485c17e210d7077481dec11260f5707fe81dd426120c0703be80d8406d20371089581e0423ba077e80f8c35cc10a200eb039e840d4243a0bbd009b81d340e86121701e980f540ef2002900f482fec12f201f1002381ddc0efe077b002d8164c08fa08b10275832c41c1a0eb904348435c0ec2004f075d82914117a096481eac03ac0e7a1035090e82ef4026e04cf01eb82b6c07aa0ab681ebc04dc177a073d081a8487407a2107703be80f4c01d6013d03a681d0c242e075d01e68361c0b2603f703ba81dfc1ffa0fd501eac00ac008d03d3839e840d4243a0bbd009e804dc0e9a0743090b8461c23fe0397001481de407a20adb083b81d74079a077d01fb8361c1ffa077481e8c14c40a5e118681e6c1d740e9a0743090b841dc130a077d06c381dd207970bf10043833841f32075c81e1c00a40ef21035039e8008c242604cf0911800ac01d6121d05de804e4026e074d03a18485c17e2003d00028001c0f3e079903b081ddc071a052105cf80e7c0efa08db077c83b4c24ae077f0506817a40f9a0ea30036834e4010e075d02388035a073f0139039e840d4243a002b00118484c2446002903bc8133c0f3e038d05cf8001c0eee052103cc82ef40e9a0743090b82fc404d20985081581dd41a720bf503ae40e3617e20081070c82adc1685026582a381524230d00778146804f40e7a1035090e804840e9a0743090b81d54117a123b02028100c1bca134b01df80f0c2426122304e58274421e6000503ba81f3c11a20c370522401760ec2074d03a18485c020a12d9006281d5400ba0b86802fc03ac177a0121081a81cf424420bf1017380e7c00be038d00998274c22d60f6f060080d540f02077b002d81dfc0efa128f02a08455c0eb20d1f03b04017e024202e701cf800a403de00eb05de81d340e861217081a81cf424420bf10032801cc00ee075509098488c080a0a01020382144117a077d07e2840b40eb20c0108738017c04ee013700f18099402e20177075e81e041536077f03b08151c0d761157093081dea073f074d03a18485c0e42039f0032801dc0eaa03bd846181012071b002900f7803ac026e014101c682a6a073f00eb035981c7405810339839281c7c1eed02bf850981df2045305f503118188406aa078101a8808a403f6077b033d819d40671022981a881d340e86121705de803ac0c46062102fa81e04059a0355008c840d40e7a12210114800a405ce02bf009b80504008a038d83568034206a3081507e28092e0cea077a8114c1d340e86121705de803ac0c46062102fa81e04059a0355030d840d40e7a1221011481acc0e26067b033b81dec0efa028d01a88277c0ec205e903bb843542372024b06f28488a06a3077b038981acc0ef20119007582ef4206a073d0910804dc027a024f00228272c24ce023f001581dd40eee0723064c408a60ef205f503c080d540c3606210311803ac177a1035039e848840e9a07430502804dc049e0339033a8236c0ef61267011f832540452077703ba8491c0bd20c9906e78255c0ec20395098840ce6177a00eb050280af4027a074d03a18485c059a1035039e848840efa102d01468439c04ee10bb00bb81d640eaa08bd091d84de4080609d106f281d84077e03c303e7841a4244502cd8032801dc0eaa040504998230c117a077d07e282bcc205902bf82fa81e0401d60bbd081a81cf424420bf1009a804cc021206b3038e819ec0ec209b503bd817a40046077708dc8488a01af01190075814b4177a1035039e8488417e2062b068a8181c0c1205fd03c180d540622118700228008c24461311000481e7c0ec202bf03aa8019419c20139006f804d4026600d7008981c54088502bf85de840d40e7a12210075834540a5a062b02fe81e0c0622004500118488c2582077708c381e64242604cf0428800ac06aa060903018046417e2074d03a180afc156e0a97043180ce40ef60fb303ba8234424aa04bb084280cf4049e0133025880b32067b077503bd820540679) (ReplayFast.packedGroup 3 0x17ac04dc0e9a0743090b82fc406721213091181014084606c9039d80b74230e004503cc800ac07860bf703aa81dd405ea0ffc8211c1cf4206a121d05de804e4026e062b08bf811c4230e07550208c1e7c19c10405881a81cf417e20bbd090e814b406721213026780d540452033b0127804dc0e9a0743090b818240bfa061d030f80bcc01ae0efd01ca8421421ae0ee903bd821fc192a033c819cc03ac028201370011801cc008a03390356845fc0d8e0e868201c17f40f060bbd03a681d0c242e077b064a81dd411a212470262821e412ae04f3019e812ec210903ef82f4803ac177a02bd05f880c6403fe017f00bd81dec07ca))
def a3 : List (Nat × Nat) := [(46,0x9a03c41980c905c02d00e804c02080e005a014), (47,0x7403301920b803f815c09804902080dc05e019), (59,0xa083a01b00cc06482e015a07f038813008203701a80bc050019), (107,0x8c03e41e80e806b83301920b804c01e009804902080dc05e019), (248,0xa083301920a9043813009004101b80a4032014), (276,0x8083e41ea0cc06481fc09804902080dc05e019), (293,0x2020f907883300c004c), (306,0x11807c83641920370100064028008), (351,0x17007803300fe068028013008202f), (358,0x3e41d00cc05c02200fe07d026012408203801b80bc04e020), (378,0x2b405042020f907a03a01b00d706a83301920b503f816009804902080e006e02f0100064014008), (396,0x2820f9074035c1aa0cc06482d40c2059026010406e019), (400,0x2820d706482bc15009804381a00700300148080032005), (414,0xb003ac1c00d7068033018c08e04382000fe0580270130092019), (424,0x2020f90660144098049), (454,0x2500cc064831812c08703401300700370148090010005), (463,0x5041980c90388130070037014806402e015), (478,0x3a01820b80548298110028), (481,0x2820cc0648130082037014806402e015), (485,0x2500cc0648318150096043813008203801b80a4048008), (486,0x25c0e806c035c1980c905702a410e04c024010406e029), (488,0x11806c835c1920370100064028008), (489,0xa083301920a9043815c09804802080dc052019), (490,0x2c00e006703300e206102c015c098041), (491,0x17e07f01fc0fa076037015c09e03e), (495,0x2fc0fe04001fc0ec071030813c082037), (497,0x2fc0f407403601ae0cc05c01e00e20610278130082037), (498,0xa083e41ae0cc06482e416a068026010406e019), (502,0x4a01980b5056029410a04c01c00a404c008), (503,0xa083e41d00d806b83541980c905a81fc0b204c024810406e019), (505,0x160070037c10006102e014009e020), (513,0xb003e41ee0e807003601ae0d5066032415e08002c0130092019), (520,0x128054010406e02f0148054010005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x121d05de81de416c604b180f7801120933065b055741076111e089301a6c14fc14050245844a8223c171d0155811080d340489011383ec840d40e7a08db03b98488411ba077b06908223c0fc6089303cb835cc1c02079d008981d9408ce03930920812c402aa049b01288061c049b01fb02a580eca02270d7303cc838040f661035039e8236c0ee61221046e81dec11aa0d21044a8220c0fc60bf10089811ec08fa076903aa842a402720d39082e8126202270d7303ce81e640f6a0e0103ec82a4411b60773046e81dec1a420895044481f8c11260bf103a681d0c0962049b0127809340966011d0854804d40cee0113025b812d40f020d6f020e8109c16e20269091d81d52096b06770548840d40e7a08db03b98488411ba077b069081f8c02120761025a81ddc03e6020708de8252c1a260778825ac223c1126053f08ea817a40d6e06268259c2a44112a089303b482f440cee04b303c0843ec19e2076100628448405f2103303bb814fc0c4d04b1846e81dec1126034301a981e0417a20768824dc1dec04420cb5088f808fc0eee01eb06f8412660fb207cf03bd808840e7a076d03a0811ec08e6046703b4842a40ec20353009f806c4049e0c65011f835a402da0b0d00d282104103a029b07cf822740fd60feb04884124e116208dd044b4123e19c207548246c1df417e202a9085d82e7c174d00e385ee8038c01d20761062981d520917056b02af83c240eb9048984928425c06f612068236c17740bce13648216c09dc123609c4807ec03ec01fa062c8118c12841122087f0215810b40cae08ff0209808be119a022b895281912026301af03ba82f1c0e82073d03a18484411620a39045981da4115a08a903ee81d34206a074b04bf8480404560231010c808bc0f06013101af80d9c2076078103bf815041372121903f684a9c1cba0765050f842d40f1e1223051f81ecc1591013180d7804dc0ed207dd03ec81d040e7a0743090882fc40266013108a381fd408da0a3a823cc06bc026e077503bc82e6c178e0741039e81d0c242208b1051c822cc0ed208ad04548224410fe07dd03ec81f5c0f9e0bf103ae811e421ee0d430012823e4120208fd0528810ac1bda13a9081b848140f06013304e98157c20760781093e8312a08f3075d03ba822cc0ed208ad04548224410fe08d903a681d0c242e076d0516835240e82073d090882fc40e960d730435838040f660a3b023c80d7c06ce103b01b680d3c0f02077f03c1815041e12048782af82c6208f301af009b81f740fb207cf00998451c206e0e09021780694081607f90561411b60eea074d03a58047c147a0a3f03c78287c1cba022b04bf411ae0eaa026d069f4110e1176073d081a8484c24460f1503cd82f9c1df5043589888101e178a12228188c197c232902f5808480bce06b601348166c4884026e018f09678060a045311a303be4063600b2078303ae81acc0d920bbd05f88164c268a078105ff801cc0ec2018d08fc81de403de00dc80c6c1b2400b2078302c9801cc0ec20bbd05f881d740d660bff015e8093c01d6073d081a848740e9a0743090b80d440d9a061903328198c0ef6077d00fd832d40d7e00dd03bc83acc240e10f7025e80dec00460bcf07df81d6402e212da806ec04dc0e7a1035090e800a423fe0005002f401ce0a8e1093030c845fa00bf073d081a8488c1ae607c300398341200b3075d0359803ac177a018d006e808a408fa005f002c81de204530777017a81d840d6600eb039e840d4243a0bbd05f881d5400ca022903c082ffc068a0109082a840bc02e2004f0911835cc004607c30526408a60eee02f503b081784045208d9003b408a60eaa07770359803ac0e7a1035090e81dec22d60353040a804e4049e11830670826cc009e0dc1090a401de0d82115c802cc03740eee075d02a381b2401d60059011480c4400ed005982a382ef401d606b300c681b24086a02eb017a81d84023206ad03a681d0c242e0bf1039e840d419220d1503c081b1417fe01090166804fc028200d1021c800f4244600c503468013c00b20755072881d6200ef054703ae82ef401d606b300c681b24086a02eb006e81ddc05ea0761036581ab40e7a1035090e81d340e86121701a8808a406aa0a0500a08093c0676043901798484c24460851026780014186e0efd003b83634210a06c3061f81d640b2e077b04608332c192a05a503ba40bd6177a00eb0359806340a8e06c90239817a42126005f018880d540ef202f5050240376177a00eb035981d74031a00dd03b0811cc080e005f03bc4037603ee0bbd007581acc0eba018d035681cf4206a121d00058110c0ef20029002f80b9c23fe047d006e82b140ea90443822181f8c102a0dcb01a884be40ef504438005807dc0d720bbd007581acc0eba018d008c81cf4206a121d003b8236c0d86045f009b8110c23fe0023087e4117e17e2013304e98347c06aa0781094781d62088708db00058151c0e7a1035090e82ef4026e024f08ff8008c2426122304288133c1b1a09d703ac838bc118211a305f781e0406aa067505f0401de177a00eb035981d74031a0547039e840d4243a0bf103be83004069e028d0873804f4057a0de5085d805dc2426122303aa8214408fa0d8d003b81d62031b058d00c681df41f8a10e68203c11cc0d96075d02a381b240d7206ad0359803ac177a0bf103a681cf4206a0743021a81824080e0d1508ee8179c0f020bff00a080cec087202f309098488c099e0d59092a4101e0a8e075d023981b24086a0609030181b2c0d7206ad0359803ac0e7a1035090e82ef417e2074d03a180d4406aa0a05009c80504067602f3021c8484c244610fd02678001c24aa1355020381d5419c20b4103cd8363c1d8904078428804f408e6075d008c81acc01d6073d081a84874177a074d03a18485c17e2069b08d983edc080e0759070081df420720a4501468346c20590439801183a1a086b062b0114818a20847121d096081016008a033980118488a05eb02290296803ac0e7a1035090e82ef405e9) (ReplayFast.packedGroup 3 0x8150364807fc177a1035039e8488401fe026d028a813d41a5e030d012880bfc0a7b01c10931414560ef6034905de803fc0d920c1d03bc814bc04da069b035c8205403fe1035039e8488417e20515064a8462416d60775035f81e04098a12dd087b839d40eca0399028b8185406020e6d04be41456177a1035039e8488417e202470124809440092008300c481eac21f904f5840a807fc037e01c304fc8460a09730775036181d340d96065d02b6816c401da0e1b06cd812de11020a068076c19740e9a077502d8819641c360881071e403ae0eaa0bf1039e840d415ce0e0309094039e01ce00ed007581d840eaa133503b4412d60622077a8211c07dc084504b3839e840d4178e074103a1848441472))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x765018482d32061b0bf103a180d9406ae036701a381dec00b6078107bd81da40f06054302bc84b741d7e0ddb07688489421ee075503bc83d1c1bba07648128c1dec0692) (ReplayFast.packedGroup 0 0x34786cc849241bbe076103c181184194a))))
def a4 : List (Nat × Nat) := [(44,0x3e41980c905702640fe04c024810406e019), (47,0x2820cc02b81300920370178058010004), (57,0x7f83e41d00d506482d4132078), (59,0xfd07c83841aa0d00648264092019), (110,0x50419805802b813009204101b80d405e019), (113,0x6602b414c0990260104072037), (115,0x3f41c20cc02600e406e019), (117,0x94033015006802600e006e035), (118,0x7f83f41ec0f106f035c1980c903f01c009c04c), (126,0x8003e41ec0f406c0104072019), (137,0x3f81f20f1068833015e09904381fc0d204c01c00b804800d), (152,0x11907083381980c905081c40ae04c02300e005e00d), (170,0x16003f81c40c205c02c014009e020), (198,0xf906a83301920b805702a413204c024810406e019), (276,0x3f41f20cc06482b40e004c), (277,0x2000fd07d03e41d40e606e02f014407c), (279,0x4001fa0fa07c83a81cc0dc05d82ac14407c), (280,0x2000ff07e83e81f20ee06e02ec15e0a205081f80f802e), (290,0x3a01a20cc05c0298098028), (294,0xf905c028013209604401840b2049), (296,0x70033019209903f81e40aa04c0248118052019), (358,0x5680a0832013006802c014009203801a808003200a), (377,0x14003e81e408203e01e00e0060020), (378,0x14003e81e408203e01c00d4060020), (390,0x4001f00cc064826410207903881a0098019), (392,0x1fe0fd070835c1aa060), (412,0xad003700c805c014004), (419,0x10007e83e01e20e106c03301920c105802a014009904902200f2068030015409804001800a4032007), (422,0x7c83541700b5050026412c088), (514,0x15a023009802c00e006e02000c8028010004), (515,0x15a023009803c816006e02000c8028010004), (526,0x3e41aa0d105c02d4132096), (529,0xad011804c015409203801b808003200a), (534,0x78030010007d03881b80a004101c00c005a020), (538,0x2b4046013007902c010406e0350100064014008), (540,0x13605b01fc0ec03801b80bc032007), (545,0x4001e20ee06e83401980af053028011007002600b804a006), (559,0x2800f107403401980c003f81c009804101f00e006a020), (565,0x12806602a00f204c02480e005e007), (566,0x3fc1f20f507782d415e0a2), (572,0x119070835819c0cc064831c14207102600e005c00d), (579,0x4001fe0fd070836c1b0060), (580,0x1f20d806a82dc1440a004c8248110018), (581,0x7f83841be0d006602b414c08e044021c09802e), (582,0xb803c01b00d006603181100800370140098029), (583,0x12806602a009804101b80bc048008), (585,0x3c41c20b004c8238118088), (588,0x7f83f41f20e806c0354170078), (589,0x2c00e006602e014009904382000fe0500278130092020), (600,0x11804c015c092038010006402c008), (601,0x8c03581980980260124070037), (602,0x3fc1fa0d706a83300c004c), (603,0x4001fe0f1076033c11e070), (604,0x3fc1fa0f106b83301920990270130092019), (634,0x7c038010007903401840aa04902280e0032015), (670,0x2c00e003f81d40c205802a8140040015)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x797081a81cf4243e0a59052d8294c14be026903be819d4173e08b100bb82d4403de01d7058b8086c22750177881a81cf40f261215045882f740762037903b080df410a60de703bb82e7c0ef2055503ba8234c02ee0773013481df40cea0b5108f4832e202ef077903bb82e7c11620741039e81d0c2422074d05e384c5402ee0269013681df4187e0675016982d44231a0cb9011d82c5c2275055583bc81d84173e1035039e8487c11620bdd03c9848540f2e022d02aa832e405d202db05a88477c0c560675033d81e042066077d03b484b640516026903ac8325c0a4e0e4703b94155617ba0779011682034101e081103b981dec0efa067505c281634097a0777065c80b9c16a20541823381d920a6b052905a44149e17e211e503ae41456249a04f3890c8190a097308a90860402ae01561058823bc231c25d5038981c480de42691032f83a081cf40e86121105e38373c12ae12dd086d828e205df0741039e81d0c2422074d081a82f1c0a860527098e81de4177a131280e3c1ca417e5013383bd820040b62087903ae8048410ee10f70440843fc17e2074d039e840d40ada09c900e3804cc0e62072f033681c9c16ca0a0702be816140e560591048281d541f1a0d45090f8019c065e0c5b089c825f2038f077b0400816c410f2075d0090821dc21ee074303a68481c1102087f087f82344242e0741039e84844178e013901278071c14720fd5029780bbc207a0ed3063b8491c185a046183bb80cc617c207808177c2f1c0e82073d03a1848441472052f07ea843fc0e9a121705f880bbc19ce0f5304b781cec1d62076480e3c04e40ada087903ae821dc21ee07cd03a681d0c242e01c70365814bc18ee0ce7036880bbe1a7e075480e3c1dec03fa073d081a848740616024f009e804dc0eba0bf108f18010c008a0bc5001381eac0eca00ad030780cc4065e05170615825ac0a5a0d1903bb40076026e0bbd039e840d4243a10f708f181de4098a074303a68481c0fc6030b01278072c242e078302b6811840ef601fd040c80114178a0027000e81d940c1e05170615803b40a5a077703c08081c15c602c904b5840f41ce6030300e3820e41042084d06d580bba08c3013705de81cf4206a121d08f181de4098a074d03a18485c0a4e066b067983b4c03fa030e81f4c131406d2034b01b581dec0f060ce301f3c21fc223100fb839e840d4242600fb040a820341b960fc5019f81dec0992087701a5844640f0500fb839e840d424420137007d82ef4244610db03bb807fc0086079903d080114242609af01a480af4031e074d03a18485c17e2018905068134c0f9a0d6707f881d7407c203e703e581d940eea0b63054d8234407d2077d015f80d9c23160d6103c140fa60a420775046880cec049e074d03a18485c118a05910279812ec07d20dc706b082c2406ca073503c183c9c165903e98290807fc0676030b03a6816c40b7205a503c18351406960ab3073e81cdc2171036583ba823441b8e0b0902ec815bc0ef6036b048940d660e7a1035091181e640f42079f0909826bc177a018f009c848840e9a0743090b82fc4011203c301f483ff40eea0dcb09a782fdc06af106303bc40d26177a01370021804e417e2073d081a81d54010211e101a3c1e7c2445033f840a81dec1f8a0dcb04068205c0faa013705de81cf4206a122100ff803ec008a00430185804f40272074d03a18485c17e2030f09098488c0992087704d78436c0f3e111907f881ddc0f060535016f81b6c1c320755046280f841ace101307d282ed40eb902df818082b3c05be0f4103bc40c3e026e0bbd002280c2c178a11e3001381d940ef2052707a080c360c0e0f1c80e1c0c2c031e0139009b8037c0d9201ff06e581dd4177a0bf1039e840d40f620755013680204010602ff034681a3c04de079300a981f140f56121500c482834009201c303df80c26267a07768137c063c1b960bbd05f881cf4206a07b109098488c04de079b06c7409be1b96077503d8835cc1d8a07a309a781de201ff00ff017083abc1db2097d03cf801a4244501e183be8164413c501af80ab8365a01bf06c903668037c03c2026f01864037e0d9a06c900ff82ef4206a073d091082fc40eaa00ff013680c340efa01af03bd80d640692036903c081e0c0ed20d99096e827ec0ec210f703b2803ac00460069004680c2401be10b10024812e41b760e71095a406be0d9206cd03aa809b4061a077d046d803fc17e2074d03a1822c40d82054302bc82a7c0d7e08df018781e0425ba0cb306e98481c21ee077701a381da40696078306ed83b7c1da2056b03bc837541aaa0dcb07c183d1c2466002500d783e140eca000b003381d840eba0f17045d83a441d9e0d628187c22c403fe035b019f81da40f0608c706c48376c17fa076506dd81de40eea09cd00a880946061e10c480f0c1df411b606cd036481d0c0d3608c500f081dec21c208b102a1815e404a2078101ad81da408ee12348128c1b240d9a069b00f081dec0a8608b103be8236c0af208c502c88176417ba074d03a184b74240e10f7012881da406960783076f8278c0b52056b06fa8412c15ad0251835983afa03c3077d02c88231411b60bdd03a681d0c06b2034901b481e040f060769096e83b3c13f609e3023b8481c0eca075d050082d9c1b3d01af836481b34061a077d00ff82fc40eaa01af03bd8094406b2036903c181e040ed20d9904fd84b740ec20765087b839e4011a0b4c80d7c1d540d9206cd018681df411b606b900ff840d40e7a1221045881b040a860579054f8237c0d7a01af03c08156c06b6033f045281da40f060bb306ee8376c0eba076506dd8321a035f0543045881b240d9a030d03be8236c0d820579035f81d5403fe0bbd081a81cf424420bf103a681d0c25ba0cb30903843dc068e076901a581e0c1bb60edf0768815ac0ef20f830919800941d6a0e8b07c281d94035e01e1003382cec163e075d036384a22068f06c9096e843dc0a8606c1045881d540d9a030d03be82f7417e2074303598231c068d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf102aa80e5c126e03bb001f800f4010e00cd0525843f40ab3037f02f584b640ec1055583ae818a4206a073d090f822c417ba0bf102aa81de4223a0963068b8182401ea0fa5064d81d920aab1035039e8487c17ba0bf102aa8425c07260bbd00f7803d407760087000d833e20aab1035039e8487c17e207650176803a402320c9a811dc09a4227e133102ec4049e0e9a0b9f0134809b40efa08dd033a805dc0eba077905ee81f0c006a00670093400d6006a117080bbc22ec22cd012783bc8055c0f2e0b9f0136809a40efa0675031482374206a073d090f822c417e20a59052a805dc0f0609e308a9818040eba0765009380344015a00e902da83ffc0ed10127808c8049c12e6076880bbc1de402ae) (ReplayFast.packedGroup 0 0xfe10a20627090f822c417ba))))
def a5 : List (Nat × Nat) := [(14,0xa083c419e0cc064828013008604001f80f20510270130070019), (26,0x7c8384170099044015c02e007), (31,0x2b404001f20e807083601980b805702a013208703c013009204101680a404c024006002800c005), (85,0x7f83c416e0b0057821c07e027), (111,0x66032413208103c8130092019), (125,0x5041980c904c01e40d004c0248104032006), (127,0x15a01f00a804001e40d005802b80dc0600290100064014008), (147,0x7c83841b00d606602e01320690260124052007), (153,0x3fc1e20e006b833c1980c9063023c10007f03c8138098041), (187,0x4001f20f107403601a00b805782880f0070), (215,0x5b02180f205702480f80700370130038010007), (225,0x50419c0cc06482a01320790260124070019), (227,0x2800ff07081fc0f206102080f8070030), (240,0x10007f83401980c905782a40e004c), (285,0x4001ee0f507883a01a00b005101a4092029), (296,0x17906b01d80bc057024811806e019), (311,0xa083381980c905302640d004c0248094032006), (367,0xbc03e01c20d8067833019209604001fc0f206802c0130070019), (375,0x4601c20d9066032416e0b503c8154098038), (388,0x66032414808c0428150098015), (390,0x17807b835c16e08003c81a00b0038), (391,0x5041c20cf066032413008003c81a00b004c01c0064010007), (407,0x8c03f41f00cc06482100f205502600e0040008), (408,0x2c00fc070033010005802a8140098020), (415,0xa0833019209804001e40d00510260124082019), (419,0x5680128054014006), (420,0x2820cc05402600d005802600e0032008), (427,0x66032411008702b013006c02e), (428,0x2820cc06482a40d004c024810407002900c805c02a006), (434,0x16007883b81d00d7066032416008e04381e40e00500270130082019), (452,0xb2457d08c02d412a08503c8160082008), (499,0x3fc1e20e1067831814204e), (500,0x1e20d7067833019208103c8138098041), (560,0x2c00fc070035019808002c0140098020), (571,0x3f41e20c105f02f01700a0), (604,0x1fe0e105b827c11c087), (633,0x2000fd07a03b01c20bc05d027812407c), (650,0x4001fa0f407603841b40ba056827812407c), (659,0x12e06602b80fe06e0260104052007), (666,0x8003f41f20f307403841ae078), (672,0x1f20cc05c8264098036), (684,0x9a03e41ea0d5066026412a04c02080b4052014)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35f05de809a40ee60b9f03a681d0c242e08950276813ac1122026703bf840d40e7a121f07178356410a2085b0911802140116013503ac82304116a075d07df8019c0f8612bb03b28293408ce0f49050281de402c2078300f483da422a60be0809ac2254173e026903b981d340e861217027681cf4206a04eb06ac8488c0116026703bf838bc10b60085042e821440492008d01af82ef41122025f012b8487c17e202770086804d40276024f015e80a84149a00670034801ec0eba0765045d822d408ce0f49005081de402c207dd00f481dd405560be101458454c0f0502a1839e840d424460bbd03bf8487c0f9e07c303ae822d41aea076102398028a0493008d013481dcc173e074d03a18485c112a04ed02758099c0efe1035039e8487c0d2a06b5045f822e40d620e2f06ac81d641732075d04288216c244601350096c0214195d008d813482e7c0ee6074d03a18485c112a04eb04488099c0efe025f012b81da408f6008d01a080d740cfe078303bd84a440c520627067e832ec0a0608f508668237c0c9e00f382b58034e241a11b68046c1da4117e0759013b822e40eba08c7046182ef40ee6074d03a18485c112a04ed0275840d40e7a121f00968481c21ee079500458019c011a0c9d03a181d34177a076904618231c117e08b903ae81d6404ee012d090382174206a073d090f81dfc21ee085b004281f0c00ce0a5f052a8296408f6121705fc812fc01e6076103ae81dfc0ed2047b05f881d340eda074b03b28274418c607830333845f40c52062703bc83a840c020d5100f4846dc01a608290552810dc046709490804403ce0ec2077f03b4811ec0e9a0743090b82ef4118608c7045f822e40eba0759013b804b4240e085b05fc82244226a00f302288114c088a04a70314404b60eb21035039e8487c17e20d730264801341c020f6908e2403ce0ef201e903ae81dfc0ed2047b05de840d40e7a121f05f881d340eda074103a581d0c240e10f705a98216c00ce07c3079c8293c14a20a59052f801240006023303c180a3401e6012d05ac408ce0cce11ae80b0c1de404d2077305cf81d340e8612170468813ac09da04c90903812f40eee01e9013381dfc21ee085b004282ef410ba079505cd8097c206a073d090f82fc40e82035f00b081d64117a08bf045a81d7400ce0fbf05ab8294414be0a4d004381d94009213a508ac8451c140a0003080a8047c0f060a7908a9839340ef5016181af81de404d2077305cf81d340e8612170468813ac09da04c90903812f40eee01e9013381dfc21ee085b004282ef41122085d025f82e6c04be0257081a81cf4243e0bf103b681d040e9602770086804d4026e013b00f18093c06520a4d002484e9400ce0069003d8000c0ec2075d03b2811cc116a03bb005080e440fba0be108a981e0c01e602330832404d6021a035f05de81ddc0efe0bf10852804d4095a0bf90257822e409520629067e81d74219a0119035581114089e07648051c1d84112a088d03b9813ac206a073d090a8216c112203bb03bf8488c010a0bbd025e81ddc10ba04ed004582fc40eda074103a581f3c0faa07c503e181f041f06075d04c28131c117608b5045c81de40eb2076900f4803c40f0210a50086809dc06be042d009d8078c049e0329005182f840b8e084300b0804dc009200030079405860ef2077f03b681d2c0f0602a108a982a34154a07648079c2ba4132601bb00db834a201e311df08ee825c40cb6044f0072c424423b5008d83bf81cf4206a1223044a822340ee604eb090a8216c010a0bbd025e81ddc09da008b06b98487c0272008d01248295c0faa07c307c181d74130a08b5045c81de40eb2076900f4803d4274a10a503b081e0408e6115708ee81dec253e065b03c140216111a089100138008c0a8203ba803ec2234112a0891081a81cf4243e0bf1004282e7c00fa00870078803940ec20f03007981df4118e08c1045d81da40eb2075d00268488c242a0d7303e180de4124a03b103b2811cc0066011903bf809b417e6077303bd83be401160bb706dd80b74130e07828072c0214173e007d081a81cf4243e0bf10043803c4111a089504488013c009600e50911848540eb208c1045f822d40efa076903ae809a40f86077302758391409da085b03b280edc0066011900458296414aa0de5006c80a8c017609888045c2e8402c20778803ec2e7c111a0895044881d340e86008b03bf811fc076603b1003e81d8401de07690463815640ef9007d8448822340116077f023f80ec40766007d05cf840d40e7a121f007980de40efa09570463822ec0726076901ffc1d7419c207648042c223411221035039e8487c17e20083004282dec0ec20f03023a80ec406f20dcf04ab801340726086703ac81d94117e00e303b4403c6111a0891007881d841e060141044a840d40e7a121f007981df4118e08c1045d81da40eb2075d00268488c242a0d7303e180de4124a03b103b2811cc0232003303bf80344149a026d05d0836ea01e7088d044883c0c112a074d03a18099c04d2077f03b9811cc264d00f1809e804e4111a08950448840d40e7a121f05f881d340e8600f100258481c21ee0759045e82304117e08b505bd81df40ed2075d013481f0c0ee604ed02758391410b6076501db8361c0066077502658293201e30139081a81cf4243e0bf10428835cc009e00e5007881554010e08bd000283aea01cb0d73002782234112a0891081a81cf4243e0bf103a681d0c01e60765007280224010e08c501ff81df4076603b102acc09a4263e07728079c35cc009e088d0448840d40e7a121f05f88425c15720b3703bf803cc010d0555844682254206a073d090f82fc401e200890043823140d2e077d0134813ac0ee500cd83ac81da4206a073d090f82f7400ce006509098488c0eca08510700801340bfe109701c981e0c177a00f501dd8006c019a013f052281564072f073d081a8488c0eee10fd086881dca019b07690090845ac22da0d1f03bd81e0422ae0760801fc1cf4206a12230026800fc2425) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75880b0c1de403d20f5f03ba80d7c177a077f0024804dc048e0be100b08189c0c56066503c180a2c045a02e909564058617e20473023d827540ec1013583b981d340e861217044a813b409d60891081a81cf4243e0d3102848495c1b9e095703bc8001c10d201e901dd811cc08ce076103b28013c0212002908ff8032e019611c88042c0924011a) (ReplayFast.packedGroup 1 0xb0c4184099204d303bc81dd41ebe0161001481d9408ce0627031581754095e0619030581e0c05160f9b021681d74116a))))
def a6 : List (Nat × Nat) := [(31,0x4001f20e807083601980b805702a0132078026012408202d0148098018006), (62,0x2500d806602c415009902600a404c018), (66,0x3f01c80d806a033016209903e81c40d205502600e0052019), (69,0xe806c03401980c7026012008e007), (70,0x1f80d806602c413207d03881a40aa04c02000e0052019), (81,0x1d00d806602e016209903c01c40cc064026012007003400c803c010004), (101,0x11905a01f40aa03c01c00d4048019), (102,0xf907b83d41d00d806803301800b8056028013207802600bc052027), (105,0x10006d030417c0b805a8278124040), (114,0x3f81ee0e606b02d8166057), (120,0x3f41f20e807303601ac0b805a829013209704a01e00ae034), (121,0x4001fe0e106f83681820be05c02d4124040), (150,0x5041f20d806602c4132094043013008c02f0148064010007), (154,0x3e41d00d806a833016209903e815409804802080e0052019), (176,0x1f20f407403601a00cc064831c1620a204c821c10007d03c01c40aa04c02401040700300100064028008), (281,0x16407203501980c804201d00d0066022), (459,0xe806c03501a00cc044013008a006), (511,0x2500cc05b02b815004c02080a4048008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x761071581e0425ba0df7090380d2c1b520ab103bb4090e178e0741039e81d0c24220a3905ee80c2c031e0139081a8487c17e20773012181de4073203bb0458834041bd2052b078180ecc0ec20469023381dfc04da0fd5066d838ac010609eb091181e0400ce007103ac81ebc19b20df703ae814640eea034b045a849ac1f7103bb85e381d040e7a07430908828e40486077901cc81dcc17ba018f009f804e4206a121f05f881dec100208150228814640efe046702998181c095203b501d98373c12ae0793007c80eec09ae086b026d81dd4095e01f303bb8406c0706076100278156c173e0185070181e740b1e0bf703be81d7406da077f04ab804e4173e0e0302c781df403e6077703ba8224410fe07790303814cc08ce081501cc80af417e2074302aa81e0c1252123d01548127c1c11055580f981ddc0eea095703bf82054057a01b1009c82fc4198e055507018163c123e077c82adc1d840efe11df0315815660f0205eb05e9415560eba0dcf03bf840d40e7a121f03a682e7c04d201750315846ec0efa0ebb02f2841741a8904af83bf81dcc0ef6081504008093c031e04af03c18150606a60c94828cc3f54028d04a9822881dcc0ef6081505e381d040e7a07430908828e40486077901cc82f74049e018f081a8487c08ce0533030384a840eee01f309338060c028e078105cf8477a08a3077303bd8205410020bc703a081cf40e861211051c8090c0ef2039905ee8093c206a121f05f8811440f26015d00a981ebc0f52121503ba828340f7e04a90233814cc0c0e10ad09508145c0f06077702b780d4c0a1301f3011f412a60ee6077b040a80c2c049e018f009c840d40e7a121f05f881dfc01ee026d07ea80da419de018100448020c05fe006300de8114e1f5e07768228c1dcc0ef60815012181de4178e0741039e81d0c24220a39081a8484c244604dd007c80eec0efe0fd503b9809b404860779026e82f1c0e82073d03a18484414720bdd00c7804e4206a121f00c08114425d903bb807c81dec178e0741039e81d0c24220a39012181de40732077305ee8093c02721035090f82fc408ce053303038425c0a320517043f8238c1fe2123d075b80f840106008705cf809b4009a004f002b8477c0eb20761083a81e0424ce07768121c1dcc178e0741039e81d0c24220a3905ee80c2c049e018f009c840d4243e0bf101dd81d8401de044f02338114c0952077b040a807ac253e078301218484c244603930027812bc02a2015903ba821dc1fe20503875b80f84010d04af83b9840d40e7a121f00c38060c21fa0b9f0134840a40ef90243812781dcc0ef601eb040a84a7c0f06080103b08063c027e1035039e8487c0e9a015708ce8061c173e026903be8198c205209f703bb80b4c24ce07810951837bc0bb605df09688355c043e1023012181d64095b01bf096c412a6178e0741039e81d0c24220a39023381dcc17ba018f081a8487c0e9a08b1049b8151405d2039b01c980e6409121207087b81ddc10a6015700938079c095212308229c2f1c0e82073d03a1848441472030b03b980eec0ec2044f023382f74031e1035090f81d3404da1149022981dec11620937017480e6c07261207087b8214c02ae0b810254c1f541f8a0dcb052684424094f006703ae4114e0e82073d03a184844178e114903b9809b4077607610077828e417ba018f009c840d4243e0147040a8055c02b2123100c08484c0eee0451888784b7a089f00ef03a081cf40e86121105e381dfc04da1149071581e0408fe0df681ddc1dcc178e0741039e81d0c24220a3905ee80c2c031e1035090f81d3408b603bb007b809b42292044f0228822c408a607d507e28372c08ea1207087b80de402ae0f3905268019c00e2075d045d821e418820783023fc0d2c1361047583b982f74031e0139081a81cf4243e0bf101c984ce410ee0d7d0885805641fe20eb706124114e0ee60bc703a081cf40e861211051c82f74206a123105c081ddc2426053707b6411460e82073d03a184844178e1149007b81dcc0616024f00c7840d4243e077b00a38200406d2081506b6808fa089f0741039e81d0c24220bc708a481dcc04da0a3905ee840d4243e074d022281dec028e081500ab848c42426077701c98406a088b045b022240eee178e0741039e81d0c24220a39022d82f740e9a077f01dd81116126e12930174410de06f2120681ddc1dfc0ee60bc703a081cf40e861211051c82f74049e018f081a81dec102a01eb094f81e0c06ba121301c98406c0eee12ed093382e7c04d20781094581df206bb077f012781dcc0ef601eb040a84a7c0f0605ff022d8063c0546119d03bb82e7c0683053f08bf40ba611620545049240a8e0ee601e703bf8093c031e077b040a8499c1702129f03c082e7c04d2078302f1827dc0ef902a185e381d040e7a07430908828e40ec2037903bf82f740e9a129502a383dd40ef603b103bc822ac02c2077702f4812f40a160c7f04d9848f40aba024982428091e08620b4e80b0c1dec1002077f02a3807940492078301a984a7c224a127101038251c0f0100f9807481d9401de0761007b81dfc01f20bc703a081cf40e861211051c82f74049e103503c981e5424260393080d824dc0eee077b0400805840a8e0f0304498091c03ca024903c184a7c102a0ed70264838c20493077f02a381dec22ee05ff03be8463c0f0205e3032d847ea048f0893007b81dfc0a8e077b03bb803a40eca0393007781d8401f20bdd015e8093c0e86077908318181c099e0b45028c838c411c608150933848f40f020aa302f184e9c0f06094505cf80afa02c3077b007481d9401de0761007b81dfc01f2024f00c7840d40e7a121f03b98205403e6126708c281e04173e026902f181df413ee066f03c183454026b129f03bc400b6005a0393002340236206a073d090f82fc401d608b7045e81d74191207588042c2ef404d2077305cf81d340e861217044a813b409d6026703bf840d40e7a121f05f88023406be01350042812fc11ea0dcf04ab8001c02c1) (ReplayFast.packedGroup 3 0x270c1df424e202a88219c234406f2045b027082174097e0d0d022082c9c0866124f07548315c09f20449049e415be06f2045b049280ed4110a08ab02aa82174097e04410593811240866055f8927815761d520c5682aac0de41f22052b8049830420953053b07b680dfc240e0925025e822141b7e0f9100494127e178e0741039e81d0c24220a3903bf83f5401ee024301858093c031e1035090f809b40776077b040a80da419de0d2f017f8052c037a0777029d826cc08a2076101bf811a61526050a8228c1ddc0efe0fd50715830c40f020dc1096e8255a0777077f013682f1c0e82073d03a18484414720fd503a6822c4263a))
def a7 : List (Nat × Nat) := [(22,0x2300b704b821c0ae0380100064028008), (66,0xfc06c033016209903e81c40d205502600e0052019), (70,0x12806602c40d004c01c00dc06a029), (124,0xa0833009804101c80a4030005), (154,0x2c00e006b03300fe06102c0140098041), (176,0x16007003301920b805b82d413207802b8154098041), (289,0xa083301900b70260104052018), (291,0x7a02f01760b805b82d410a034), (292,0x7e83d01760b805b82d410a034), (336,0x5801980c905c02dc10a0780260104068018), (337,0x2820e006603201700b705a81e00ae0550260104052007), (372,0x3e41c20b704c8250110018), (416,0x3e41ec0e806a82d4132078), (430,0x14107003301900b705a82640f00570260104052007), (477,0x5e01f00e1066032416e04c0248104052018), (537,0x3fc1fa0f607a036419e0c906282dc16a0a204c824811008503f0138068018), (539,0x16a0a204c8254124086), (546,0xf907082dc16a0a204c8248110018), (551,0x2f00f8066015c09804902080d4052018), (552,0x17807c03701980c904c82000d0054026010406a029), (553,0x66029013208c0428150098045), (564,0xdc06c03541880b504a01e40ea054), (570,0x5041c20cf066032016e0b504c821c0d005802b8130070029), (575,0x17807c01fc0f206802b8124082038), (591,0x2820f806602dc0980490230104052018), (595,0x1980ae02600a404e007), (596,0x4a01aa0c905b82d414409904902200d003801800a4030008), (598,0x2680b403a01740aa04502080d405a029), (599,0x2820e006603201700b703c016009e04c0230104052006), (624,0x170078033010006e0340184098030), (641,0x12805b829c10e03801800a4048008), (644,0x16007002000c205e02a8140092020), (652,0x14806402640f20610248118052008), (661,0x940310150094046022010a06801c00c0052008), (672,0xb003800fe06102c013c082020), (682,0x94031016a099046022010a06801c00c0052008), (684,0x13407e03e41ea0d506602d009804101c00d4048014), (685,0x2680f607403601aa0cc05c02d00f004c02080e0048014), (686,0x1fe0fd07b03c81c80de06782f814407e), (687,0x7f83f41ec0f2072033c17c0ba051027012407e), (695,0x4a01fe0fd07b03d01b00cf06482dc16a0a204c824811008503f01a007003401800a4030008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75d0462801f400ce10f68028c2f1c0e82073d03a18484414720fd5007b8090c002e054705ee8093c02721035090f82fc4039a077b040080da400a20dcf04ab8013c212e0ec704488030c0102026703be835ec203900c383bd82f1c0e82073d03a18484414720bdd070883c041c910051800b807340ef60369040082f1c0e82073d03a18484414720fd5007b8090c0a8e046705ee8093c027a1035090f81e5410a2122301c0822441126005101be80ed40736039903bc8301c0eea043300378164c2656085d0204801c407b20db90526401be0ef6024f009c840d40e7a121f05f8827ac01060d3f03ac801c40eba02290935833dc0f050051800b80e0411260891044281cf4206a07950911807340ef60369040082f1c0e8207430908828e41faa00f701218151c17ba02bd01278078c0396013d009c8487c17e2074d03b681d2c05f206e707ba80de421be0779060381dd4086605550254827ac01260083004081c640eee0759079f801bc0f4e005100618071421920229093882684141a0b8d04f840be60486013f01d280be404ce12d9011481d62074b038104498221401ee024305e381d040e7a07430908828e417ba0139081a8487c17e203a501bd812f42002132b004940e96070208910442807340ef60369040082f1c0e82073d03a18484414720fd5007b8090c0a8e046705ee80c2c049e01cb009f804e4206a121f05f881ddc059e12d9018281d640c160229058e820641232023f01d280ed41822039902608381c0ef103a583bd8200406d2024f07ea82064047e0893043f81cf4206a07950911803dc08ce0bdd009c8487c17e2085b01d284cac010600eb069f801c40eba045509db8109c0f060f97094f843b40ef2092103ba40e060e7a103503ca8488c039a077b01b482004178e074103a18484414720fd5007b8090c0a8e046705ee8093c027e013903a6824940766048901bc8216c06fa039903bb81de4059e0c07096c81dd40eb208d1072b808a42656075d0133834fa039b0bc703a081cf40e861211051c83f5401ee024302a38119c17ba030b009f804e40e9a08b1098e82364126e02e903388425c0912039101cc8481c21ee077703bc8214c10b6085901be80dcc059e132b096c81d6404520367013380c141a7e060b016d81d740f0608b50251848cc1ee6091902148195a002f024305e381d040e7a07430908828e417ba030b009f81d340efe00f707ea8127c039a077b002d822c4263a0543049281d840702077701678005c25b2075901dc81e0425ba120707228214c10b6085905cf80bfc06d613330955825da0773076105e381d040e7a07430908828e417ba0925009f8090c07020777000b81dfc1faa030b081a838ac1f7a0b9f0027839142429038183b081dfc178e0741039e81d0c24220a3906d480e0c1b9e0957002784b741f7a078080e6c2f1c0e82073d03a1848441472077f07ea8090c0616024f01b480e04039a077d09388099c1c560ab103c081ddc1b22045080eac26cc19dd01cd81c081dfc06d20801024f82f1c0e82073d03a18484414720fd5007b8090c17ba030b0127804e40e9a08db01dc8481c039a0779029780e641ee20f9500ea81ddc134a02cf05cf8099c0606098507a183914222207750448822c4114e08ab088f82f84047e078303c0815cc261e065d06b58146c0caa04ff827f836b203ab08db05e381d040e7a07430908828e417ba1035090f82fc41a6204bd06d480dec173e05910442814aa039b074303a68127c070203b909038090c11b6077f01b482f1c0e82073d0908828e41faa00f705ee80c2c049e01cd0180838ac15620c31088880b6c0f02077706e08392c0f06065d029d834c4097a09b302ab8360c12d6032500ea8390a064b05b106d9407360616077f007b82f1c0e82073d03a18484414720fd501c080da41726049f01dc843dc0e9a120701218236c10020bdd0127804e4206a121f05f882e7c04ce0261012c834cc0eee02cf018180b6c0f0601cd06fd83a340eb2075d00258019c0f86008705268118c183e039b067d816c41bf901cd83bb80b3c06d20bc703a081cf40e861211051c83f5417ba032901278072c0eda074b03c080424040e09750192820f4150a057108128303c06fa01cd04b5822c40a86092482b8c1e540982100a81dcc090c11b6077f01b482004178e0741039e81d0c24220a3907ea803dc17ba030b0127804fc02721035090f82fc41ae60393096e8013c0f02112b0715804241bf2077901dc830541f7a0777000a838141ff20dfc81dcc2f1c0e82073d03a1848441472039306b983f5417ba024f00e581d3408b61295080c8301c0eee07750009813241dd6102481c0c1dfc06d20801024f82f1c0e82073d03a18484414720fd5007b8090c0616024f00e581d340ec21295019782e7c04ce077d046d80ee406f2037f01c08255c0eee12dd06fc81e040ef20207016484c820773024303bf803dc1002036901978099c0efa08db05cf81d340e860bc703a081cf424220a3903b084a5408b6049f07ea82f74049e0f3703bc8301c0eea032302b782144072612dd0702838bc077208f30881415be049e077f07ea80da410020c0703ba8099c0efa08db007b80c2c0396013d03a681d0c240e10f7025e813040eee056f021981e04040e02c90991415be21ee0bdd081a81cf4243e0891045d83ce409c30caf03ae40c8e0efe026703be8236c173e0fd5007b82f7402721035039e8487c0e9a0743074e813bc0a7604c903bb8481c21ee110503ac80c8c110e08bb060881d7400ce0d368191c1dfc04ce077d01b480ca40616013d021981e04040e02c905f48043406460783013f8324a0867026703be82e7c17e20ef506118357c0eba05b908f281e0a065f074d03a182f1c0e82073d0908828e40ec21295022d81dfc1faa0bdd018580af4049e0139009b840d4243e0bf1018080bfc22220a93025481ddc05920781019783dd406f20779060380b6c0eea078302b7810cc0aaa088504368215407720441059381124249e0c5702d88170c09c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77b01b4820041faa024302a38119c057a024f0903843dc1eea03790049834fc00e20779049280ed40882075d0603821fc1122044903ba810ac184e05c703be849c4271d01c583bd82f1c0e82073d03a18484414720fd502a38119c17ba024f009c81d34173e026703be8236c0cde0ef90318823f40bfe060702fc83c3c1ac607750747824540992) (ReplayFast.packedGroup 0 0x2f985e381d0424220a3905ee81d84088a))))
def a8 : List (Nat × Nat) := [(11,0x14107c033016e04c0230104052018), (40,0x5041fa0cc05b81e409804602080d4052018), (55,0x5041fa0f9070033c1980c905b82c015006802c015c09803801a80a4040007), (97,0xb003801980c905b82a410e08002c0130040018), (226,0x5041fa0f907a03801980c905b82000f206902600a4040018), (230,0xa083f41f20e106602dc0f204c02080d4052018), (234,0x16007003741aa07903081600a0041), (380,0x28212807c83d01980b7054028812408603c81a009804101c00d00600290138060014008), (401,0xa083e019e0cc064831016a09904a01a40c20570260120082029), (402,0x2000ff07d03d81e20cf05b827010a07e), (407,0x2820f8066032416e080034018409803801a00a4040018), (476,0x2820f806c03401980b705a02800fa04c0240104052018), (537,0x9703f41a00cf06602c00f20690260104052007), (624,0x2820cc05702180980460148058010007), (639,0x7f83cc1ae0d305f82dc138085), (695,0x2820f807003301920c505c02dc13209404301a40c20570260118082029), (696,0x5101920850320130090045)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc703a081cf40e861211051c8005c0efe054705ee804e4206a121f05f8805c40416087f010480ee41ae60e1107f880eee01f2105081dcc2f1c0e82073d03a18484414720bdd01218005c0efe0547023380824076a017100b58234400a2024f009c840d4243e0bf103a68481c21ee02a1042d81ebc01de1255017cc164c0105020981c98082204170bc703a081cf40e861211051c8119c17ba1097060d8082621ee039900ab81de202d7024305e381d040e7a07430908828e4002e077f02a38119c0eea020903bd8410c038a016a8104c0144178e0741039e81d0c24220a3902a38119c17ba074d045882364126e109701cc8481c21ee0dd50225407160efe035301b681e0c22ee077c80b5c20040486005105e381d040e7a07430908828e4002e077f02a38119c17ba02bd012781d3401ee077702448224c02d6023f064a8066c0f0611770246405ae178e0741039e81d0c24220a3903a68005c0efe0bdd01218151c091208af04498200400a21035090f82fc402de0cb10224813b4212a0dcf04ab82e7c0efa00f901c984abc1ed6075c807bc447c22ea078303bc817fc0732051706bf8089423250051839e840d402d50017812181cf4206a0051000b803dc02d704cb092181dd201ef02f900b580144002e0bc703a081cf40e861211051c83f5401ee024305ee8093c027a0139081a8487c0eda0a2d06a482fc40e9a074b00e28481c21ee044903d781ea40eee0087004182e7c04ce008b03be814bc0a8608db03bc81dec09de015f01b48217410b60775019781e041dea043303ae82244110208c103ac8012c1b860761022d827d412e20431051b8287c0f1e0a3f010f8082c04120b3d051d828f4023e0c78810fc1dd40ef6096b08928087c12a607828197c0c2c049e02c9010384ca4060501c5817c8014404860bc703a081cf40e861211051c81d3425ba078100e281dec00b608b1098e8150c077101c585e381d040e7a07430908828e400a20243096e81e0406b602f900b58005c1faa00f705ee80c2c049e080100e282e7c04ce077d046d83be41bf2093b03bc81ddc0592020701818073c0a86096a80e2c04e4038902f980b580144002e00f7012180c2c02721035039e8487c17e2026d01dd8020c0ef607af040080da4242601c5870180cba02d70051000b82f1c0e82073d03a18484414720fd5007b8090c0616024f00e2843dc08ae02f9013680eec02d6077b06778200406d20455037a81144065d0457826582f0a05f3074303a68093c04860051000b80714240e0bc703a081cf424220a3907ea82f7408920777017c8224c0fc608d9002d8234412de0369072981de205f3024300288005c178e0741039e81d0c24220a39023181d34049e01c5090382f7408920777017c81e0421ee0fd5009e8112c0ef6080101b481154173e0267027681df40a5e08c503bc810cc1bf9045581b48200400a20bc703a081cf40e861211051c83f5401ee0243018582ac4065d044b851c8150c16461180817cc2f1c0e82073d03a18484414720fd5007b80c2c06b602c9017c80bfc0ef6005b05cf83cca0893053b06d4812f4138502f985e381d040e7a07430908828e41faa0bdd01858093c040e02c9018180bfc173e026703be8236c19ce0f330297825ac039e077880e2c2f1c0e82073d03a1848441472046307ea82f74072612dd070883c0409a6110f067d81e042086077903bb81dec06b60e528028c090c178e0741039e81d0c24220a3905ee81d340a8e005102c981c14038a06f106588270411260925084b8073610b612068028c090c178e0741039e81d0c24220a3902a383f5401ee0bdd0127804e40e9a01cd03bd8200406d202f90224801440f02042703bb812241126044b091b834c40ef209570603838140ee9044b85e381d040e7a07430908828e40e9a0bdd01218151c049e0fd500e681dec06d202f9009c803dc0892005103c08109c0eee04890457822141002018f081a8487c17e2026d066f820540dae04a9069782ccc0ec20fc106e741126178e0741039e81d0c24220a3902a382f74206a121f05f88022c24260393084b8134c10fe089307f8813b41d6e095e8045c40d40e7a121f05f881ebc01060171013381df411b6008b077c4109e0ef6080105e381d040e7a07430908828e40a8e0bdd03a68499c040e10d505f0825ac0efa07e3076b813b418d204c7026481de4240e021b072283e540f0608a70455817fc0cc603c5898780c9205f301cd03bd82f1c0e82073d03a18484414720fd5007b8090c17ba024f009c840d4243e0bf105cf816340c4a00810041849c405f2004f00258014c19de1223090a81d640f5e086f002882ccc05b70be303c04073604860bc703a081cf40e861211051c8151c08ce0fd5007b82f74027e013903a6822c4263a08d9049b80ba4212e048903b080e64240e10f703bb807340ef2085b01be80b3c0f020e9b086384bc406b60759016d83ccc1c860b9f072b80e961a7e075c816dc0c2c02721035039e8487c17e2026d038f811ac0e2e0083018281d7400e2060b016d8115c0946078280e2c090c178e0741039e81d0c24220a39000b8151c08ce074d02c981c14038a0381846c84c52038b0017012181c140b26005103c080d6c178e0741039e81d0c24220a3907ea8151c17ba024f03a681dec100200c309038071409120e4503bb81f8c16d501c5812782f1c0e82073d03a18484414720fd50061843dc0e9a120703bd81c140b260547023382f74206a121f04488224c26560d31042e8216c0eee040901da82dac00e2039b03ea8293200a30bc703a081cf40e861211051c83f540486001702a38119c17ba024f03a6801440ec2044502f181dec1002036900e280be40b2600c3090380de41f1603c501da822440882044b020440be60e86074d05f8840d40e7a121f009c82f1c0e821211051c82f74048600f703b0812a40eee044503bd80da41faa054701278020c05f20393084b83adc10fe0ea307fe81de420860e52817cc03dc17e21035039e8487c0272008303a181d3405f1) (ReplayFast.packedGroup 2 0x48c80b5c090c178e0741039e81d0c24220a39000b81dfc0a8e046705ee8093c02721035090f82fc40e9a005100b58234404120cb1027682e7c04161207087b80a840f5e0b7a8105c090c02d608d105e381d040e7a07430908828e4002e077f02a382f7400a20209027682e7c19620139081a8487c17e20d7301c980eec1ff9020980b58090c00a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x77f02a38119c057a024f03a18234424d60879072b81e0c171609fd03f081dec247a01c5088f80824098a077900f28449400de020703c04082610f20b7d02e3816dc24e2) (ReplayFast.packedGroup 0 0x1be0eb2086f059981ddc1a7e075d045a82dec00e2))))
def a9 : List (Nat × Nat) := [(11,0xa0833016e0790260104052018), (40,0xcc064831c098047), (55,0x28212806783301920b7054029013208804281e00d004c02080e006a03001600a4010007), (69,0x12807403601980c905402200f204c02380e0052007), (123,0x5801f20e006c033018c0b704c82000c2055028013c098020), (181,0xa0833016e04c0238104052018), (226,0x1b00cc06482e016e08103c0184098041), (230,0xc50510254124086), (260,0x2e00db06c034019e0cc06302bc1100800308138098029), (271,0x2c00f107003401980c604702000b805802b815409c04c), (365,0x1f80d406601840ba04c), (380,0x2500f907483240d003801800a404c008), (407,0xa083e01c008003e81e40c205802b815408e038), (448,0x1648afa0e807083601920b80510248090018), (466,0x12806602b815006802600e0052007), (482,0x2000ff07b03c41cc0e406782dc14409e04e024810a07e), (531,0x2c00f907403801980c905b82000fa05802a8130082018), (548,0xd5064831816e0990440214090018), (549,0x1648afa0e1068032418c0b80440214090018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d103bf84b74204a07808168c22c40ef6089305ee8151c09da0269093380a8604520780810dc2f1c0e82073d03a184844147208b103bd8224c10fe07e106b980154002e0765007482f74049e0139081a8487c17e20395026783b141bf203cb075b8013c009a008303b081d6404da026903bf81df40452101b0239830240f02077703c180d0c22450055800b81d9401d20bc703a081cf40e861211051c804e4206a121f05f882e7c00aa021b06b980e54099e038d002781d841e56087f07628090e1d6e03f700414086e178e0741039e81d0c24220a39002a814bc173e001703b2803a417ba030b015e8093c02721035090f82fc40e9a1207087b8342c00d2040102c980ff40b22008903bf81df41faa036708cf80bfc0f06020b03bb833b4233202d103b081e041e9a0d0d01bc83e2c268204910242849bc1e62087f044281d642722077b02aa849c409c60fd3011f83aac013e0f8305064082e1472107f089340156173e001703b282f1c0e82073d03a1848441472030b009c81de400aa10f706858164c0b22077f03be83f5403bf036704ad401560ef20b9f000b81d94178e0741039e81d0c24220a390185801540efe12dd07ea8256c00bb035b03c0401561ae6079703bc82e7c002e0765007482f1c0e82073d03a18484414720bdd015e8093c02721035090f82fc40e9a054702c68164c0b12058103be802040106092b091582a64256207a3002a83adc00d6076103ae81d6408e60875002e83d6c2036037f02f481f8411620869022081dec01de036d093880aa425660d4504878143c136600f981208077c0479005d83ae821d4116a077d042881e5c0ef2001703b282f1c0e82073d03a18484414720bdd015e8093c03c6018f081a8487c17e2074d03b681d2c0eee0e2f002e82a5410d2038f007782364166a04f107e783f1403ce0a1900c48287402a20a2103ba849ec1a8e0ad503c1828bc1a8a02e701a78289c10560e95085d826841c3e0edd0683403be0efa02bd012782fc40ef6080101b6849c403ca1175094f808fc0572077503c18445c1d55005d85e381d040e7a07430908828e417ba0cfb07fe83c440ef6077501b6845d2002f0bc703a081cf40e861211051c82f74049e0139081a8487c17e2074d01218005c0efe046702a3803bc1ae60393084b803e419f607e1043f81dec038a005d05cf8164c0106092b075b81d841ffa0ea30254805ae0eea07790061c45d40eed005d81218005c178e0741039e81d0c24220a3903bf8119c0a8e00ef01c9833ec0ef601c505ee8425c1126087f03f080ed41ae600f900b58093c027e00c3010581de400ba0777080d80e0c0ec2004f02ad817fc0c0a05f903c18086c054204eb040a80e4602fe023e8150c1dec04360d73002782144049e01b1081a81cf4243e074d075c812ec1d760a4506a281f3c0fba023f00f5824ec1c0a086b03ba84804034a12b303ae4082e10a2077f03a681d0c099e0607092a818ac036b08f50283838ba0187024305e381d040e7a07430908828e4002e077f02a382f7401de1097043f835cc01f20139081a8487c17e200c3076283c0420a100c381218005c178e0741039e81d0c24220a3903bf8119c0a8e00ef01c9833ec0ef601c505ee8425c11260891043f81f84076a0d73007c83b1c02d602bd0127804fc02721035090f82fc40e9a0779002e81ddc0952038303b08380c009e00c308878384407c2055b00f5823f40eea120f02ff817e40c1612a90711830f40f060d4507cd81d7420ba00f789a981df201df016b05e381d040e7a07430908828e4002e077f02338090c17ba024f081a8487c0e9a1207087b806d407220593010581de401ee00ef045880ba4006a0853065f8138201df0243000b805ac0efe01b501c88164c049e074303a68481c041600f7046881de4178e0741039e84844147204670150803bc21ee054705ee804e40ef6005d03bb81224097a0d310442822441b7e081500f580fc40792129f064081e0c03bb126b03ae406d6049e001705e381d040e7a07430908828e40efe0467012181d34240e02a10077843dc02d6054705ee82e7c04160779007b82344036a077b002e81ddc256e0d3103be8205402fe117700dbc4a7c0f0501b585cf82f1c0e82073d03a1848441472054703a68049c2629005d83bc82f1c0e82073d03a1848441472077f02a38119c049e01e3009f81dec02c2080100e280794084e078108ef817fc0c160783010d84a7c224a0cf700ee849c4045201b500db801740eb1020b85e381d040e7a07430908828e40efe0547023382f74073213a7067d80ecc076a12a103c081dec1126085b03bb8499c17bd00f783ba81d0c0e9a120705e381d040e7a1211051c81dfc0a8e046705ee8093c0ef200f702448379c1cf604bd044981dec09d601c508bc403de0ef20775087b81d0c0e9a120705e381d040e7a1211051c81dfc0a8e046705ee8093c0eee039b08ef818a40f020363007b8082c088a0160807bc1dd4178e0741039e81d0c24220a3902a382f740e9a03b9042d80ba4124a077b082181f8401ed039b83bc82f1c0e82073d03a1848441472077f02a38119c17ba024f00f1817fc0c1607830116832e40736003501d981dec0fc201c5088f40e46049e001705e381d040e7a07430908828e40efe0467012181d34240e02a10077843dc02d6054705ee806c402721035090f82fc416f60093069f8342c13d6007103ae81d64116a086f059981ddc00de077501038306c124a039101cc8216c06f2037303bc8082c07760781048c831240452120507af84ea40f0605ff09b78128c0cb60f730214828220777077503ac822d4057a024f05f881d340e86010901dc816340b12058103be83da426a6035f03c1827640bfe04a309878378404f2065704d68106c0956065b024b40ee624aa09c1046c8499c00b5020b83bf8350c11da08e7047e823dc23be062b08af81e02040f077f02a38119c0fc208b103bd80714223e117503c181de4073213b68037c40d40e7a121f05f8803bc0272009305ee827ac00dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75c80e5c086c0ef20bc703a081cf40e861211051c822c40ef6089304488214400aa001703b2803a417ba024f009c840d4243e074d03bb8072c079603a901d38495409da0e2f0136809a424ce08e903bf84cb40efa0d6b03c040d0e0ef60bdd0764824ec0efe00730168c205403d601b680e5c35cc009a075903cf81e8c1162077b01278072c0eee) (ReplayFast.packedGroup 1 0xe5c005c0eca0bdd0127804e4206a121f00e583b241276034303bf8205403d6026903b084a7c0efa004f03c18123c2342))))
def a10 : List (Nat × Nat) := [(11,0x5041980b70260104052018), (42,0xa083a41980c90260104052018), (46,0x1f80cc04081e4098041), (55,0x50419e0cc06482dc15009904281e00d004c02080d4052007), (97,0x2c00e006a033010006102b813c098020), (119,0xa083c01c00cc064831816c08e034015c0aa04c0208060010006), (123,0xb803c019807f034013c098041), (124,0xb0038010006102e015c0a0020), (181,0x2c00e006b035019c0cc0400184098020), (218,0xf5066031412a084), (219,0x2c00fe07003300c205802b8140098041), (229,0xa083a01c00d0066032418c0a8050826410e069030815c0980410148060014005), (238,0x7f833c1980b7058029809802e), (239,0x17807c01e40e206802c015c082037), (259,0x2c00cc06482dc15e0a605082640f00550278130082036), (261,0x5922be83541920b8052022010a018), (269,0x5041ae0cc06482a01420870260104052018), (289,0x128074829c10e06801c00c0052008), (336,0x3e41980c905681f00e004c), (360,0x16007f038019806102b8130092041), (456,0x2c00e006482000d206102f0140092020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b903b08380c009e048f03ae8029c08d600a5046d8099c0ef900a782a382f74014e077d046d8468408b6078301a980d140ef600c984a781e02014f0bdd01b680dbc06be077b002d81e041ba6045a8052c04e4206a073d090f8005c0eca0d73015c81d84009e048f03ae821d401d20e0305f88021c1076104505e381d040e861211051c80c2c00aa01cb01a1810040a8e0779042882f74057a024f00d8804fc0e9a076d03a5811ac0fc60895046c8016c11b608d1022a820040efa077503bb809a404be02190120826cc014a0b9b04348137c24da00a705228404405ae01070062803240bd60849054280b540217027105c84041e042a077703ba81de40eda074b00848041c0f02021102f0820740a2201ad09ac80a14019f082b05424029e027e0d6904d980864057a01b103e781ecc1c3a01a500d58033c1c12081d0084840dc04220c75053f40296014a024f02358236400b607e30400804e4002e076500e580d0c0ef208d103ba80864048200e9015c81d841c0608db03be8097c04d2045503bb8225411121035039e8487c1ae6004f024781d7410ea0bf10043820ec208a0bc703a081d0c24220a3901858015408020547042882f74067602bd00d8804fc0e9a076d03a5840ac13820a9501c783ae409760bed0053812340f9e0799070e835a4019e0109008581e040842135b020684584053500cf809f80314019205eb04248033c12860e1f063a80b540f22108a8246c1d840efa00a703ae821d41ae6085103b282f74067602bd009f81d040e7a074309088285417e2074d03b681d2c27620a4505208004425e60a19014d8287418860f070510810341a8e0d5105178260c144e0781008480814063e099b01558125c050a05c5044d834ec081f11c1051940c7e04e20105818f84df2014f075d043a835cc10a20bdd019d804ec17e2074d008281ed41b1a12f3014d8310c081a040f06a88029c13060415813b81e02014b001703b2803a4027202b903b08380c08d608db03be8097c04d2024f00e580d0c0ef2045503bb823440eea005b044a81f8c206a073d090f835cc009e048f03ae821d417e20087041d84114178e074103a1848441472030b002a810040a8e0bdd019d80af40276074d03b681d2c0eb20e010082802941c2e03a703c084d6c091a102b04e080e3c0976029b06218260c082a0d508246c0414009e0851009f821a409be126d052284b6401921011042482a1208d70139081a81cf4243e001703b2835cc0572076100278123c0eba00e9070182f1c0e8207430908828e40616005500e580d0c0802054703bc8214417ba024f009d82fc408b6046b03ac83804020a09270820812341176077d0134813b409d60869075c849b41d75048d843a82f1c0e82073d03a18484414720547042882f74112e104d01bb80edc10d2093b00be809a402fe077d01cd84cbc0f06129f03bd411ae178e0741039e81d0c24220a3905ee801540396030b000b804e40eca034302008151c05720761081a8487c1ae6004f024781d7408b60875007482fc4010e1045070181de410a2033b045a8225c0f7e046b0134813b409d60869075c849b41489046b83ae822d40efa039b07d081e0c1d4e0bcc822dc21d41ae6004f042881e5c206a073d090f81ddc072e0013075d82914116a0964815cc2f1c0e82073d03a1848441472030b000b801540396013903b280d0c0802054703bc8214417ba024f03a683c0c1eb60473043481ddc05720451022a8495409da132d07178115e11ea135c822ac236400b608d10400845d40ee90451818280f2600b608db01e440c160ef2074d03a18495409da132d0717819a411ea0626815cc0c2c002e005500e5804e40eca0343020081de40f2e0bc703a081cf40e861211051c8093c206a121f07ea80c14069602fb01b381e0c153202b90213c0e6c0eb90305800b804e40eca01cb01a1836ec178e0741039e81d0c24220a3907ea80c2c00aa040102a382f741eb607770781821a40ef20d730428803a4049e0bf103a68109c24aa04ed09aa838bc04da071b0474823cc11ea12b1018281d6405920781093983bdc195608cf0214c1c5c2091042783f18236400b608d10729410060ef20765007482f1c0e82073d03a1848441472077f096e83f540f02035b06dd8256c06060267016480b2c0efa077703b0809b411b60f2c81a1c35cc01d20bc703a081cf40e861211051c840d4243e0395026783cac0796021b802781d820413080103bf82f1c0e82073d03a184844147212dd03c080d6c1faa0055000b81d9401d20bdd01858093c05c203bb01818319c0eea02c9070281dda03970d73000b81d9401d20bc703a081cf40e861211051c80c2c02721035090f82fc40fc2087f044282244112608b104578229c0ef6021b03bc8072c0106092b091582a6425620eb703b081d740eb210e5091e808240efe03690778408260eba077b002a8005c178e0741039e81d0c24220a3905ee80af4049e0547010480eec0685020983ba8132416fa020902db80f2606da077c81a1c1d740ef6033b012780a6c00e6039b098281dda0397021b03bc82f1c0e82073d03a184844147208b103bd8224c112207e106b980154049e01b100e582e6c0992086b0268821a40eea1043010c80eec0efe034303bb8079422ea1309094f80dc40efa078302ec80e6c2186075c81ddc3f5406d20c0681a1c2f1c0e82073d03a1848441472053b045881dec114e08af04498224410fe07e1002a8005c0eca0bdd019d8093c02760139081a8487c2036076100278123c0eba03430275812ec0536039b013380ee20537075d010c81d940f060f9f01a980a6c1a1d03b983ae81d84009e08930448821fc0eca0bf103a681d0c1886039b01d481d641c020105005280e9c082a116103c040ea6114e08ab0987821fc11220c4307838103421d6123d06a283544211d03a783ac838041749039b88d081df20687077b00f5809a4180e129f03be80dc413c6078280e5c086c0ef20bc703a081cf40e861211051c822c40ef6089306b9801540395) (ReplayFast.packedGroup 2 0x8af0442821fc002e076500748093c027e074d03da838040f32022903c08499c0212077700628156c1dfa09e5030c81e0c020e077907628421407e201ab82cb83e22020f081500f584a7a014f085101d98317410d20861061b8225c0f7e0a448052c35cc00aa001703b2803a4178e0741039e81d0c24220a390185804e4206a121f00e580d0c0802))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x77900f58041c180e078308fa81dd2039700a5002a82f1c0e82073d03a1848441472054705ee81df411b604ed0382840d4243e0d7304628013c08fa00a7045881dec1156) (ReplayFast.packedGroup 0 0x397024f0276830dc03960a45000a80ed4072a))))
def a11 : List (Nat × Nat) := [(82,0x14106603241500870260104052018), (83,0xa083a01b00d006482e01600a004c822010e0350120060010005), (100,0xf107083601aa0cc05001f00c004c), (103,0x5141e606a0330190084022), (130,0x9a02d00fa06d03501980c805d02d010807803801b80d404802200f007002400a), (131,0x5801c007f030815c092041), (133,0x17007802000fa071035814009e030), (213,0xfc07883ac1800b405802b414809c04601f408202c), (229,0x14107c83c41d00e006c03401980c906302e01680a904c822010e08404001c00c204c02080d40520240100060010005), (260,0xa083e01c00cc064821c0c20570260104052018), (269,0x1980b402600a404a005), (333,0x5f81fc0cc06002d81600a604f02380c2057027813008202e), (386,0x7c83a01b00d606a03401980c906302e016c08804202040f004c), (399,0x9a02d00fa07103681980c805d02d010807803801b80d404802200f007002400a), (461,0x7f83e41d00d006602bc0e004c), (467,0x2580cc05601f40e204c01e00d4052005), (468,0xff07c83981c80d505b02d015e0ad053028814209904900dc06a02e), (476,0x9603fc1f20e807303901b00d506602d81680a605082640f004c02080b8052005), (477,0x16007002640f206102b813c082020), (484,0x1a20cc0648204098041), (512,0x17807c03a01ac0cc06482d81400870260104052018), (519,0x6c507503981c80da03501980c805a), (522,0x1f80cc03881b409802d), (531,0x7f83e41d00d006601c009802e), (532,0x7c83c81920ba05b02cc0f2049), (552,0x7c83a01b00d606a03301920c605c02d811008404081e0098041), (554,0x160068833019208002b8154098041), (555,0x7f83e41d00e506c0314170078)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77507c181d8404ce0c8f014280a24141a0301065081fdc05b209f0803fc02940ef6024f00a082f1c0e82073d03a1848441472001703b2803a4002610f703bf801741faa080103a68481c00aa0f43011e808fc1036052f003482f7406161035090f81d2c014e029b06988261417be0ba1007781ddc171a077507c18216c115e08a70455828ec04460a4d051e80e74147e03b503c7811bc143e0761072e82ac4059e007f073240a6e014a077b00a082f1c0e82073d03a1848441472001703b2803a4002610f703bf80174049e0fd5040081d34240e005507a1808fc047a052f003482f7406160139081a8487c17e206e901368319c0dea06f707798022405fe0703003181c0425c2078106fb81d8406f20f65023783d3408820885045381214221a06e102aa8412409ca0b4a8052c0504178e0741039e81d0c24220a39000b81d9401d20013087b81dfc00ba0fd5003481d34240e005505ee80c2c206a121f0458823640a860f8b03b08029401de026d08cf808261c5601e186fb81e0201df10f703a181d34240e0bdd04c282f7c17420f83042d8452c149900a7887b801a40e86074d0903840d40e7a121f0379800c4130a0ba107c182932014b0bc703a081cf40e861211051c81dfc1faa0765007482f740ef20dbb022780c0c1a620da0802ec1d940696036b01b480d9c0f06077b002d807841bb6075d03bc836ec1bc50013802a8005c178e0741039e81d0c24220a39009e80294002600a703bf84b7400b900a783b282f1c0e82073d03a1848441472074d02a3811f4014e00ef01c081dec06d203710061403be178e0741039e81d0c24220a39023e8151c10a20bdd038381c140c4e00c303bd822c419f611810550821a40a0a04508061c18a40e9a036101a980db40f02078303be8433c211900a785e381d040e7a07430908828e408fa054705ee82b6c223a03cd03bd81c1c0e0a035304bd81e0a002700a5002a8005c0eca0bc703a081cf40e861211051c80c2c027a00a70077808240a8e001303bc82b6c0799001386b98093c00aa00a5007780c2c002e076500538082401860761002782f1c0e82073d03a1848441472047d02a3803a417ba033b009f8004c1c0a0775014d8224c11b2005b01d980ec418ba0801010c80eec10d2055b04e08141c0c4e061903c180ae605160d0e814dc029c178e0741039e81d0c24220a3905ee8015401de024f005280c2c002e076501048030c00260e0507af81dd41c1a047d02a3835cc067601b1009d81d341c4a131507ab838a41c460bab03bd81f84112208af0453808640776097f01dc80a6a0027076105e381d040e7a07430908828e408fa054706b98214417ba077700098115424ca016b8434832c201870bc703a081cf40e861211051c811f417ba00c304498236400b608d108eb82b741002016a8104c2f1c0e82073d03a18484414720bdd03bf84b741faa026703c08256c23320e2b03bc81ddc222a07608077c029c014a001703b282f1c0e82073d03a1848441472030b0134803bc0efe12dd010483f540f02021588cb81d8201df00a50053809a4102e0bf1015e81bfc055206fd0374835cc10a20055000b81d9401d20bc703a081cf40e861211051c82f74049e0139081a8487c0a8e047d0382803bc0ec2004f004680224152e0065020481d7415b6087503bc8085405720f9f01c78229c130102b983ae821d41ae60761002782f1c0e82073d03a184844147200a5023e8151c00aa001703b2803a417ba013f009d81d34268a0781008480e9c078212b306a88156c199203b9062e408560ec20d73042882f1c0e82073d03a18484414720bdd03a681ddc0026045509aa8499403970869092a403be178e0741039e81d0c24220a390052811f4014e0bf1015e809a4102e06ff015381bec1ae6001703b2803a417ba024f009c840d4243e00ef03bc80e54099e0add088e8434c071a0885044881dec0eee004d093381d64154e07808077c02940e0a00a701348205c17e202bd037f80aa40dfa0797002a8005c178e0741039e81d0c24220a3901278063c206a121f00e581ddc21fa045500f38062402a20775010a8014410ee0ee50077408560eea024f002a802940e0a01cb03bb81bcc178e0741039e81d0c24220a39023e8151c10a20797000b840d4243e074d04348218401de125504588455c230206f9099681e0406ea1291048e82e7203970bc703a081cf40e8612110168828e2014f00a5042880154002e076505e381d040e7a07430908828e40616024f03a681df411b608c5005381d8408de01cb01048151c0e0a021503bc80ae410d20867092a83c64078e0e2f0168c340c00e602cb816881dea05730bc703a081cf40e861211051c8151c0efa0bdd080d83b941e22077703bd845d42246010703ba81e041abe0782810ac2f1c0e82073d03a1848441472054702378236c10a20bdd03a680e54099e111d086983c4424aa077b03bb838bc224610cf03c04082601d20bc703a081cf40e861211051c82f740efe12dd07ea809b40f02095b017f81de405920395086981dda039700a703b081df411b600a5002a8005c178e0741039e81d0c24220a3901858093c1bf207790061810041162020903bd4030e178e0741039e81d0c24220a3906fc81de408de0bdd03a68151c196213150264821a40ef60775080d83c44018500a783be8236c014a0055000b82f1c0e82073d03a18484414720bdd01858072c0a8e047d005381b8c19620f57043483c640423043d01da4072e0eca00e903bf84b741faa07810165838ac0606026d06fc836ea014f0d730027802940efa08c5046d8214400aa001703b2803a4178e0741039e81d0c24220a3905ee80cec049e013f081a8487c0a8e047d005381f8410fe08b104578229c1156077b00e58133c0992086b043481de40eea03b501dd8301c002a0e2100f58156c255202ed02838189c0c32078307ce80a6a03970bc703a081cf40e861211051c840d4243e0bdd002a835cc0efa08db005282314009e0547023e8029c1162077b03f0821440395) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe3900188256c18ce030303ba80344179202670468804640f06077d069881d740eee0e8d016481e0200ff00a503bd8200402820bc703a081cf40e861211051c8005c0eca00e90009843dc0efe005d07ea801a40e9a120703ca8015417ba030b015e8093c02721035090f82fc40eda074b029783d0c047a007f04498222411b608d107c581df4271e) (ReplayFast.packedGroup 1 0xff0fd5000b81d94002610f7003481d34240e0055007482f74061601e300a080174014a077b003f81de41b76))))
def a12 : List (Nat × Nat) := [(9,0xa083301920870260104052018), (46,0x9b03301920b605482641020790260104070007), (63,0xa083e01980c905482641240790260104052018), (97,0x8003e41d00d8066032417008103c0184098041), (119,0x5041d00d806b83401980c9050026410c04c02400dc04c008), (181,0x7c83601a00c9054825c10e048), (229,0xe806c03401920c4051025c124087), (240,0x1f00cc03f01f00f2058026012406a018), (260,0x17807c03300fc079034016009804902080d4052018), (264,0xd805c02d414a09904b022006a018), (266,0x5e01f00cc05a02000fa0790340160098037), (348,0x2fc0fe04001fc0e205e02b813c082037), (357,0xb003f81c00cc02b8130092041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x761064e804240eb20c8d013c8432a01df0bf1050681df40e86074d090381e5421ee076505e381d040e7a1211051c82f74057a085b042e8452c07620a4d02398066c0ec202ab02168396c0212027903ac82a040fd209e6803ec030c178e0741039e81d0c24220a39003f8151c002e07650009843dc00d2074d090381e5400aa00e905ee80ca4049e0139081a8487c17e20289040080a9400fa0d310276813ac0eee0051025f8216c10ae085d08d5806cc0ef200ef063483d0c099a08910453822ac0eea0f83088f82934141a078301ce800bc0bfa130f01da811cc08fa0761064e81d6403ca0fd500e4809040ae602d703c083e2402120c8d02ce809e40ef902d7832d8246426c6062e816ac241c254901e583ac81e0c0bfa080103b281cf40e820d7f011f808f417c210f9040d81e041502065b048c804540caa0c4b0731406ce00a20801087b81d94049e014103a6800c422ea01e5016783efc149a077503c181d740faa05c108788131c17c20781032d8353c18960653017683eb200fb02a501448200401860bc703a081cf40e861211051c801fc0a8e001703b28004c21ee006903a68481c0f2a0055007482f74057a024f00f18063c02721035090f82fc4102a007d03bc800c4020e01eb00ab8017c0f06023d03ae80e6c05ae026900418022422e602a700c481c140dea0063037d8082c0eee12ef00d981e0403b2060108ef401f6054a028904008030c178e0741039e81d0c24220a39003f8151c002e07650009843dc00d2074d09038015401d20bdd0127804e4206a121f003e811f40e0a02d503c180d0c0efa02d101ba81ddc097a124709508275c1f06003300288293206eb077d040a81d34223e01f305f081dd40f020c1f0337840740b4a12e681a1c005c0eca00e9002a81d0c0e9a00130903843dc00d2007f006180a24100202a5003e80b540f060bc703a081cf424220a39023e8205417ba02bd0127804e4206a121f05f880b5c04d210bb004484d4c057e028f003181dd40eba020b0262821e40eee0c21028440b560e0a0bc703a081cf40e861211051c811f40a8e0bdd0127804e4206a121f05f8817f4181211df03be81e0404d21123004481ddc00c6020a803ec0a24102a02a5006182f1c0e82073d03a1848441472007f02a38005c0eca0013087b801a40e9a1207002a804f402720d0b003e809a402fe077d016a81e0c0592098a816ac1df41002024f009e81d340e860c9503ba8491c0eee0be103c083cf41dea05268152c0a24178e0741039e81d0c24220a39003f8151c002e07650009843dc00d20055009e804e4206a121f045880b540ef200ef037c8342c00fa026903be819d40bb202c9039c81e0c054a05270110831840ee902d58144801fc002e07650009843dc00d2074303a68481c0f2a005500748050402721035039e8487c006202cf03c180b540df2005f068581d7404d2039a816ac2f1c0e82073d03a184844147208b102a3843dc0e9a120705ee804e4206a121f07b1813b409d6007d00288215c1d1208968144c030c178e0741039e81d0c24220a39003f8151c002e07650009843dc00d2074d09038015401d20bdd015e80504206a121f03bd822c4051202d504bb819c40cca078103c180d0c01de077901a5c00c4059d034383be8205c04d20b0509a980afc0eb20775072b81d7205ab028903be82f1c0e82073d03a1848441472077b0458801fc0a8e001703b28004c21ee0069002a803a4057a1035090f80b54238e00ef02b081e0c04d202d989a981dd205ab10f703a181d34240e076505e381d040e7a1211051c82f7402820779001883a7c059e0e9b03c1829340ad20f828144c2f1c0e82073d03a1848441472077b0458801fc0a8e001703b28004c21ee006903a68481c00aa0bdd009c840d4243e113b016a80b5c09d600ef014440b5e0dfe0269068540b560272001703b28004c21ee006905e381d040e7a07430908828e400fe05470168819d411620055009e8176405920783058b80a9205a30bc703a081cf40e861211051c8231400f902a583c18030c178e0741039e81d0c24220a39003f8151c002e07650009843dc00d2074d09038015417ba033b00d8804f402721035090f82fc40bb20ecd0293839f41a1e0c6108b381de40eea0f8308b9803bc101a0e828061c2f1c0e82073d03a1848441472007f02a38005c0eca0013087b801a40e9a1207002a806c4206a121f01e480b440186077b0458819f41bb605790671803bc0f06056703ba83e0c1b96015301a280d3c163601a503c081df41e3e075c8061c0f24178e0741039e81d0c24220a39003f8151c002e07650009843dc00d20055009e804e4206a121f05f880da406e2035301b68030c0f06077d023e845cc00fa02a48168c01fc0282001703b2803a4002610f7003481de4006202cf03c1819a4178e0741039e81d0c24220a3902a381d34240e005501688017408fa00c303bd822c40af20cfb02b5838da05a3007f00a08005c0eca00e90009843dc00d20779001880b3c0f06066905e381d040e7a07430908828e40a8e074d09038015417ba013d009c8342c00fa02a503be80db404d2077b0275822c41d3e05788152c19a4054a02c902ec40b3e05ce0bd48164c0e6c053705b50142c37940eb9007f8009843dc0e86074d09038005c0eca0bc703a081cf424220a3905ee804e40efe007f06858099c0efa08db014280d2c06d6036903c181dec116205430684815e41d3a0289874f81de2050b0bc703a081cf40e861211051c82f740efe001703b2804e4002610f7003f8342c04da005503a68481c04ce077d069981ddc11b61035090f801a401d20bf1004383f54049e013d0052814bc130a0f7107ca801f401de077507c181f84116208a7045581dec223e104303c182dac141a0d7f049784c3c0f0205a306cd835bc1d1a0655004a81d74014f1037005a402960efe026703be81d9400d200e90185805040ef20dbb001880c0c01a20bc90164804640f060781074681d7200ff0bc703a081cf40e861211051c801fc0efd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc4b00f2c4af40eb900ef803e823440eea005b0127823640fc600c304008072404820223010b811540ef20bc703a081cf40e861211051c8015400fe111f03c183f5422fa01f303a68004c240e0f83046d81df4112a088904498151c002e0765087b801a401d20bdd0194804e4206a121f00778270400a20a4d01ce8267422960f03023e8216406e6) (ReplayFast.packedGroup 1 0xef851c83f5400fe05fd046d81df40a8e0013087b80154002e0765009e803bc0cb6062f031f80a260caa))))
def a13 : List (Nat × Nat) := [(62,0xa083401980c90260104052018), (63,0xa083e01980c90260104052018), (82,0x2820f806b03401980b604001a40b00550260104052007), (83,0x12e05f82b808203001780a804c00e), (97,0xa083301920810260104052018), (119,0xb2457d0a083fc1bc0d7068833019207e03e81640aa04f0260104052018), (217,0x5041f20e407003301920c706002d810c080030815c0aa04c02080e004c008), (242,0x12e06602fc15c071027813006e007), (322,0x97033015c06e026010406e007), (324,0x12e08003fc1f40f606f03300fc071027813006e007), (333,0x25c0ff07883bc1980ae026010406e007), (356,0x12e07f83e41e20ef0740340198070026010406e007), (359,0x13605b01fc0ae04101c00dc04c016), (360,0x12807883601980b102600a404c018), (362,0x3f41f20f507783981560a2), (363,0xff07e83e81f20f607403981bc0d805802b41480a204601f80f002c), (364,0x170078033819807f03881a0098041), (421,0x13605b01fc0ae04101c00dc04c007)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x330709403be1002011d019d8093c027a02210632847cc18e20d2d007740bc6233607748102c1e5c17ba087f043c8452c0eea0153052640346002e076505f8803a402721035039e8487c00d2008d03be8245c00fa039b03c180474017a001303b9802ec04da0263012d80b440f2e0bc703a081d0c24220a3900a081db40e9610a707fa823fc0b5a117f0496817640ec20781033a819e406a210ef0084832740ef608010506800bc04420bdb018a400be1002011d03c980cec049e0141012080bc40fee0205006884ba4005e0a80818ac0884225a07748178c1e5c0f26033b0127808fc0482016d03fb80814149a0f8f04f8800bc062a0a81019a81fb410860a6a805ec004c0ee600bb01368098c04b60139000b81d9400d2008d03be80b4417e200e9081a81cf4243e0917003e81e4c242a079705e381d040e861211051c82f740652024f00a081d340eda074b03e881f340faa07c503d281f0c0f820f8302498225c248a075d03bd8229c07360c6107da83bd40b6e078301b881e041656011d01678448c187600d903bc81ddc05d60d2508bf824140ec2010901528021c193a10a7005e81d641842059d012083eac064d02a5823e80f74237610990315402ee206a073d03c984854002e076500348004c01d20bc703a081d0c24220a3900c7804e4243e0bf100418022400c600bb03ea81ea4029100bb85f88005c0eca00e9009c840d40e7a121f0034802340efa091705e381d040e861211051c82f7405a2008308b98022400c60409003e81e4c242a001303b98063c0e9a00bb03bb826641bce12a106df83ebc0fc2087f045381dec00660e4f026182054141a0fc900c081dd41faa11bb015283ed40b6e03dd07c983492054b077d03cb81d9406520141009e82fc40e9a075d07f9804641bca00b504758180c20d605ab00688025425ce0ccd08bf818ac203e075901b881e040ec2103303c1816740212025d819580c9a01770bf1000b81d9401d20139081a81cf4243e0069004681df4122e0bc703a081d0c24220a3905ee80b440106117300448018c0812007d03cb8004c0ee6024f00c7802ec1162077b00f98499c19b2078103ba824b41dea015b82d583fca01770bf1000b81d9401d20139081a81cf4243e0069004681df4122e0bc703a081d0c24220a3905ee80b440106117300448018c0812007d03c9848540f2e001303b980ca402820f8b087481d84149a0ca100a981d640eea110903ae83fcc0232106b02d5803641ade059d0809817640176078103bd80dc41919008d803e840d40e7a0793090a8005c0eca006903cb8004c0ee600e905e381d040e861211051c82f74049e018f009e804e4243e0bf1040b809a40106008908b98018c0292015700a981ea40f5a015d03bc81dd4011a0917016881c440812015b03bb809742212075d07f9827440c0607830140c198c0c51025d840b81f841162077b01b6807cc24ce023f03c0830a423be019b830183fca02b707650034803a417e21035039e8487c01060bc703a081d0c24220a3905ee80b440112006308b98245c0812077503c9848540f2e074d04cc84a841b7e087f04558130c02b6060308428144c220e0ff280adc2fc4206a073d090f8020c0dda0711048b8022400c611730666818a422fe078102e981d8402120ca104f381d620293077300c180614029204528046c04e4002e07650034803a417e21035039e8487c00260773013480224102e007d03cb81e4c178e074103a184844147202bd0127805040eda074b05268055c02a6015b00ae81de40eea008d03f0821fc11620a0d03bd80db4217609a10153820d4013e00c303c180474051e00d106108090405c600ef83fb827c201870de104914023600260773000b81d9400d20797081a81cf4243e0a4d00a981dd402ae077900ad803a417e2013901348020c00fa0793090a82f1c0e8207430908828e417ba02bd00a0804f40eda074b07c581d84011a0c8f06508225c10f2075d008c80974181600b506428034401b2078303008213c15060a8f080b81b7405e1007d881a81cf40f261215000b81d9400d20797000981dcc01d20bc703a081d0c24220a3905ee80af4049e018f009c8487c17e2089303f1801f40eee00c301d8843a406f20761002a81df404d20c8f01588328411a6075903bd8200406da01f30933843e4134202a700c181e040b4207a90140829cc1419005583cb801520187001703b28004c0ee6007d03bb801a40f2e00e905e381d040e7a07430908828e4049e0139081a8487c17e2074d0239811f422e6076105cf809a404da0c9d03be823741a420bd703bd81f1410021267052681e040062066f06b781de416e2007f03c180d4c223d007f833782d242349007d8449840d40e7a0793090a801a40f2e0bc703a081d0c24220a3905ee804e4243e0bf104cc80dec22e603b70134800cc0efa0055869082f5c1ccd0013800b81d9401d20bc703a081cf40e861211051c82f7402721035090f82fc40e9a00130903843dc00d2007f02a3801f411260889002a81ddc224e0f5b025e836fc08fa13af03b0401560e86074d00098481c00fa08d107c181dd411b6077d002d8200411b20895044481f8c112600c305e381d040e7a1211051c801fc0a8e001703b2843dc00d20055007482f74057a024f009e804e4206a121f05f881154223e077903c1817f401de0d7f011f82f840f02065b01448072404ce138f08b98066c21d20a4c80e4c196c0bfa0547081a81cf4243e0bf108fc818bc23ba0087031d818f40ec20c9d00298106c0eb100ef8127801f40186045503bc801fc11a20775002d8200411b2111f03c1817f411b6077d044a822240fc60bc703a081cf40e861211051c8151c002e07650009843dc00d200550074804f402721035090f82fc41faa01c90120815cc01de0781032d847e40c5e11dd004381d84193a005303ac80a240c76063d020d40a26051207828077c093c00fa00c3022a81de411a20775002d8200411b2111f03c181f8c0392024102b982f1c0e82073d03a1803bc2421) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x783008e82f1c0e8207430908828e40f26121501bd8021c017a001303b9802ec04da0263012d80b440f2e0bdd0127806c40282074d03b681d2c125a05d90665833740f020675033c80d442252077b0083836fc10020779026182834040a0897045382cac05e200ef069282414210a117f03b0843bc02120c9d001783e5c062a0c29026a829341a8a) (ReplayFast.packedGroup 0 0x3be206a073d090f801a4011a077d048b801f40736))))
def a14 : List (Nat × Nat) := [(9,0x5041980c90260104052018), (23,0x5041fc0e005b023010007f03e81c80d206603201840bc050026012408404101e00e006e02c013008802400e0068028010007), (42,0x141078834419804c0130058010007), (62,0x5041f20d8068833011804c02080a4030007), (63,0x1fe0fd07c83c41de0e806c035c144078), (70,0x5041f20d806602300e204c02080a4030007), (93,0x5041f20d806602300d004c02080a4030007), (94,0x5041f20d80660230098041014806001e007), (97,0x2e00ff078035c1a00cf0630238100071034014009c030), (104,0x2820f906c03541980af054029c11804c02080a4030007), (119,0xa084a01f20ee06c03541980b605782a014c08c026010407003701800a4030007), (164,0xa403301900a404c823010a068028013008c008), (173,0x7883bc19e0b6057029c10c026), (205,0x7c83dc1ae0b6057029c10c026), (228,0x12807f83f41f60f9074035c1980c9058026411807802600e0052026), (302,0x2f80fc04001fc0fa07703a01bc0d803c), (320,0x7f83e41ec0f10740360170078), (324,0x9704001f40f606f03300fc071027813006e007), (338,0xf907b03a81d00d806b835415e0a90538288132078), (376,0x29c0ce06601fc0c2050026012405e007), (394,0xf1077033018c08e03f81840be04c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8dd03bd820041a42088303f18224c0e7a103509118484c0ee6024f03a680054040a024103c1816cc0bfa05f702fd82dc40ef20d63060380d840f010241840081502040b075d046e81dec11260bc703a081cf40e861211051c807cc03d6077703bc80e540bfa0175008981e0a002b076103bd81cf4206a1223090981dcc178e074103a18484414720bdd00c7804fc0c5e020503bc80e5419ca03b7000a808840eee10fd011bc07cc030d022183b0817840ab1020583bd820040ee6024f00c78041c03d60c0703c1846d406c20d7d04c181e02035b077b040082144178e0741039e81d0c24220a3905ee8093c03c60c1b054a80e540ef201eb08138301c077602ed033c818a2018b077305e381d040e7a07430908828e417ba018f009c840d4243e0bf1003282fdc0f36079d0043811f41836039503bc801f603d611b4802fc22ec00bd001185e381d040e7a07430908828e40022077b0458844ec0cea0b77046f800cc206a002f09118484c00260773000b81d9401d20bdd0194804e40e9a05d902eb803140eba087501cd83c540b6e05ad03c181efc1df608a3003e8421c162e0e8102ce83adc1e16078107f883c0c19160b9d01a28356c0ec211ed05e540316178e0741039e81d0c24220a39000881dec1162113b033a82ddc11be0033081a800bc24461213000b81d9401d20bdd009e804e417e20065008c801f41e2a049303e6821dc015a00ef03ba401f60cea05d705e381d040e7a07430908828e41162085105ee840d4243e0bf103df83bec11460e81020c81e04173a0f5b03b08013c010e047d07618102200230033039e840d4005e122309098004c0ee6001703b2803a4178e074103a18484414720bdd009c8487c17e208150008822c40cea007d03ba821dc1b7a075d00328023405a2049302ec816ac018a075907898013411420fbb0043403160cea02d102eb82f1c0e82073d03a18484414720bdd081a8487c17e2074d020c8421c018a0761023982faa018b08b104288013c010e047d020481b941d85007d8008819d4178e0741039e81d0c24220a390458800cc206a002f090982144002e076505ee80cec0e9a007d03e581d74073608bb078a81e0c0bb203530753808841d9a05ad02d381de41cfa0c3908a7822840ec2104d08f78388200fb0bc703a081cf40e861211051c800441162001303b9820541002103500178488c2426001703b282f74027a121f05f8828340f7e0e01078a823040eba00ef0713400460066001703b2804f402720bf1003e81dd40022075d0032804640f9602d10077802b20023007d03ba8004c0ee608150400800cc206a073d00178484c10a21223000b81d9401d20bc703a081d0c24220a3905ee80cec049e01b100c7804e4243e0bf103b681d2c10ea039b03c180474020e0353011081de4192a111f063280e540eee09b3080d81d84009e0d3906728331c01760ecd019984734034a01ad017580b9405c6081f042281f3c0f9200c503d080044030a026304c9836d2018b076107ea82144027e013900628156a02eb0bc703a081cf40e861211051c82f74203607610428804e40766126d0062c11f4148a01750701402ee11760cdd059582264114e089707d08413200fb0033039e840d4005e122309098004c0ee6001703b2803a4178e074103a18484414720bdd0127804e4243e0bf1043b801f40f06010703bc80e5409ae0ff1075b80b4401760d3902db8013c01a20761080d81dda017701390019840d40e7a002f09098093c00260773000b81d9400fa0783008381de409ae0bc703a081d0c24220a3905ee821dc072a0ff1075b80b4406a60815040082144244600e9009f8487c0e9a075d0046802ec0cde0781093381ddc20360761002780424091e047d01f880ed4002a055b0062818240c36020505f283e5c0b4a05cd0946814740a020f1a8102c0cec049e0241005ec0c7413fd00bb82ec8175c0b4a05ab0973811f41bfd008d80c7804e41faa026d0651401f60cc605b101cd8176400bf075d003280b420067073d081a800bc2446001303b98005c0eca0bc703a081d0c24220a3901278063c0272121f0299815140a96053f03bc81dec0eee10fd00838205424ce018108da81e0c0f020b9f013481dd40cb6077d06af8348413c608c1046281d740eb20031802683382005f001303b98005c0eca0bc703a081cf40e861211051c8093c031e1035090f81e4c0f2e00690017814cc0a8a077903bd800c4020e0157040a8467400be0783052682e7c04d2075d03e281df41a42039a8017c40d40e7a0793090a8005c0eca0069007482f1c0e8207430908828e417ba0139090f800bc110a086f042980ec40eb20473023e832740ec1002f881a81cf40f261215000b81d9400d20797000981dcc01d20bc703a081d0c24220a3905ee8093c0272121f05f8801f4011a077d048b80b44017600bd01028176401a20675033c8198c06a2077703bd81e0c005e0801023e84a8413320033043f8293402a6016d00ae81dd4225a023e8102c2fc4002e07650074804e4206a073d090f801a40efa0917000981dcc178e074103a184844147201b1009e80b240f060ecd0293816dc0eea0dcb06608054c034a07790110808dc2156077a8068c1df4125a05d903c0819d424ce077a8017c40d40e7a121f000b81d9400d20139007482fc4010e00bd000981dcc0176026d01318096c011a077d01688245c00fa0793090a82f1c0e8207430908828e40652024f00a0804f40e9a076d03a5803440eba011906f28302c016a00ef03ba816e4125a05d90665833740f020675033c8198c06a2112903bd81e0c1b7e0801079d8041c0986009503bc81d640b3a05970842845fc0ec210ef0084827c4005e07f704ed403be0efa0299014f8262c0f0500d1805e82fc4002e07650074804e4206a073d090f801a4011a077d048b801f40f26121503cb8004c0ee601b103a081d0c24220bc701cd81e0c01a205b702dd81dd41b960cc100a9806940ef20a4d011084a6c0ef500d180688005c0eca0bf10074804e401dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1211051c81f8c11ba11d700c081dec002b01f303bb400460272001703b2800cc00be073d081a800bc24461213000981dcc01d20bc703a081d0c24220a3901278487c17e2001104498220c1a4208dd03bd82004018a075d00d6811cc08f6047d03b08013c1c060d39066f800540cf2066302e881e0c16560113064a8447c071e017503bb400560eba) (ReplayFast.packedGroup 1 0xbac447408860f5b03bc816dc0eee01e706e5848c202271035039e8484c0ee6081500c08061403d612f503bc403160ee60bc703a081cf40e86))))
def a15 : List (Nat × Nat) := [(8,0x2820f907883a01980700260104052018), (10,0x1a80cc0308164098049), (23,0xa083e419804c02080a4030007), (24,0x128054010406e02f01680a4010005), (25,0xa083e41b20cc0260104052018), (47,0x12807883601980b102600dc052018), (62,0xa403200c20570278124088008), (70,0x50419009903c814009203701780a4010005), (93,0x1fc0f907883b81d00d006602d815e0a604c823811008403f81c006e02e), (94,0x2fc0fe04001fc0fa07603a81780ba02f), (98,0xa403e41e20d1066032016a0680260110030008), (104,0xb003e41dc0e8068033016007002a8130092041), (119,0x1f20e80680330160070037813c09802f), (137,0xa403301900af05302640d00610260110010006), (186,0x5680a404001f20f107083741b00d006603201700b50578298140099044021c0e0068026012405c02500c0028010006), (272,0x4d01f20f506a833016804c02080e0048014), (283,0x14806401840aa0500248118088008), (288,0x5801c007f030816009e041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4500128496a005f0dcb0008803d4177a018f009b840d40e7a121f03a681d0c0ef201ef000b81d94005e001303c0801ec069200450905800942426122301f0844c200f7077900f7820540ef60dcb07e281f74206a073d090f837440eee007b0428835cc08ea0d7d000383e8c0ec1007b83bc807bc1b960fc503ea82ef403c6018f009b840d40e7a121f03a681d0c240e10f703ca8055c004a110b001980124149a075d00dc801c411760879062082ba40f05001380178005c0eca001100f7820540ef60dcb07e281f5401ea0bbd0185804dc206a073d090f81d0c00f61223090a835cc02ae0025001980114139e0a4d03ae82f7400e208bb0884821e40b6e0c410436837b40f06122f01a2844ec0025007b80178005c0eca001100f7820540ef60dcb07e28205c0fc600f505de8063c026e1035039e8487c17e2074d03a181e4c2426007b090580f8422620475034a802bc0ec206750027846b40efd00af8008803d4206a073d03c98484c00f608c505f881d3408ea0695023181d84009e11ad03bf8163c0a8a1168803dc04e4206a073d090f8380c0692047503b0400be002e0765040a81dec1b960fc5040b81f540fc607dd0008803d4177a0137081a81cf4243e0b9f012d8098c04da017300b481dfc06a20dbd03ae800cc00f607810017816c40ad2098d0448844ec21b210a303bb401ee0f2a077f081a81cf4243e128f03ac80134148a0ebd000381d840eee045d08d4400ce206a073d090f8488c1ae600250654400be0f06034503ae80484173e07e30008803d4177a1035039e8487c0e820743090882fc40e9a076d03a5800bc053a0d2705b882304118a075900868013404fe12288017c1e540faa07dd019d804f4015a00af05ad82d7400f603130423829141c3e000103c88264c1f52002183f58008414cd00178008807bc102a077b06e583f14102e07d503f1803d4177a030b00a0804e4026e1035039e8487c15360029002f82f74116200490428835cc10ee000703cf800140eee0761029b84ce41ba20bfd03c081e0c068a02cf075b801940eba08bb02db8005c173e026d005d81dfa002f1035039e8487c17e2126908098004e159e077e8008c0c2c0e82073d03a184844178e0a39000b81d9401d2001303b9800440efe0fd501368467c0f06002f03bd800cc0fba07e303ea8205c1f8a0dcb0089834240f02016386dd82732022705b103bd822c417ba013905f88197c1bb60a1103bc8375c0eb2005f06b9821dc1df612b10062c23140925005f881a81cf4243e10f700348055c22a1003385e381d040e7a07430908828e4005e077b045880c2c00260773000881dfc04da001703b283f54233e003303b0803a417ba018f009c840d4243e074d00c08060c25be0d0303bb835f42462120707b281de2005f030b000981dcc0022077f01368005c0eca0bc703a081cf40e861211051c83f54233e003303b081e0c01d20bdd01278063c02721035090f81d341002081501b48146403020ef1018080bfc25be07790308811bc1afe002f011e822c4223a0f650903400ce0efe026d05e381d040e7a07430908828e41faa02088017c1de40ee6081507ea81d340e8601bd03bb814941366002f09038440406f611430285817bc0f01002f83bc81dcc1ae6111306674004600260773000b81d9401d20bc703a081cf40e861211051c82f74057a018f009c840d4243e0bf100178484c244608510019800440efa0fc501348031413de0e19023e82a5c00ca006b03ae821d4116e005f0400846140226036d03bb81e7421760a0d00b1806b40ef2039506bb8359c09ae077509a9838240f0604a100f5c17f403cf0929091e406b617e2077d015e83f1406da09a10400840d40e7a121303ae821d4049e010700f584c240f06023f06db808741b29016383ae822dc10ea0bc703a081cf40e861211051c811f40ee6076505ee840d4243e111d049b81bac0e160779043480e3c1f3e01eb04b6849ea00bf0bc703a081cf40e861211051c8005c0eca00e9000981dcc0022077d009c8063c206a002f09098488c018a09ef023e809a41f8a0bdd03bd844740ef2005f03bb8079c25d9005f83bd8058c057a0017000981dcc00221035039e800bc2426085105f88488c0272077d013481d9401d2018f00628386413de0a97003281d7410ea08b705e381d040e861211051c811f417ba093701c78017c006608b101d883f14027e074d068180ddc0706022106288189c0b1601ad00f981e0c216e136480f9c0d3c051e10ba80d6c1dec0eba077d03a1837b40856120502a682ec413720775032784d4c0f050163881a81cf4005e121305e381d040e861211051c8005c0eca00e9000981dcc0022077d009c8063c244600c504f7811f417ba093701c7821a4223a077905f8809a41c32006503ae822dc10ea0851054b83f14057a121f09c7845540dde070f00a8849ec1f3d005f83ae83f140efa0765033d80dbc0cca10bb07e581e0a00230033081a81cf4005e121304288488c00260773000b81d9401d20bc703a081d0c24220a3905ee8063c02720bf1002f8004404d200c504f78386408fa071102c782a5c0812016303bd822c411ba067501d88189c16ee0689021d8141418050163881a81cf4005e1213000b81d9417e21223009c8004c0ee600110134803a4031e00c5070c801940eba08750428827bc152e058f03888205c00660bc703a081d0c24220a3901278487c230a011301b681c340eee07a100b181de4020e01eb098481e0c222607750690816cc02eb10f1027c4058e178e0741039e81d0c24220a39023e82f740676013f01ca8434c1ace0221026b80f8c0ee900c583b9809a4102e0bc703a081cf40e861211051c82f74206a121f03d18013c0302018503b08058c08e6077901ca844742036077b08c281dda00230033039e840d4005e122309098004c0ee6001703b2803a4178e074103a18484414720bdd00c7804e4243e0bf1000882e7c0b1e091702ca82a641c060081075b81d740ec207a30239803140226077b05bb822c402e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74303a68482c1866120703bd81584177a0673000b81ddc1552000f03b08304408b20885043d821b412e212590218801ec088e1360803dc116424160c330903823142572111b02c3815fc1d090017828f82bda0027081503bd8372c005e056107e281f8c002200f505de804dc206a073d090f81d340e8601ef000b8004c0eca07810339831b40692) (ReplayFast.packedGroup 1 0xb9c1d0424220bc700748163c0efe035b071582b8c0ec2077701c48436402d308850608403a61b7a00e88089c231407ee03d90074c17640b7205b1029381e0a015f))))
def a16 : List (Nat × Nat) := [(8,0x2820cc0260104052018), (9,0x2820cc06401a00ae0510260124082029), (11,0x4001fa0e106f035c1aa060), (16,0xa081780ae03e010007c03200e), (23,0x14106b03301900510260124082029), (25,0x2820cc02b813008c02f014806401c004), (47,0x14106602180ae04c02480dc05200e), (61,0x4001fa0f106b834019e0b705a82a414c0a204b02480e0036), (87,0x2300fd078835c1a00cf066031016e0a9052026012c070030016009804101b006402a008), (98,0x3c41c20a904c8238118088), (116,0x12e08003c41d00d006783301600700260104052007), (137,0x25c100078834019e0cc05b82a414e0700260104052007), (177,0x5e01f00d606602d80fa0790340160098038), (180,0x1880a40508250110085), (185,0x2f012e08c04001e20e106f034019e0cc06202c01520a4049022010a07d03801a00c0058026010407002900c8028010007), (186,0x16007f83b81a00cf063023810006102c014009c041), (243,0x3fc1ec0d806b83541740a104c8258124056), (245,0x3fc1f20d806b83541740a104c8258124056), (249,0x17007803bc0fe0710280124082029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43070c800e417ba1306806ec00440ef201ef0469803d4026e1035039e8487c173e0269013681df40cea0dbd03ae809cc0f2601a1001f8119c08e60765006e81d82007f0545013481df40cea026d05cf81d340c520627011d82314118e003e814ac151417ba1035039e81e4c242601ef05de8061c250207a103d18012400520765099c8119c051f02210313409ce0e7a103509118055c019b07c30019400fe0a8a08b103ae809a40efa0675013682e7c0e7a1035091181d340c520627011d823040eb20e010066800fa0343077900f782ef40e7a1035025984c44262e076503b081ddc08ba017982f48469a015f08d300098004401ea0bbd015e8063c02720137081a81cf4243e0bf10057807ec02f2077d013480db403020183008780aa409b212d3090981c2c0342104e80bcc0044015e01fb0009803d4177a018f009c804dc206a073d090f82fc402f212130911809cc03020b8303d18010c0d4600808139c19d4002201fb02948234c01ea0137081a81cf4243e074d05cf809a404da0dbd03ae8068c04e606a30462826dc20261311048181d8408e212e68139c21dc002200f5009c804dc206a073d090f82fc40e9a074300438123c005e0765091f847c42622076080d1c2ef4206a073d090f81d34009e004d03cf81d840eb2004308418453a02f306750057814a411a600130008803d4177a018f009e804e4026e1035039e8487c17e2010f05cf809a404da00e906de82304118a075d03ac81f0c00ce0c9d05068021c0ec2009508f8802d402bb011903b24043e03f60183062781ebc0d4600828057c14a40ac208d300098004401ea02bd009e804e4206a073d090f802b4015e0797008781f0c1a7e006700a6819d4118a058f02bc803a410fe0711036f81c2402f2015d05268008c0eca018582328345a02f308d3088c81e0c1282052680a6c14a40ac208d305f881d340e86077d015f81e0c0bfa066502bc826e4115208ad0942816f4052a0de102df84e3c06be0c51095281e02021f1035039e802bc0f26121500568158411a60529065d8004c002200f5015e8063c0272121f05f881d0c0eba087900a68057409aa018300c2807fc03ee110103bb832f40f02017903be8043c25b604f709a981d640f060665078282eec094a122c80bcc21e40a5205610469819d40b6e08bb02bc826e4110a088b0454848b41bda007100418245c07ea03f103138053e0a0a0c108087c1e040eee0879081a81cf40f2612150008803d4177a02bd009c804dc243e0bf103a681df406be12db015480a9c0eb205c70139809e410de0b1d045a813ec201e041f020d83ebc1212014f0087805e41a8a107b01c280e1c13cd0179820d81e4c0bca0f1b063e8162c13ce0081004183f9c2029014d843c8158411a60013015e8053402f204f880a6c40d40e7a00af03c9848540026001100c7802b4258a052902b0803d4177a0139009b8487c17e207c500a9833641f920a0d00ff807dc220207bf03bb832f40f0201a300408020c0126083703d583ebc201e004700a681fc407161003059c829c2034707c503cb814a40ac20011081a81cf4243e01a3052681a2c00460517030381d9203470011034f81d340e86120b081a81cf4243e0bbd05f881f14141a07bf03c9848540a5200f5015e804dc0f560069002381d940d0e0607023283044179e03fd03ac818a40cea12db03be402be015a00130008803d4177a02bd00c7804e4026e1035039e8487c17e2074d03a18484c244604d7005781d74040a029900c28068c141a079903cd80a3a053307a103d180a3e0102120b06b381a7c1fb90205826b8158411a60b7300bcc42cc18be077d00f981e0a015f1035039e8484c09ae08770056814a40ac20011007a8487c0e9a0743005780194005e07650905848fc10be060701a4807bc0a2d00af839e840d4244612130056814a40ac208d300098004401ea0bbd015e8063c0272121f05f88020c011207a3002781e6c0302076105fb807fc03ee047105b981ddc197a05e903c0802bc0efa035f08c5402be0cea09170313402b60a52056104698004401ea013d009c840d40e7a121f05f881d34173e0269013681df40cea10ab02bc836f410fe088b044881d74227e05d900748240c0b561213091184b9c10a204d70017802b4135e0ff101fa837fc010e11f1010d402b6177a0137081a81cf4243e0bf109ce8011c08e202c48017c3adc00ca0c2f03b24004e002200f505de804f4026e1035039e8487c17e207e303ea8205c102a0fc506e581dec005e0561000982e7c04da017903bf80d442156052902bc836f4008a087f0445822440eba05d90074816e40b62121303c1826bc09ae012107f883adc01590013840a81dec1b96002f02b083f14102e080d03ea81f8c002200f5009e804e4206a073d090f82fc40e86001300578080403fe01f703bf81ddc06a210d90448822a4245a020503b28181c043a10f700748163c122e0d3f003881d74047b049d061340876074210568102c08740b62020503c1408760ac20bf1080982dcc169a10f68102c16dc0b72113703ae402be102a077b06e5800bc0ac20fc50008803d4061600af03b2808141a1210ab03c18467c0efd020585de8063c02720137081a81cf4243e0bf103a681d0c0692004500218482c004612130911844c40f3e0eb7070c402be005e0dcb07e2820540fc60011007a82ef4026e1035039e8487c0e9a0743010280d24008a00af0104c008c24b5020583bd81584002200f5018582fc417ba0d09097c842ac07320783033981a0406aa077f03c0840c415d6076100b9c47f40eed00af840a81dec1b96002f02b083f14102e07e30008803d4177a030b00c7804e4026e1035039e8487c17e2074d03a180d24008a004309058496c074607ab061981eb40112120708858018c220200af03c0805cc0cea068101b181dfc267e1031017f81ddc0ec20a93028f80e2c220a0459022082cbc15fe01b98218806b6021e049480b9c23140e9a0743090581dec002200f50185804f4026e1035039e8487c02e5) (ReplayFast.packedGroup 3 0x1ec1fdc007a002303b28181c08ce11df031581e0420661267064f801e614e2100e8029c014c00f10299881a81cf4242a122305de8063c02720137090f82fc4030201830627844040f5a07af03d482f740092029900414037601ea018f009c804dc243e01ff013680604030612df09058037424461215062781eb40f5e07a90880801240533008905068006c0343006300acc1efc182100dd80c78487c03fe026d00c0803d402720183096f804dc0f260b8303d184b9424260049070c81a6410ee00390983402be00260011007a82ef4031e0139009b840d40e7a121f05f8802bc0ef201ef006e80604030612c500ac8484c2446087705c181e8c0092))
def a17 : List (Nat × Nat) := [(9,0xa083301900510260124082029), (23,0x1ae0cf066023811008702600bc052027), (30,0x16009a03e41d00e006c035c1980c405a026411807803201840ba04c024811408203801a80a4032017006802800e004), (31,0xf907083401980b805702640d204c0248104052006), (41,0x1980a502600a404a004), (60,0x31011806402a013008a02c00e0034014004), (86,0xa083e41c20d706783300d20600260124082029), (87,0x2820f9070833c1980c80260124082029), (102,0x2820cc02b813008c02f014806400e004), (110,0x15a02820cf06402881240790280124082030014808003200a), (135,0xa404a02300e106401a00c205002480e00600290100064010007), (166,0x5c01f20f0070835c19e0cc05481a00c0050026010405e029), (167,0x7a83741aa0c40520230110085), (172,0x1880a404a022010a00d), (174,0x1980b6026010407e02f), (185,0xe106602dc16a09904b02200a804c), (188,0x8003e41d00e106a82e016a078), (194,0x8003e41d00e106b82dc152078), (208,0x6202a412808804280a404a00d), (209,0x23010007c83c41d00d806b834019807803801600980380148094032005), (214,0x7e030017a0ba05602700fa041), (220,0x1f80c005e82dc16a0b305602700fa041), (258,0x170070835c19e0cc057821c0a004e0260124082029), (260,0x15a01ae0cf05b82a414409201b806402e00a), (270,0x7b03841ae0d506782dc10e056), (286,0x3c419e0bb05b82bc14c02e), (313,0x141066015c09804901780a4032004), (327,0x4d02000f907403601aa0cc05c02d00f004c02080e0048014), (330,0x14809a04602000f907403841980c804c81e00ae050026012408c04101c0064010005), (332,0xa0833019006802c014009804901c00a4032004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x121f03ac8230401de010280a1c1594115205788081c1d6402720bf104d681efc10f60bf703ae8102c19560483046481d84085e03db0701403be0efe0011007a804fc02721035039e8487c17e20057096a802040ec203fb02c780014051d00e983bd81dfc0cea074d03a181e0c130e0fe502fe8158c115208ad09428173c250d009d83bd82fc40e86077d013484d4c0f06066506ec817f40ac604b502a981e0406be0d8b06f081d74007b0bbb001cc129425090009800081dd400260011007a800f40012026903be40026002200f50009800040eea003d013681dfc173e079305de8063c027e0137081a81cf4243e000908da805440f4200490021800a40eca04670257819d405290009881a81cf417e20137009c8063c00220bbd007a8004c01d2000103ba800f404da077f05cf81e4c2426024f009f8487c0e9a077900048061c0f42014503d181e74028610fd00248010c141a0bf70291800e417ba07cd03ae8027410d604db0077803740f0605fd0840845fc044100ef845d8148c04da0675024982f2c11ba113f08b3842741a8a108701d5823c41df6050a806ec09040ef500b383bf8148c0c0e046708bf8156a013b0bdd081a81cf42426121f05f883fc424820d3903b2400260ef21035039e82fc4026e013900c780044177a00f50009803a400020775001e809b40efe0b9f03c98484c027a121f03a681374001207bf03e7838040f32079b0460801240086003902998027411060875043981d7401de00b303c1844dc0eca04670303800fc157500b384608198c12ba108105f781764015f090d06ab4027617ba077f081a81cf424260011007a8093c0272121f05f88339409260eb703bd80904010e078303318476200130011007a8004c00020775001e8059c206a073d05f8804dc0272018f05de803a404da077f05cf81e540676121f03a68283417ee019d00cf81d741176000903bd823740cea0e33029481764227e078300d18459c0b5a05a705228001c000a077703b082f2c0bd2114f0238847c41ac6062f00228021c0eca0781030483f320013001105de840d40e7a121f05f8800040eea0bf703ae822ec026e013900c7803d4002600e9001e809b40efe0b9f03ca8093c0e9a009d046e819d41c66052902ec844fc0f0601a302d68169c06a60a4506888001c00120005010981ddc0ec20bcb02f48351411e6050a804ec0044177a1035039e8487c17e20bf703ae822ec0efe07950127846240482036103c181e0413d209a703ac81ddc009a00070522400f6177a018f009c804dc206a073d090f82fc40302018303ce80544141a077903e68040a000300130008803d4177a024f00c7804dc206a073d090f82fc40e9a0743006e81dfc015e077b00fd800f40f261213000081e0c013a077900b281df411aa0663005981d7411760dbd082c82e7c0eca01d185c1825e202cb01fb007a809a406da018305c184624024301d10024402ce177a018f009c804dc206a073d090f82fc401d205b103318407c01660b9f069e402ce02760139081a81cf4243e0bf102ec82dc411820759070080134208211c2804ec40d40e7a07930909821dc177a018f009c804dc243e0bf10081815b4173e026903be823540b62066301cd82dcc0bb2075d05fb823041c010001881a81cf4007a07930909821dc0022074303a682fc4177a0013006e81dfc015e077b00fd803d40676024f00c7804f402720137090f81d04020e035301208498c0ef21189040d8135c258e0227004e82354062a0095019e813f41d9a05b102d581d7402420103012d80a1c030e100d00b28083c008a004304d784014000e0001003281ddc14fa00b306158202c051b0609019b4083e0eba1035039e8484c0ef204d7043b82f740a660ce501ca800bc24fe051d030382394041e0ff68143c40d40e7a0793090981de409ae087705de8487c17e207a103d1843f4009200430291800e417ba051d001782394010e020f834e83fb202071035039e81e4c24260bbd090f82fc40302018305c181e8c00860e1905ee83adc19c900e9890f809a40302018305c184b4c0d4a0042804ec1e4c057a018f081a81cf4243e0bf103be842ec04d2028d0143806040306100d03ce829dc1419009582db80c52007b001103a1840d40e7a074d05f882ef4002600dd03bf802bc0ef601fb007a8093c031e0137090f8488c242a029905cf809a404c6077d046a804b40ef2009501a980904258e126308c48089c013a087902db822ec1dea0c2907da813e409f600d103c08061c09aa090503bb8083c2202003d02918010c0716029c804ec206c0efe073d081a8488c173e0269004a81df411aa0263012d835cc242a0011007a82ef40652024f009e804e4026e121f05f881d340eda074103a581d740a4e07c3003380a5c0b72032d050682c3c0f7e07f7007483cf401a20ccb03c081ddc0a46009d03ac829b4150209f102cd816740b2e010305bc842140ec2117f01c38400c0085009d83c0804f40eba0bf1058780a5c0efe0011007a80ca402721035039e8487c0e9a076d03a081d2c0e86009d063784104021a0dc304c780c9c1322103305bc81d84070e0d37023881104241e062b022683fca01d308c10462831bc0eb1009583be82354002200f505de804f402721035039e8487c17e2078302d8815b4073605fd03318407c0eba0651007481f0c00ce1037046082834010e00b5004a81d62025b077b00088093c020e0273021381e0a007b077d046a835cc0e7a1035091181dfc0022013d090f814cc007a078301cd8198c22f6075d007480eac0259003d881a81cf4242a110105ee8488c0022077b00fd81dfc01ea0bbd0127804e4243e0bf101a980904258e126308c480a7c0eba07c30033800f4141a037903df8441407da0c10814fc14cc0efa08d503a6821e40b6e08bb077a83ed4062a04fb006881e04120a04d503bb8083c06f6029d883d845940a15003d83b081dfc0a661035039e8485422020d73091181dec002200f505de8093c027e121f05f881f0c00ce0a0d052681efc0079) (ReplayFast.packedGroup 2 0x76103cd8497c17ee075c8081c40d40e7a07930909804e4243e0bf104db8020400ae004d0081405160aa60cac8077c0af40026000103ba80044001201fb00f781de403fe077f00fb81ddc013a0bf10100803a4069e028b015780a0c0ef608dd033a8050c0e861251007782dfc0f02001702f08154424a500ef881a81cf40f2612130008803d4177a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15080c0c1dfc0cea08dd03a68404c0b1e0ecd05e5818a4210e046502d681d940eba016783e5844da02a307590448840d40e7a07930909804e4243e0bf103a18380c0102) (ReplayFast.packedGroup 0 0xaf074d03ac82fbc0b2e108500c08020400ae))))
def a18 : List (Nat × Nat) := [(0,0xa0833c1980c80260124082029), (4,0x14106603200b004c0248104052005), (28,0x4001fe0f607703781ba0bf057827012407e), (30,0x10007f83e41ec0ee07083781ba0d7057827012407e), (43,0x50425c12808003e41e20ed07083681b00d706a83401980b005082700fe07803801a009e04c02480e006002c0148080010005), (74,0x1e20cf066031815e08e03f81840be04c), (78,0x17007c83c01ae0d506601800a004f0260124082029), (87,0x3fc1ea0f107783901a60a2), (89,0x134074035c1aa0cc05b82640f004c02080e0048014), (110,0xb0038019807f02c013c098041), (116,0x1e20d806b835419807e03c01c40c004c), (119,0x5041980c804e01c40d004c0248104052005), (129,0x14107c83c41d80e106602ec160070034013c09804901c00a4040005), (144,0x23005f02c015c08e0380100064028008), (150,0x14107c83a01c00d006601c00ae04c0248104052004), (161,0x4001c20d806b834013e060), (162,0x4001c20d806a834013a060), (178,0xb005202300e006401c40c205702801240820290100064010005), (179,0x9702b80fe06e02780dc05e029), (192,0x12e07b03c41c20d806b83541980b005682a40fe078038013c098029), (232,0x14808c03200d006102c015c0a004901b80a4032005), (326,0x2fc0fe07c83dc1ae08003f81e80dc03e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x153002a81ddc03ee0299067f82e7c04d2026d03be81dfc00ae019303b2806fc004a0779002f804b408ce11d080dfc40d40e7a121f00088002424460d73000081dd40f8a015300c981d9400ae00f50009801540eee01f7014c809b40efe0bbd009b8011400920467000581d84037e0779009380d72037f1035039e8487c002200090911835cc0002077503e28054c03260765002b803d40026005503bb807dc0532026d03bf809a40efa0b9f00968067e0cea11f080c9c008c0307006905264052608ce0d168096c40d40e7a121f009b8093c002200f50009801540eee00090911800040eea018f00fb833fc05320b9f0136809a40efa0057002f82f740efe1215088082ef417e207c5050681efc0e9a077b006e8499c0f06078103318420422f6007f08118477423b205df01d58043e20fa0c10802fc1dfc03ee0bbd039e840d400860aa90211806fc0ec2076508f8819d40cf2118303bd4015e002200f500098002400aa077700fb80a6404da077f013481df4173e000103ba82ef4049e0137081a81cf4243e005703bc814cc0a520aa9021181dec01ba126703b081d940f06128b03c04015e002200f500098002400aa077700fb80a6404da077f000081dd40e7a1035091181f141ae60bbd009b8017c262e13a503b281514075e02a303b0401560e7a103500048488c00260011007a82ef4026e121f002a808040532026d03bf814fc0a460b94802ac004c206a073d090f80044177a0bf1000081dd40012122303e28283402a600f501948093c0362018f002b81dec03f60147012080a6419fe077f03c182e7c04d2026303be8198c021e005503bc80524025a0b70802ac225411060d73039e840d42446121f01398009400be075d002a836740ec9012d83bd807ec0482078303bf8198c206a073d090a844040f7e0bbd03a0817f4134e108103c0817a40bd60361093381d842306118906bf8403c0212081b01068088c0cb20a71053d84104062e03268087c093c00020775002b800440ef601fb012081e0c206a073d090f8063c0012122300a98051c0efe00f5000980a6404d2077d033182e7c0f8a01b1009c82fc4025a039b03bc81d7402921081003381764203e05e90043823040ec2004b03ac4015e00020775039e840d40012122300a981f141ae600130008803d4177a01b100c7804e4026e121f05f88015c03f60147008781dfc173e026903be823740cea018302ec805240ef20025071f81b3c0089018383bf81dd402a607c500d8804e4206a073d090f82304117608c503ac81d7400ce02f10526832740f06002303b0846440ec9014983bf81dd40e9a128703c1804ee1d9a0c58802bc004c206a073d090f80044177a0bf1000081dd40012122303e2828340f7e0153090a803d4057a01b100c7804f40272013703b681d0c02760183096283f2403fe01f703bc844040efe009d046e819d4028a0143092881fb4113e01490445822441162019d002b803a4069e028b05868149c055e01a5041f80a0c1066082308448403c1fd6019308034015e0efe0bcb081a81cf4243e001105de82fc40eea122303e2828340362013d03a681d040bb205d7048184a1c00ae078303ac82c341d9a07b90293806940b5a0823011a8351414f608270807406760b1e0917004981eac030f0fd70608405260cea08dd00a281d0c0286125103ba81f14177a1035039e8487c17e210d904c38159c0f060b1b00d283b340eba028b045d805b420260917004981eac00e201490023837b407160181843e830420277000103ba81cf4206a000909118054c0f8a0d7300098004401ea0bbd00d8804dc243e074d05cf809a404da077d03bf823740cea013b086c805b40ef201ef01398009400be075d002281d941176046708b3405b60efa08dd03ba8261c0ace0783058d806940eba01518766826ea0277026903be8237404da077f033a80514173e0013081a81cf4243e001105de82fc40002077500048488c0f8a0a0d00a9803d40362013d009b81d040e86121103a681d2c112208a902ec802840ef2125109438015c0fda078303ac83b34161a07b900d2828ec10460235051e83974158100a180f78472a00af077f03be81d3417961287084381e0c0b5a05af0293400260002077500098004401ea02bd009e81d340e7a103503a181e4c2426000900fd807bc040201ff00fb81dec0ef2077f03bb8027411ba067500a18051424a2005705cf809a402da0bcb00a8821fc111608910458822cc227e05d909438240c0f0612e7005081d6417de1087084f8421409b608fb02f4806041fe203a1024040286206a073d03c98484c00220bbd009d8487c17e2074d03da8013420820bf703ae8414c210e0d63005080436021a078080a8c1dec0cea08dd00a181d0c028a1251081a81cf40f26121303ba806c402760bf103a68261c21b2094f03c18159c0f020b1b03ae822ec20a6108703ac83804009a01038086803be1a5600a0802bc0044001201fb03bd807fc0efe02bd0009800040eea01ef03bc807dc0eee009d033a8080411ba014303a18051424a200f505de804ec02721035039e8487c17e200ef00a8815440f02005704c38040c0eb20e01002680434010200a1013f826da0207078303bf819d411ba1035039e81e4c2426013d009c8487c17e2074d046082fbc020605970842806041c060081004181d840f360eb702f48438c12ce0a0d05fb818bc0eca07cd03ae8172c1dc5005782a881e04113e077f033a82374002200f505de81d341122057500818061c0eb2005705f78165c0f06108509418172c250d018783bf819d411ba0011007a82ef402760139081a81cf4243e0bf103a681ed4009a1041008682fdc010200a103ae8404c0b1e0bef02cb816b417960d4480a8c1dec0efe0675046e8050c0e86014509288227c02760139081a81cf4243e0bf103a6837640aee078304488040c00ae07b5002682fdc0102075d08098163c22ce05ad05e5811c4210e0d6303b083ec40f010057844881dfc0cea08dd009e804e4206a073d090f82fc400ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf4103ba831cc0f7e0013002a8117408ca076100418021c02fe00530021844f40611005580008004401ea02bd009c840d40e7a121f05f88002401060593068b827b40cea00f703c14004e206a073d090f82fc40d360467004180026173e0269068b819d40ef900018008803d4049e018f009b840d40e7a121f0009800040eea00090911835cc0f8a) (ReplayFast.packedGroup 1 0x17e0eee009304f58400400af086f03ac40156206a073d03c9848540c0e00010008803d4177a0139009b8487c17e207a5001281eac004e))))
def a19 : List (Nat × Nat) := [(0,0x5041980c80260124082029), (4,0x3e41c20d706602e016e0780348130092029), (9,0x4a01f20e106b83301920b704c81e009804901c00a404c019), (42,0x2820f907083601ae0cc05b81e009804902080a402e007), (43,0xcc046821409802c), (47,0x2500cc06482a0128085034015009803801a80c0052008), (80,0x11807082840ae04901c0064010007), (119,0x12c08003c41d00d005802b00fa03c01800b404800c), (129,0x12c08003c41d00d005802b00fa04101800b404800c), (134,0x1f80cc026010407a02d), (135,0x1c80c405a02b0150094046022010a029), (157,0x29c0f107783380fe061028013c08c00e), (164,0x8003e41d00e106b82dc132078), (168,0x8003c41d00d005781fc0e006f), (182,0xa704001d00e106f83601ae0ce06602800e0060028013008c00e), (192,0x1880a404a023c118085), (193,0x141043011806e02900b0038010007), (195,0x11806a8310148098046022010a038010006402c008), (201,0x141043011806e02900c8038010007), (206,0x4a02300f907883a41aa0c404c023011008503400e00600290100064010007), (207,0xf907883a01c20d806b82dc16a078)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b0012800240eca00f50127804e4026e1035039e8487c024e0b9f0134805c40efa08db00a681ddc01a2121309118133c072a03cb00d1819d40cde077b093381e0201a3000103be8236c004a000903b280044049e1035039e8487c0f260797090a8064c0f860f8303ae816dc117600d080a6c000402720011007a8009400120765000981a6c024e026903be8236c02e20b9f081a81cf4243e074d03a1805340f260797090a8064c248e0f8280a6c000402720011007a8009400120765000981a6c024e026903be8236c02fa0b9f03bf800ac0e9a0743090b82ef4049e0137081a81cf4243e0bf109098488c10a204cf01ca80f2c0f36004f00d1828340ec206cd033a81f3422fe040307518180c1bfd0127881a81cf4243e0bf105a682cfc0106121303ae8133c013b039507cc400ae00220001000981a6c004a000903b281d340e861217007a804e417e2073d081a807ec03de01ff00fb805fc0ef6077903bf81ddc169a00eb090981d84072a03e5086b4004e004a000903b281d340e860001090b8004401ea0bbd015e804e4026e1035039e8487c17e2001302598108c0efe07770093807ec02f6017f00b781dec00b6018909098488c099e018f0023800ac071a079b0027828340ec207cd01f2817a41d460c3f075b80274010607750102805340eb9018f80fd81dec02fe077f009c81e7c000a02bb03b08164c07ca095901f78062e0cca078280c4c04e4206a073d090f81e5c037e01928093c009400120765000080156002200f505de804dc206a073d090f8461c07860044801fc07bc2615002580008004401ea0bbd009b81cf4206a018b00128004c0efe052d029c81de4262e07768009c0004002200f505de804dc206a073d090f81d040e86121105e3809b4002600fb094b81de2004b000100c58004401ea0bbd01858093c026e1035039e8487c0a5e054702a1814ec0ef2077f03bd81ddc04da00df040a833bc12260af90180807041d59000983a681d0c000212170008803d4177a024f009c804dc206a073d090f82fc40012077900f7801540efe0025034d8119c007e0081004181a340d1e012703c9834fc0f5e07a703d5848540eba004901be8052c102a0fc5009681dea0297018f00c482834029601588096c23640d86058d033a805da024f074d03a18485c0e7a10350909809bc07260ffc801fc1dfc08ce077903a682e7c04d2077d046d845dc0f060153033a805dc024e003e8012c01540efe0011000481de403de0001007a82ef4049e0137081a81cf4243e0045098b800940eee1223098881d8408ba05e9009682e7c04d2062b04ac81df40bfe067501654054e020e077a8096c0044177a0137081a81cf4243e00f500228010c0002035901a4401560012077900008004401ea0bbd009b840d40e7a121f03a081d0c24220bc7013680154252e00fa802ac09b40022000903bc807bc0e9a074300008485c01ea030b015e81a6c01be06c900e182b3c11a20783002a81b0411620569076f83b5412ee078103be83f14267e0e2b096d81ddc0ec20759099c82c1c240d00558000800440d92030b007a809b401be0af90362807bc06020bbd01278063c026e1035039e8487c0ef61189040a833bc039e01d3069781af40092014b00de8006c0a1607768004c0004002200f501858093c0012077f00ff809b40026069b035d8037c073201c30180813142222051707a081afc2312077a8009c09b4002201ff03a681d0c00021217007a82ef4031e0139009b840d40e7a121f03a08484417e20bc7007d84d24008a034903c981e940f5a07ab03428485401120063000981efc0fba0c110260834ba00270bbd05f88283418e60fc506e580fa4067d000d83a681d0c242e0011009b840d40e7a121f0025844f41781000980008004401ea1035039e8487c001201ff0364809b40e0a03488004c0004002200f505de804e4026e1035039e8487c17e2000903bd807ec102a000d03c98485400260043002281e940f560a0d03df8015408ba046503b08021c153a00530184401560012077b040a840d40e7a121f000882ef417e2000d009b803d403f60013002281e94141a07bf001381eac004a004303c98181c0002024f00e28462400aa05170056c35fc1f2d0055881a81cf4242a001103bd807ec000200f50127804e4243e0bf1027481314274e077503c08090424ce078303bb83024267a077d0029809a401110013881a81cf4001a0793090a800240ef608150008807ec0c0e074d03a180004242e00f505de8093c0272121f05f881a6c0d76046701cc80714231206bf028b813a4098a13a703ba83e0c0f02024105068499c0f0607bf03bb830241666077d01348024a001b000903bd8181c00020011012781cf4206a1213000681aec08ce0eb300e281afc2311000d800081d340e861217081a81cf424260b4703ae8488c0022000903bd807ec0c0e00f505de804dc243e0bf1002184c440f32000703b082fdc0eee05e9022e81dd40c56123905cf80d220013060703a681d0c000212170008803d402721035039e8487c17e2000909098488c07420b4703ae800340026123907a0821dc005e073300568020a0027074d03a18485c168e075d05de806c402720137081a81cf4243e0bf103ba8372c17ee07990021807bc02fe016f05a28417c253206f7058d81e0a001b000103a681d0c242e1035039e8484c168e08d903038004401ea0139090f82fc40d3606bb02338004c0d1e0ee1001f809bc01010009800082364002200f505de80af402720137081a81cf4243e0bf103a681d0c0f260797090a80154001a000900a98011403f601f700bd805bc0eee01bf0096829340126006702c980fe40eba1247098d802740ee901bf881a81cf40f261215090f82fc40e9a074303d383e0c0106059309234054e0e9a0743090b82ef4073208b106a0830140eee001b00fb80122025b0bbd009b82fc4008a004700fb805ec0eee0a0d002fc1efc2679000d85de840d40e7a121f05f88119c08ba046500228011c0ec201f700bf8003400bd) (ReplayFast.packedGroup 2 0xd103bc800a400561223090a835cc04e6015700348342c0326075d016782e7c04d20f8303c1823440735002b809b8004401ea002b081a81cf4243e0bbd0012800240eca00d103bc800a40092077f00008004c0d36024f009c81d34000e079f000281ddc057609ef024781d84173e077d03ae811cc00e6012d0165403460efe002b0008800040026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11007a80c2c027200010012800240eca0013034d800ac04da00df03648049c160607788015c004400020013034d8009400120765007a8050402721035039e8487c0efe) (ReplayFast.packedGroup 0 0x130779009380c820003))))
def a20 : List (Nat × Nat) := [(0,0x2820cc0260124082029), (4,0x14109403301920af054021c0d005602600e006e0300148080032005), (6,0x141066032415209804a02140b004c02080d4052025), (31,0x1648afa56808c02600ae04902080dc03200a), (42,0x1410660324130058026010406e029), (47,0x1aa0c9052021402a00d), (78,0x35c1920c6057826410e027), (86,0x16006f835c10006102f81600a0020), (147,0x94035c1980c905402640d004c01c00dc052019), (150,0x7c83c41c20d806482e015e0a204c81e0092019), (165,0x5041920a404a022010a06802c0140092046018008001c008), (169,0xb0038019807f02b8130092041), (197,0x2020f907083300fc04c), (199,0xa083601ae0d506603240f0059026012408203700c8054010005)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5109b2801b40a9a00b502bc82244115200c186f684812016b056b032784814014b04130797401b6137205770327801ae1122042a802ec1dfc08ba077702f481de40f06005d017381e040ce2055103178426c0c2d006383bf814e42632062703c08199400b90005881a81cf4243e0137000882ef401ea000703bc800a41ae6004103bb80024173e000103b980f4c0006077f03a681d0c242e013902a3813b410d2000506708013c0f3e076104bc811cc21ae077a8020c07a41e490005800081dcc0e9a0743090b80024173e000303bf8151c09da04c903ba821a41ae60011000381de4005200f505de8093c026e1035039e8487c00820049000281d8400e6047303c18435c01b9004183ae800040ee6074d03a18485c00120b9f000181dfc0a8e04ed026481dd41ae604eb075c821ac10ca0851000381de40022033b081a81cf4243e01ed002081dec1162115d03c0801740cca007304bb81d8409160eba802ec1e0c023a02e7011680d1416aa0ea7014581df40cea09ba8004c00040022000703bc81dcc07a60d7300148000c0efe074d03a18485c01ea0bbd009c804dc206a073d090f82fc4259200eb059f848ac0102008303ac81d840eba079f0036822d410ea09790023801240ef6047300f4822c40eee089701bf817a4267210d705b781104087e038f04658105c18860f6102174001e0006077f000081dcc002200f505de804e417e2074d02968001c00120d7302678418419620b9f059f8049c20b6075c8004c1dcc0a5a074d03a18485c02721035039e8487c17e21207087b80024169a0593063482e8400c50009887b81d0c0e9a120703b9814b4242e1035039e8487c173e0c69073f8018a000f000303bf800040ee60011007a82ef4049e013d009c81f8c11120895046c8016c11b608d101e481df40eea1301000481ddc03ea111f011f82f84000e0783011281e040bfa065b0759847e421ee0127003480a24173e01c88004c00040ee608d1000181dfc0a5a0011009c840d40e7a121f05f881d340e8600090903843dc1f0604bd00c9801441382005585cf8164c16990009800081dcc0792024f046c8016c002208d103ba84c0411b6077d03f18000c0efe0bbd0004808fc21da0007011281e0c004705fd075940026000207730267835cc00b6000303bf8004401ea0bbd009c804dc206a073d090f82fc4001201f1097f8219c1d6e03cb00418013c173e031903b0400260006077f000081dcc002200f5009c840d40e7a121f05f881e7c000a0761018c82e7c0b2600808003c000400aa07728001c00040ee60011007a82ef4026e1035039e8487c00060007060c81de40a5a002309098488c099e10db03bb8002400b608db00fe81df4230e039f0022400260e9a074303b98485c19620ec900044008e0e9a074303b98485c177a0137081a81cf4243e079305e28485403f201fd017e81ddc00b6000902c9834d2000f000303a681d0c00020773090b8004401ea0bbd00f18050402720137081a81cf4243e06a9035b8151c1faa06af000482e7c04ce02fb017b81df411b6006b027681de400a2002905fd8075c000e079303cb801a41e6a019307df84854214e103707c18004e184e075c8003c1df411b6073d081a8484c244604c903cf81dd4091e022d03ae846840f05000383a681d0c00020773090b8004401ea0bbd00f1804e4026e1035039e8487c00260b9f013381df411b6005d07ea8008c00d60779001482fec05c2000309098488c0f3e0007024781ddc0eba0ec907028134c0eea01d7010c808b40ef60089871981e0a0007001100008004c0ee6026703be8236c206a073d090f804dc01ea0b9f002e801ac0ef202e105de82fec0052002307ea8096404c2074d03a18485c061601e300a0804f402720bf103b681d040e9607930034848541a660777000180224264a008b03d48057c10ae03ad02a181dd40ef6110901b4838ec0eba0c7b008c80b0c18f200b506058395401b50089881a81cf40f26121503cb81de40efa030b00f18293403b207c307c1806ec0eba0dbd01b580c0a00d70b9f03a681d0c0ee61217081a81cf4243e052f06fc831dc1cfe1207087b8018e1f060192802ec1d340e860773090b82ef40e7a1035060c81de424ae0777086d807e4080d0023800081dcc0026026703be8236c173e074d03a18485c00221035039e8487c0046077902978261417420df903ba843dc005707c500c94008e1faa00110349800040ee60013013381df411b60b9f03a681d0c242e00f500a080f4c0d421207087b834cc00ba00a503bb4004e000207730008803d406160141009b840d40e7a121f00048004c18320b0301e981a4c00ba10f68009c004401ea000103b98002402721035039e8487c0ef20013001181e4c242601f1026780e540f3e038c8011c0c2c00260fd508cf81e0c0002077303bc814bc002200f5000481a4c177a0141009c804dc206a073d090f81db4145a0d4903a081d0c24220bf103a681d2c244612150011801a400ba0049004480bfc003600630353803040ec2046f07a6811040d2208cb006c841240232011b008a8243c0eba0a37050f81e3c147e002b05718000c0f020ceb0886848f41e95002b83bb80096097a050c8009c1de4002200f5000081dcc0012074d03a18485c177a0139009b840d40e7a121f05f88004c0f260023003482f14242a00470044814c403f2006303bb84cf4097a07bf055f8305c1f060f6905064004e0ef20011007a800040ee6000903a681d0c242e0bbd019d80c2c057a0141009c804dc206a073d090f82fc40eda074b09098488c03e204cf03cc8001421b603c303cf81d840eee004501c6802240a4201fd01d08219c10c200650035841dc1fc2077b002d81df41c4a0367000981e0c05ba011d093b82bb401aa0d1d019b82124106205f1041e80c6c138d001383be81d740ef60779000081dcc057a074d02b1812d424f60c5b03c0820441a8a02b7095984e3a00130bbd009c804dc206a073d090f82fc419060b4d004081d742426122303cf83c840011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcbf045b841b40d2a08b1016781dec0f0601b301b680e6a00130bf1002a400160022000703bc800a40006077f03a681d0c00020773090b803d4177a033b009b840d40e7a121f05f8835cc07a6000905cf801040eee0005029c838341c0a093b09ce826a416c204eb03ba821ac09a2006503bd81d840976075d02f48018c00ba066500a2818bc0bee) (ReplayFast.packedGroup 1 0x156240e000103b9804e40006077f087b80024242e04eb025e81ddc03d20a9b007a84e940ec204ed00288064c0f86075d07c18217410ae04bf0034800a40282))))
def a21 : List (Nat × Nat) := [(1,0x504198079026010406e029), (2,0xa08340198087026010406e029), (3,0x5041ae0cc026010406e029), (4,0x2500f9074833019204c01b80a4032007), (9,0x3c419e0cc05f029809802e), (17,0x7f83e41bc0d7064826410e056), (18,0x7a03601aa0d2064825010a054), (21,0x141043013c08c0370148064010007), (32,0x11802b815407002000c8058010005), (42,0xa084601b00d006602a4144092043015c09804101b80a4032008), (53,0x3b817c0af053028411c02e), (54,0x10007f83dc1dc0e106e03601a00af05302380c002e), (68,0x7883a01c20cc05781f80e004c), (82,0x3b81d60be05d82bc14c02e), (90,0x7f83dc1dc0eb070837c1b40af053027012402e), (96,0x1dc0da05802bc14c09e04e024811c02e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51b001d8119c08ba0465000781d84010e004b03ac822d4008a10a1033881e0404f20f7d07bf822b40af5004583118243405a609b902f98153c00870641092e400ee0c0e074d09d3818ac0f02090d013b809e41a8a07590206822d4083d0029800081dcc0a92000b000181d94002202bd00148164c08ca003b03bb807a403ea077903bd827b41a2e0783033a84d4a0077003b000081dcc0a92000503a681d0c242e002902c9813ac0006076502328002c00220bbd015e804dc24ae04bd03bc8373c03da0b6103bd81d8413da05e903c1830fc26a5003b800181d9400520465000081dcc0b2605490005800140e9a0743090b80044057a024f035284d4c0f0605ff08a9818a40ef603710980807d40ef20037892b81dda00530811000181d940e9a0743000081dcc242e0011007a82ef402721035039e8487c17e200830040800a4006e0bf5050681f142426106301c98380c0ef2076100f6807a402e6077a801bc000c0eca0011007a800040ee60bf1081a81cf4243e01390041802040052046702a48002c0e9a0743090b80af4049e07bf094c81e6c0eba1215002982efc1666077700f4807d4040e077903bd8471c1e920783042d82e1426a50029840882ef4026e1035039e8487c17e2002709118485400a607c503d582834008e07bf000c80c22004f074d03a18485c177a013705f881cf4206a079303cd81e7c24260bf500238418c006e07788007c2ef40e7a10350911848540f5604bd0023800640eed000b8008803d4206a073d090f8099c00160711036981cb420f203488005c0d9c04ce0811000181d94000207730008803d4177a02bd009c804dc206a073d090f82fc40e9a074309c783f4c172e0d8b014981e0c0eba0007043f81f3410f6087505068481c21ee000f0013801140d5200810049820d4013e000a8013c2efc0bfe002703d58253408ca00828007c1d040e7a0743090882f1c229201fd03bc8471c0ef5000b83ca81d340e86121705de81cf4008a0049059981fc40eee0a6f000584052000f075d025182fc4206a073d090f804e4177e0db106d7802040eb2004d004f8385424450005800181d94000207730008803d4057a013903f18220c112a08db046880f240efa077500148099c027202bd0008803d400020773000181d940fc60883044a8236c079208d103ba8001c049e08d9002d84c040ef20607029681df4177a0137081a81cf4243e0bf103a681d0c000a003b00228010c192a023f01d181e0c044a0b45028b8481c21ee04df03ca81eac001e0053004381194009e03f101558253412a9000f844484cf41826000f03bb4013e0e9a0743090b81194274e0781086a809dc0eee075901c582c820077000103b980f24049e08d9002d8004411a20775098081de411b6077d04418000c0eca00f505de804e4206a073d090f82fc40e9a074300fa8013c17ea003b06e78255c0f360503093a400ee0076000103b98236c0efa0bf1015e80f240fc608d103ba8004401ea0003002d807d4009e0291015582ef4206a073d090f82fd40f960777009c81d941106089500038093c11b2130103bc8181c0a5a08890449806c4027a074103a181e5410a204bd09118270400ce052705ac8014401620783081b8045c023e097f05268026c134e0225010b80e8c0eb20781057282a041252027903f484814135a005301df8021a0077000103b98236c0efa0bf1015e80f240fc608d103ba8004401ea0003002d807d4009e0291015581f2c0eee013903b28220c112a0029012f8095c000e024f046c84c040ef2060702968224c0e9a0743090b80ca40362013f081a81cf4243e07410908828540eda074b05a38481c21ee04bd00338270400a20cc704bf806a4149a078301128085c04460239041f80e8c007609a7025182b94125207810520809dc14320759050e82c1c1442076106a380424145e0a27051981e441c3e02c707c384bc2009f0777009c80af40ee6076503f18220c112a08db046881dd4000e024f046c8016c260207790303814b40efa0889044981d340e86121705de806c4026e1035039e8487c17e2075d08318481c21ee079507c1812f4141a09c1002884afc0f0609a7025181e04009e007101ec8021c149a005301d18304c156a092901c281d8400960759002e83b9c27221360802ec0a4c084a02ab002ac09e4083d004f83ae83e0c0efa0775095f81e0c0946079503bb81de40c0e052d05de82fc40e9a073d03b681d0c18860e0902158241c055601a500d4809c404ee0225010b81d641e0e004f09d5824a415ca0feb09028401c0fd20a748027c12f40a5a133d01c580f3c20f613648014c1df4206a073d090f82fc405520d8b048f81d740f06001b85df84db2000f077d081a81cf4243e0bf105cf8164c05520d8b048f8020c0eba078301f584db2000b000103b980f24049e08d9002d8004411a20775098081de411b6077d03f18224c0006076503a681d0c242e00f505de80af4027e046701cc83d240036000500fa81ddc1dd2037b03b08373c12ae004f0831802cc173e0d8a8002c1de4073204670303814b411a20775002d823640fc6089303a681d0c242e0c95011f81e0c044a0d71028b8481c09ce0d4109d3811820007000103b980044049e0137081a81cf4243e000303bf8001c0ef2000900028236400b608d101e484c040ee9000982a48151c15350005809c8004400020773000181dfc000a10f7000481d0c0e9a1207000381de4242e00f5009b840d40e7a121f0276813ac00a204bd042b8064c0eee07cd03e183e0c274a01e903ae81d8415360473002a8342c005208b105c58455c22120781004281df200530005087b804e400aa0d0b081a81cf4243e00690008803d417e200870417804dc000e077903a181d34240e000103b98000c0efe0009090b813ac097a077700f482a6c274a07610239813b400a2019303e181d740f9a0857025f81e540052024f00f181dec02c2126103c180e6c06da025700d98028c24890055809b80044206a073d090f8001c0ef2074303a68001400a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56308e38050c0a3608ad047084c3c15561204800cc0044206a073d090f8000c0eca0019007a807a40ef2013705de800040ee60005001482e7c0e9a05490830843dc27560743090b813ac240e04bf042e8215c18d20f8303ca8002c03ea077b08e9813b4099a1257030380144102202bd00d8804f402720bf101a780a2c16ea01a502938159c1fd2) (ReplayFast.packedGroup 0 0x45823281d84010e004b002281d62008f0779030381dec0e9a074303c18473c0cca))))
def a22 : List (Nat × Nat) := [(1,0x2820cc026010406e029), (2,0x5041f20d10660130082029), (3,0x5041fe0ee06602dc11c06d034014009e04c01c00b8052020), (4,0x11807c836419205702080dc032008), (5,0x14107c83300f20710278130082029), (7,0x8c03301920c504c01640980380138064010004), (12,0xa083e41e00cc03f81c40b20550278130082029), (13,0x2500ff05b82c015e08e03881bc0d004f01c00c0052008), (19,0x2820cc06482600e205902781300700360128064010005), (20,0x2820f906601c40d00590278130082029), (27,0x3a01ae0d006603241440920440150098048), (29,0x1f20e807303901b00d706983301920b805b82bc14808c03c01c40da04c), (33,0x3f41ea0dd06d02c015a0a404f024811802c), (34,0x2500f907a83901c20de06c03501a60cc05c82dc1680b0052027812408c030015409803801800a404c008), (35,0xf907303901b00d0066032416e09603f01800ac04c), (42,0xb005682a814808c03e81c40da02c), (46,0xb803c01de0b005782b414e0a404602000fa071028013c06002c)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 0 0x19814580064034a0527045d819d40ace0fe900a48345c23e2062f028d8003c0089
def a23 : List (Nat × Nat) := [(12,0x29c14109704a02300f907b03a01c80e106c035c1a80ce066032418a0b7052025812408c03f81e00e206002c81580aa050027813008c04101c00c0052019007002000e004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2534 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2534 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2534 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2534 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2534 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 11, outRef (320+i.val) < 2534 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 331) : outRef (i) < 2534 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 331 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 331 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 331 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 331 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 331 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 331 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 331 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 331 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 331 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 331 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 331 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 331 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 331 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 331 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 331 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 331 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 331 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 331 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 331 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 331 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 331 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 331 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 331 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 331 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 331 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 331 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 331 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 331 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 331 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 331 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 331 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 331 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 331 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 331 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 331 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 331 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 331 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 331 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 331 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 38, newAt (2496+i.val) < 331 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2534) : newAt (i) < 331 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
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
          · by_cases hp28_29 : i < 1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases hp30_35 : i < 2240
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
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9253
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9253 < 331 := by omega
    have rr := routeEq (i-9253) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9253+(i-9253) by omega]
    change Replay.Sat f (wantedMask (i-9253))
    rw [ne]
    exact good _
