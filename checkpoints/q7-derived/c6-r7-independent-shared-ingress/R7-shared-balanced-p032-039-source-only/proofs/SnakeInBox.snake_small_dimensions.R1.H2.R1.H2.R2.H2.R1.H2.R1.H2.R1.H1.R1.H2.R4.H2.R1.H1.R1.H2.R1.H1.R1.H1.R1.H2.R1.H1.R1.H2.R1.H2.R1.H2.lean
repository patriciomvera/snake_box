import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x224912931644b233115538a498c4d0f907cc3ea5fca5b168296a5a22cf1676b3ac432bb05f62fc49d8bf862e3071b4aac12cc9be4ae256d3841a20d3a6ed36a9b34b4019026012f097258c25812b4af8b6ca2a19a2c7162cb1058728e03fc1f80fa28c83e01ee0f6 else 0x42fa169dfaefc3edb2d8fdeeaa64f3275956e9f64dbd88fe8cb23f73aa1d4c7f064e3c6d9558c03d49e9d7ee7bb6f99ef57d8bf46f59b59dfe722575b7a8dfcac66f41c495c2e9b6dde2df13a99d2af15613a05932ca168939c9c86bb62af13852dc4992d5af189b) else (if page < 3 then 0x2bb96b216c5b2c6d62eb14506d2811424a065072a0421a10526329dc98a10325f92f129a45a4a185892922c24a2855633314040a20d904a36b1628b545822b389f1a98dd2243078853428837f0a30be85f20fc1780ba85d20eb8cac61e2e315b89ec45215da06869 else 0x8e3b0623938e29f72871648b079fb2c7a270b1b89acf256391369eae3ff1f78eec6e633f1798b2c5222b64908b3457c94a49f250470493a6bd2fc3fe48825e935d3ffc8ae5f47fb97c487e6612f33d546ecf871c195a1f165671b98dc4ac31b78cec5dc26caf6571)) else (if page < 6 then (if page < 5 then 0x784cfe9d8330575c3aee6014ae7604c11d7b302a486359b2ce4e95e38f1c892b8724caedc912b9c81e4031f98efc74e3771a18bdc59e295a8ed3c69bc95a4a73eb9f4e265866ce3666b36d9bb236670333285ccde91bb36a4653d7a03624a304b86606b066396c16 else 0xa3dc0e276503d9dbd1e297503f9dc51e7219908c82e40b1c18d2c5fe2a1e9134c7a93d41e9cf699afbdc1e5cf309a1bcc6689418799d075e65419a4fe30664cf12788bc3e66b33278fe41b209901c7ee3c31d58dec68e32317d8a6c48cc41decee47763ba5e0cf07) else (if page < 7 then 0xbc3b52d8ccc6763e31cd8d3731b97d8e5794bc160fd8a56bf74bba457dd4c8a66538a9ad6557164d6278eba49e2ae8d7413c35cfae757352a29534c3dc6ae2e7e73d857bcd026823429a48d176ab3beda02d31696b3e16e6b895c3ae15a04a8c545b4159f4845030 else 0xaebc24211f7d68475f52fa76e77fbbfc608af5c7ac3d5df0376d7bfde7df096d67beddbada2f80bd03e0af5b76c79cdb12eb8f3bb635d7af2f796bd63c2de1b6b17865abed6b6b7b5a3a1dd90ec7762dcd2e66da56d836adb4eda9b445a1ed0cd6d6c4b622f15788))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xc08db7a6d36d9c0b604b02933a9a4db2701134bb66602f05780ac1ccc9ed796bab5dcb7a5c367894d4a62d1968bc0bd94e40720590548fefff80c8d0469a3471d18e7c74ec956498ea592e3a5648becdf622f11778ba5ff6ff95f9880c40a2151058a542febb35d8 else 0xa59d2d296b835bd1d2df06d4a0bcc5e66f3582ea44ddea8d546fa36521e90b425a19d0deee7770c0cddc7037436bb9607303185bc0d61970d7761c06d07eecb80fc2b603b0c74039f25002e89742bfadd0efed6ed9d0ce8277d3bd9a9cdaadb5367b6c604e6d1815) else (if page < 11 then 0xc3c61c28513e89d6cd5e679313c1860a64bb2178d8c5522297cf8005f06f6f7a9747b6daecd758ba3dcf135a9593515a48a23914aaadf2ef9984fbe761470e5546aa2550ea9354aaa65f12f8b7c7aa9e136a11507a835412a0b842c2353169954cda67ded29494a5 else 0x81dc0ce05f01980c405e01f009803c011c84d7f6beaff5634b16588ac41612afa57cabe15eaaf4579aacd53aa964be9d68ea87503a69d30e9674a3a01cfce7673a39c1cd0e647313971bd8dc46db36c9b60d8e6c435a14e4a6e52a29494a2ab387fa8661f30f54a9)) else (if page < 14 then (if page < 13 then 0x5d22e79728b905c7ae2d710b845c02ddd6dcb66523a90546ea3351828a544ca1850b28393f29f34f6a4dd268930497a4b525892a494249d24a92126b93549a84d226793389984c9264131898a4c41e48f1c78c3c51e20f0c7843bf1de0eec7743b791844ca24d11a else 0xa23cdea6e92cb963cb1650728093e49e23e11ed8f2c7823b11918c346062fb17c8bcc19e0c705f82f416e0b4fc37dbbecdf4cfa17ccbe59f12e74736b9b1cd4e67732b991cc4e616cf366db34d996cbb651b24d916c7b13d894c4362030f1874c31617b0b1846c21) else (if page < 15 then 0x5eea49924691f46c1ab8d560003da9fb0fd67f62489f00a413377912000f927b426392fe4aed66475b5811ba8d11bc0d8487442c1ac92a092835a213926c92043d07583a47703b41b38d701b80da06c04cc1f60e8073036c1b20d614905b82440ef06ee51b26992d else (if page < 16 then 0xafdd74eb8d5c5adf5732b815b6ab4b619b09271a47d2396b74075acc5bd3b29de85dcf661753d44c0cf2e7954949ee50260c116b997ccba4a312289046de36d11690dc8662331b282e416169cd7c5a43c7169af1a5a5b5e9e30d57558aabd7cebe65443269932a99 else 0xc3b5d4f00d755c02e19aea9804c315ceee75858b925f7efbd725beee14f0cf85ac2be1570a5803c0060f3075801c1c5fc6ea578fba7dd46f1d77cba0dd02eb775ab9edda2ecf73ebacdab6d596a5b54db5ec7f63cb08debedab6c1af15bbec8f640adfd91ac7d63d))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x1b1acf896890396ea87d114f65a7d5856c3aa7342e587921ccdf8f10d99fe0452a580f46212ffd1f9a23186e4e286c4cf9bba8ff9cb9a1941ed1b885b0acf70ff87ff576cd26d3d8203638d288b434c5d18d1b46d0a08e440496ae448a0cd644f4456b9d76f21793 else 0x9f893a9781677a7e2b51a6088669a863401838752c3b36dc310c45fd951de08cd18b3bac62a99241a5891d30eed6d34d095dc899986ca65fdc3143cd8a806ca3eca7a93a14eca459701422eaeeb050f2f407c250652b07588b2f3da69d7ac9d31dc94957b06c83e5) else (if page < 20 then 0x9604b0665932b996c85642d3ab9d6551f289942ca0e50327f93ec9ee4e7271937c99e4cb25f92cc93a2b27453a81528e3e8d2837afaa9f132083966b2095fbadaa63f0ca9220fd18d74088a9f204230a6688ce82ca300cb2c2edb276c0c0c6043e2af43c561388a9 else 0x1c19a3e3d632d4d82780b7149ea01508031490d483a4152089011ce8e6472e3961ca35a229ab322208f4c5522ab04c826c126091049024013409404e026011e09d04a8ea497a05c9e14f21cb8e5b746ba31d1cc8b64532311da91c48d2464fd27b33d93c5de2cdb5)) else (if page < 23 then (if page < 22 then 0x1748b5a1f361b9d34e6994ac9f32c2a61a5244c605304655671790386a58c15646261afa590d9c4b2064272ae7036f4aa48ca92200984d0ced563ae3b0e19a67218f4d3ced7d1ea8f39595fe4674c972595fdb5c18841a654de65538d31fdc3e85520c2f15d10385 else 0x1c32aadbc07c8af0a9b69392098d10d61fa76278d5bf3ab6e35735e8d5a8e88a61f8bc168e4c94603b2a55375e6087802e410fd47a020081555b296900e55429433681afe7361a42343289f993e033d57a5428da865212bd8deca361247a1b6241ca7c9ebd80857f) else (if page < 24 then 0xb9a27e8773ec0578236c124466dc5120faada32d323a51cf1f84abd3f611aae96d11c9591135ca2b0c69030f42093d1d679f1ec903482c8a689daf894390a450f9ce2baa272424170d7c1a00d09b0a2c4dcf28b57a1bf968b45607f6063dfc88cebc13d193a6ad6 else 0x7ecb6b6a641cc6b0851328f2f93582901054f600ca929c6e2d40aea539a8cc04a748d1c0a7a0b1649d888d3b3945e5c3f062238e4c6519d143242197264c8b632f185ac5593137daf3bb44756ae865d350489a65ea2fa7a1f68caca2c3596426d5c056a3b2a80a5f))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x4c7159a95630c1615c9c60a551ad8b08abe634666ad7f131a7cd90728d103efffb72a575ff93dd7f0c071d62dae5e9cab229d64f9c9bbbd1e057da641a81d64f3f9875870b087097f45b8d05acb54ca1b09fd619e047407871479dc3f43fc2015ed7bb4e6060945b else 0x31982c12bc2c56e43eeeb696f625930b6d47050a553afc682a4b5cfc6a9ec3020437d1087be8446484b3d7122f145901f6dd135b94d9e2e35128eb1b8af6e082b78fe1e3ede81809555102deb2267c6a44e0ab0538293e1df0d60ba76c5462a525b92d4962e010c5) else (if page < 28 then 0x3d02d54456aa033c47c6860d103f448c1483be02480fe0ca04ba440134104080a389138f46a278c41141ab765199cb1b6a6a8f16a9b58e34e04c68b33fd4f44624ccb024890fdc0a640aa03e1933d024a45294d4204011d67acc81f499f4ceefc9b140ae227480a else 0x91cd4a85be1715058385f4ecf987a03d016837727b22ed1553ff6aa937c2520f303fa7edba90f50a03ef813d0f6594bf169aaef288784ea8b8a0a0b546f61f00f0af501ce58cea28d285618e15ff036b50c16ceab7ec0dd63394155482da28bb38e0684de2724829)) else (if page < 31 then (if page < 30 then 0x9f81e924835e5194d81a89f41c981b454f1ce24a9b2b16d207ba2bf3fd237812430e55a2acec8e44099c4ce6cfe0931810c940cc86bc3ceb70629711ba569bee50726d12a7db3c19df8e79c9920d3ed048d1573e24e5bab9d24bdc5f2576a3135b0750a95592a7f5 else 0xde36ccb859b8ddb1703b7f5b82d636b23819b42e1cef97673c19d95ee63637c01d18e9fb529a39d3868d735ba52cf5e7bf519a0ed3ce6bb3619d7d4368ed116e5a772d1406516bf7d05179d58eb3749c54109e85195921e10a0d0876b3d9c5f42f0b59cdc09d96ea) else (if page < 32 then 0xd9670cf849ac7de6f09f579b23d876c9363dc00d9a6d436c1ad5dde6daf60db51de4ed5f6e1b6cde16f67745b9adff6fff85bbf2dbfee6f66fb84d7a6df7767b8cdba6dcf631bc7d856adf69bb71d97edbb7bdb6fdd8f0777c1b4cdadf053831c1adbdeee3651ad0 else (if page < 33 then 0xe4af35399dccae3bf31f8c7c62e68f173a7bc8de857533a79d3eeb3f4e7a1bce3eb072879afd55e5df323ad7c57e8072438cdd59e8f7417951c4ee477523a2bd4ae9c757fad3c9de48f2b39f5c84e43f41ba83d02e8a746b9b5c69e49f19f8adc94e4f6b5b7e9b00 else 0x75d3993d03eb875c7ae7c7ae8cf1cf9b1cd6eadf1b397fd17e6ff1178bbd5ce4df24b9bdd65))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x9a82907903410e8907e0763689e948094192174408a02f433a8d09a3dc5a1530be06e0e0638670ea06c1390c1ec0d83019d0841f4ac18316e04cd81b12464bc2513a3b801917929060098c8da202030c831e0bfe07dfd825 else (if page < 2 then 0x1ea79ab5835546202479ac46e4206d8931bc1dc249be08e2594c80a17a0209a00d37800db889c14a6507313e3f82e94fa5e0f63940a0742dc120480171040783e21b3f20fc818d2462465021ce6446155583e552178568cc else 0x8c14c8508c27a4b40e0ef0d0239be9795f2f503f1637563042189d01203c2a0c01da5542001a0d20541004b1d420c4f852aca154108950741444f06b1640f02084d1882d86595301c188440500cc460550fd3fc184088b5)) else (if page < 5 then (if page < 4 then 0x4065809923e170048561ef10a57cb20193e81393a099228dac929bd3664247fd1949cbd458d218cafb55225a0c6a8152a62260a0c6786f5e4630988f7064804061212f846868159244a9ca5116bf8578cf8e823a2a07f0df else 0x16a2080bef00e090118980ac0ab1a9e92724001eaf603a3e954004422a8850b573e0061af822098cb8371e28e663d13cd63ae002d1c6136c9c143a161125c0950331aa5888687f0620b44911711a1e11414450036925976) else (if page < 6 then 0xb00a57223655c3882784500a1c42217f0728089a90e62e408878dd1d80bc0080255a2bcbf10714646ca7ad00f2059069c135c350702410b22f02d05728e5ec5fbe711e386a59053ec17ece61412eb3e2d8fb35e0ec158d9 else 0x90c2c0ccaf40e60b84592b14c50b800a2bee4b85486c2083e50ba1341e42cfe9f1352ce85a2db4ac82d1ab0a1b83a45c82c6eadc84507a)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x271126292a125ee62613878f83c8834e160bb568a1584a0cdafda810828013a9cc9132a10114a5eb911291e9262a57944590b3e902075522cd0d19f9b1566a9d83aef2c335a2d31a else 0x862c434512de02bf06390e04658d1ea2eda86c48751984a6a146b71221f51a86fa29041da510865a8d4556af7faa4dd34a95f2712c88bcbc9212350044e25637afef1755686d22a5) else (if page < 3 then 0xa88a0d756d417b0afb0ba39018dd424dcba6b36a082f9d421732c2d467cc63eb1e7252304ea555864d40b1e138a39b930343a4275055a7ada0ebcd0e0626891dea1efa84f14c627a else 0x74b050839a24bb2da86a07cffa8d40f751a85c6a14f6bd427f0cc4d4184b5a8d45ea9d59601ced9873ac0a81a8d46a21f5ad413350cd6c8bb504046ea067a812ea3508f036a15ca8)) else (if page < 6 then (if page < 5 then 0xd418177a8d404267a8d46a2e269d43f5aadb0966975a8d044419a8d46a1dba809b2da1a8d46a187a8b133894868432350efd46a351a8b6dc21a20c92f5d476b2016999726dba7b32 else 0xba59750cfa90bd69a8d440351a8d46a35112d415f51a8d46a3502ad46a350f55843b50fe7b31b51a8d46a19819d46a14da8466a351a8b0ea351a8d432751a8a9ea35104d467b51a8) else (if page < 7 then 0xd41c1d867d46a351a8d445f503775ea02815a1d6f5078d46a31fa8d46a351a8d46a351a862ea039a8d46a34ba8d46a35062d46a013a88f6a350d6d46a351a8d46a08da80c6a351a8 else 0xd420f225fd46a09fa8d452f50f3d46a321277c0af51a8d46a269a8d41fb51a8d44835004d46a3500fd46a351a88dea351a8d46a351a8d412351a8d46a351a8d46a351a8d46a2b9a8))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xd43f351a8d46a351a83bdf313a8d46a097a806ea351a8d46a351058eea3503ad46a351a8d46a351a8286a351a8cac5351a8ca6a257a8c9ea2bba8c56a351a8d46a350497fdc9a5a8 else 0xd46a351a8d40db51a8d46a350f1d46a35116d46a351a8d46a351a8d46a351a8d437351a8d417351a8d438351a8d462f51a8d46a351a8d439f51a880ea351a8d46a351a8d46a2b1a8) else (if page < 11 then 0xd46a351a8d46a351a8d46a351a8d46a351a8d45eecfa822ea0872d650a5bae13dcab50de2eea351a8d46a0dba8d46a351a8d46a35035d46a351a8d46a3513e8aea351a86d6a35103 else 0xd46a351a8d46a167a8d44c1cda4d435f51a8d46a351a8d46a351a8d46a3517dd46a351a8d46a351a8c66a351a8d46a351a8d46a35160a36a351a8d46a351a8d46a351a8d46a351a8)) else (if page < 14 then (if page < 13 then 0xd46a351a8d463b51a8d46a351a8d46a351a8d448b51a8d46a351a8d46a351a8d411f51a8d46a351a8d46a351a8b7ea351a8d46a351a8d46a351a8d462351a8d46a351a8d46a351a8 else 0xd46a16ba8d46a351a8d46a307a8d4608cba8d46a351a8776a351a8d46a351a8d46a351a892ea351a8d46a351a8946a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8) else (if page < 15 then 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a857ea351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else (if page < 16 then 0xd46a351a800ea351a8d46a351a8d46a351a89e6a1c5a8d46a351a8a86a351a8d46a351a8d46a351a8d46a351a8d46a350b2d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0xd46a351a8d46a351a8d46a351a88fea351a8d46a351a8d46a351a8d46a1c7a8d46a231a8d46a351a8a2ea351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a83cea351a8d46a351a8d469f51a8d46a351a8) else (if page < 20 then 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d4473503fd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a1c9a8d46a351a8d40b5d1a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8)) else (if page < 23 then (if page < 22 then 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a83eea351a8d46a137a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8a6ea351a8d46a351a8d46a351a8 else 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a88c82351a8d46a35149d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8) else (if page < 24 then 0x1ea350c7d46a351a8cdea351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else 0xd46a351a8d46a351a8d46a26ba8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a35148d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8) else (if page < 28 then 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a3519d)) else (if page < 31 then (if page < 30 then 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8) else (if page < 32 then 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else (if page < 33 then 0xd46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8 else 0x6a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4b80dc03e01800bc0540260074b815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260076f01f80bc04ff80bc05600f9684a6580ac01e00c005a02a0120032580ac03600c005a02a0120032580ac03600f006002d0120032b40da03d016ed01e80b404bb407a02d015ed01680ac04bac07602f015d580bc05a02bd602f01680afb01780b40572908cf903480e40532803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007003001480980112805401a00700300148090011520690148026a40d2031014d481a4052025a903480a404f520290138097480a404e025fc06e02f013c9814c06601700a004e02200349814c06601b00b804e0220035380dc052027a701780a404fb80bc052027a905280a404b24052019006802c01280880094a02d01280175016809400b4a02901280169406a029012ea0290128016d014809400ba80b40520258c016007002000c80580280089900c805c02b1604b00d803c01800b804800d5c06e01f00bd701b806402f5c03e01900bee01f00c805e6412a01900aca815402a005aa03500a8016a807402a005aa03500c805654032015002d500c805400ba806402a005,0xf8f0f2b0ec70e630dff0d9b0d370d090cdc0cc60c620bfe0b9a0b6b0b3d0b0f0ae10ab30a840a560a290a1309e50981091d08b9085507f1078d075e072f070006d106a20674064705e3057f0550052104f404c504610432040503d603a7037a034d032002bc028d022901fb01cd019f01720143011400e600b8008a005b002d0000) else (0x140060020008203e01c00c004140060020008203c01c00c00418204101f80e6080fc07a0399f02f80fc03f01d00d805c01ebf03f80fc05ffc07e02f00fdf81fc07e037bf01f80dc05ffc07e037017ff01f80ec05ffc07e03b01bfe03b01b80befc0fe04101fff02080fc03ffc08203f017c101f80bc03f7e04101f80dff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07602f9e84ce780bc03e010007a03a01a0072780bc03e00f40740340160073e810407a02d8203d0168076f408203d01ac101e80d403b0407a035016c101e80ec05b0407a03b01af901c80a40337207902080e7c8104072019f204101c80a6e40f203901af901c80d4033e4072035014f902080e406be407203700cf901c80dc053e408203901bf901c80dc06b37097cdc2533605b01d807c03801b80c804d3605b01d807c03801b809802d3605b01d807c037019009802ddc07e037013ee033013805f901b809c02ff80e406e017fc072037013f2037019809ff01c80dc06735096cd4253d406a03300accc24f3205901c807403401980880256603b01b80ce5e129,0xcc10c5d0bf90bca0b9c0b380b090adb0aac0a7d0a4f0a2109f309c609970969093b090d08de08b008820854082607f807e2077e071a06ec06be068f06610633060505d705a9057a054c051e04ef04c1049304650437040903db03ad03970381031d02b90255022701fa01cd01a0017301460119010300ed00bf00a9004500160000)) else (if page < 3 then (0x5581ac07602f01600ae04600b7702b811c02fdc0be057023f702b814c02f550a0d5425f55094d501a807402e01600aa0520225501a805c02c01540a404400a5501a807402e01600aa05200a5501a807402c01540a404400a5501a807402e01600aa04400a7502e815402bd40ba055022f502a814c08baa05d02a814ee81540a6015ea05d02a814ee81540a6045e605702a814ed815c0aa053cf037813c01f9e06f02f813f3c09e047007e781bc09e047cf027812c01f9e06f027812ef813c09600fcf027812c08f4d09bd342534c06601700a004d02501100194c06601b00b805002681280194c06601b00b80500268110019b40ba051026e7832c09e04bcb035816c0979606b027812f2c0b604d025d242534803401600a00490230110011920690248027240d2051024e481a4092045c9034812408f92051024811e8c0c60330138090047021001b3815c092047c502a811400b940aa045002e2815409a045aa04d0228016a812408a0059a0490228016a8134092045a084de82135a084be8212da084a682119a0020008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020,0xd670d030cd50ca70c790c630c4d0c370bd30b6f0b0b0aa70a430a1509e709b9098a095c092e090008d208a408750846081707e807b9078a075c072d07170701069d063905d505a705780549051a04eb04d504710442041303e403b50386032202f402c502970268023a020c01de01b0019a0184016e01580142012c00c800640000) else (0x3881b40ca04de206d03580b7881b40d604db4851e040f2071034da01d007003481980c80480147481e40d2029f206902480a7a40f2071034f903881a4053e40e2069024f90348194053e40d2065024f903881a40cbe40d2067014f9034819c093e40e2069033d842af610aad8429b610a0d8426f61097d8425b61094d8010006102f01700b00500105801c008003081780b80580285801c008003081780b00500105801c008003081700b00500107082040c20518103081740a3c206102f81470817c0ba021c205f02e8147841be06102fef81fc0be057fe05f02b807ff817c0ae04ffe05f02d815f7c0fe06102fff030817c03ffc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813ff81840be05bc205f02d815eb80dc03e01740b40540260073740ba055026e102e813403bf40c205d026ee81840ba055c205d02a8077e81840ba055c205d02a8136e816c0aa04dc205d02d8156ae141ab84deae12fab03580ec05e02c015c0a4046ab03580ec05e02c015c0a4016ab03580ec05802b814808c016,0xc520c240bf60bc80bb20b830b1f0af00ac20a930a650a370a0909db09ad097f09510923090d08f708e108cb08b5089f08890873080f07ab074706e306b406850656062805fa05cb059c056e0540051204e304b504870458042a03fc03ce03a00372030e02df02b102830254022601f801ca019c016e01580142012c00c800640000))) else (if page < 6 then (if page < 5 then (0x1e40ee07501cf903b81d40d3ee07903b80dfdc0f207702bf903b815c06fe40ee06701bf903b819c0afee07f03c81dff81e40ee037fe07903b815fc81dc0e6037f2077039815ff81e40ee073ba84fee80f403e01d40e406402a00d3d40f207501afa81e40ea055f207502a80d7c81d40ca035f20750328157e81e40ea035fa07903a8157c81d40e6035f20750398156e2161b8855ee2155b88536e2149b88506e2137b884bee212db884a6e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3c4102071028f881c40d2051f103881bc0d3c40de06d034dbc24f6e07701c00de06a033013805dde07f03780bff81bc09e02ffe06f03380bff81bc0d602ffe06f035813fbc0e206f017f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce02fe206f033813ff81c40de067fe07103781aeda125b603b00f807003681a80c804cb603b00f806d035019009802ce206d02680b7e81c40da02dfa0710368137881b40ca02d,0xbcd0b9f0b710b420b130ae50ab70a890a5a0a2c09fe09d009a20974095e08fa08cb089c086e0840081207e407b60788075a0744072e0718070206ec06d606c006aa0694067e061a05b60552052304f404c504970481041d03ee03c0039203640336030702d902aa027c024e022001f201c401960180011c00b8008a005c002e0000) else (0x8082040f20718103c81c4083020790388186040fa079020c081f40f20618103e81e40e30104081fc0f30207f03c8106040fe079030c081fc0f2071bf85e6fe171bf8586fe157bf8506fe137bf84befe129bf02000fe07a03b01b80bc03ebf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03b01b80bc03efe06f02f80fff81dc0de05ffe07b03780fff40fa05d01efe81f40da03dfd03e81b40bbfa07d03a80f7f40fa07502efe81f40ea06dfd04081f407bfa08103e81b7f40fa07b01efe81f40f606dfd03e81ec0eb7b099de81f407e03e01ec0e406a02d5e81f407e03e01ec0e406a01d5e81f407e03e01ec0d405a01d5e81f407c03d81c80d405a01d7d81fc0f605bfe07b035816ff81ec0e603bbc85c6f2161bc855ef2155bc8536f2149bc8506f2137bc84d6f212fbc84a6f2119bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f207503480e7c81dc0d2039,0xc940c640c350c060bd70ba80b790b490b1a0aeb0abc0aa60a900a7a0a640a4e0a380a220a0c09a8094408e0087c081807ea07bc078e075f0730070106d206a306740645061605e705b805890573050f04ab044703e303b4038603580342032c0316030002ea02d402be02a80292027c0266025001ec0188012400c0005c002e0000)) else (if page < 7 then (0x1760b705a82cfc01800b105702b0150030be05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700bbbc17e0af053df82bc1560a7ec05e02c015a0aa0520233b01780b005682a814802cec05e02c015a0a404600b2c415a0a5016f502e815c0ac0558288115760ad05580afac1760ad055dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a2a414e0a5014f482a414e0a5e605b02b81500a7051009adc14e087013f382dc14e087af053821c04fce0af053821edc15e0a7043d4829c10e027e7054829c10f6e0a9053821ebc1520a7043f202b01500a50510210049c80b405602941440840125a82a414a025e505a82a414b6a0ad05482977817c0a004f825811c01edc05e028013a0940460073601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c02801320940440063641720a104cec826412a019d9050826412bb20b904c825f6414209904bec826412e0959904b821c02fae09904b821edc132097043cf826412e087b905a826412baa09904a8056d413209500aea82d4132095b504e826412b980ac04e02341140840064081e40c2041,0xfdd0fae0f580f020eac0e560e000daa0d7b0d4c0cf60ca00c4a0c1b0bc50b960b670b380ae20a8c0a3609e0098a095b092c08d608a708780849081a07eb07bc078d075e072f06d906830654062505f605a0054a04f4049e044803f2039c0346031702e802b9028a025b022c01fd01ce019f01700141011200e300b40085002f0000) else (0x33c1920c7043f2832418a045d5064831408bca0d50648317341920c5022f283341920c5d5066832418b0006082f81780b80580282000c105f02f01700a00204001820bc05c02c0140040c105f82c4083fc0c005f82e816c0ae01f7f030017e0b6057027807dfc0bf05d02d815c09e01f7f82fc16e03fff05f82ec15f7e0bb05b80fffc17e0bb05bff830417e03fff06082fc13f820bf05780fffc1820bf057e082fc15e09fc105f82dc07ffe0c105f82df0417e0bb01fff830417e0bbc105f82ec15ffa0bd05a80f7f417a0b504efe82f416a0adfd06082f407bfa0c105e8277f41820bd056fe830417a0b5fd05e82ec16bfa0c105e82eee415209901ce082e4132039c105c82a4133720b504c80e6e416a0a904ce082e416a099c105c82dc133720b705a8267d817c0b805b82c812c036f705b829c06f7e0b705380dedc1660a701bfb82dc1660a7bf05b82cc14f780b805a82c814809401a7a02f01700b50590290069e80bc05c02d416409401a7a02f016a0b20520250069e80bc05c02d414809401a7a82d414a095bd05a829412b6a0b30528257c81740b60598288124032f305a82cc067760b505980cfcc1760b5059f982dc16a0b3,0xdbe0d8f0d600d310d020cd30ca40c750c1e0bc70b700b410aeb0a950a3f0a1009e109b209830954092508f608c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04bd048e0438040903da03ab037c034d02f702a1024b01f5019f01700141011200bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1be0db06b833ffc1c20df04ff0837c19e05fe106f833c13ffe0e106f833f841be0d7067f0837c1b60cfe006e83681a80cc04e0173f41ba0cd02efe837419a09dfd06e835419bfa0e106e8177f41c20dd04efe83841ba0cdfd07083741abfa0dd06d8337f41c20dd06dfd03781b80db06903280b5c20d90648267641aa0c904cec835c192099de06c035c1a40c604b015bd81bc0d806b831812c056f406e03601aa0d20620253d01b80d806a8348128054f406e03601aa0c404a0153741aa0c504aea834c18a095ff077837c19fdc0de068033c1940c60476f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf063023809dde0cf065813fbc1be0cf065fe83b41ba0cdec06803341940c40460133b01b80d0066832811804cec06e034019a0c40460133b419a08d026e6831411a04ded066831409bda0cd06282377419a0c5046ee833419604ddd066832c11b9a0cb0628137341960c5046f683341960c5dd066832c18bd60cf065812f6c19e0cb025e7833419604beb0678334197b60cf066832fa01b00d00648318188088d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c8324093920c7043811f9c1920c7043eb832418e087,0xea50e760e470e180de90dba0d8b0d5c0d060cd70ca80c790c4a0c1b0bec0bbd0b8e0b5f0b090ada0aab0a7c0a2609d0097a092408ce089f0870084107eb0795073f06e906ba068b065c060605b0055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a021401be0168011200bc008d005e002f0000) else (0x1ee0d705b81dffc1ee0b703bff83dc1ae077ff07b839c1afee0f306b82dffc1ee0f303bff83dc1e60d7fd07a82d40ebfa0f506a82d7f41ea0e505afe83d41e60b5fd07a83cc1abf40f607a03cc1a40b20394001e20ee07603a01a00b0f107703b01d00d005801c2000f107703b01a00b00384001e20ec07403401600708083c41de071f107783b40e3fc0f007783a81cc0ae03777833c15e06fff077833c0dffe0ef06782bfbc1ce0cf057ff83bc1ce0cfef075833c15ffe0ef075833fc41de0cf037f883bc19e0afff07883bc19fe20ef073833ffc1e20ef073f883bc1d60cfff07883bc1d70107e83c41dbfa0ed06682b7f41da0e5066fe83c41da06dfd07883b415bfa0f10768337f41e20ed072fe83b41d60cdfd07883b41d7f40ee07603ac1940aa0357c03c01d20e607202a00d1d20c905481a7c41d20c9054f483941920a9f10748394193d20e706482a7c41d20e7064c001c20de06e03601a00a08003841bc0d806802800c10007083701b00d00500182020e106f8187841be0dd030ff03801be0da06b02780bdfe0df067817ffc1be0cf04fef835c19e05fdf06b833c13ffe0df06b833f7c1b60cf02fff837c1b60cf,0xd9d0d6e0d3f0d100ce10cb20c830c540c250bf60bc70b980b690b130abc0a660a0f09b809880959090308d408a508760847081807e907ba078b075c072d06fe06cf06a006710641061205e305b405850556052704f804c90473041d03ee03bf039003610332030302ac025501fe01ce019f0149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x1f507a7c41e1ef0377a40d1e103077c0bddd02e7640b1d706b7541a9d302973c09dcd02672c095c9024714189c10206fc17dbd05e6e4171b701b6d4069af0576b4159ab0556a4151a70136940499900c65c12d9500a4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d706b03541a80d306903301960ca4041fc0f807803801800808083f41c20c18083f41e20c18083f41e20e18083fc1fa0c18083fc1fa0e18083fc1fa0f18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f7f837c17e07fff07782fc0fffe0fb05f81fffc1f60df05fc041fe0df05fc041fe0ef05fc041fe0f703fc041fe0f706fc001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0f50768376020fd07a8377f81f60f2075036817407afd07d82ec0f7fa0fb07981effc1fa0fb03dff83f41f60bbf807b83c81cc0d605b01dbf81f00f7073035816c076,0xc690c530c3d0c270c110bfb0be50bcf0bb90ba30b8d0b770b610b4b0b350b1f0b090af30add0ac70ab10a9b0a850a6f0a590a430a2d0a170a0109eb09d509bf07c707700740071006e006b00680065005f905a2054b051c04ed04be048f045f042f03ff03cf0378032102ca0274021d01ee01be01680139010a00db00ac00560000) else (0x7e83c418207d0388107f41c20c103e8184083ea0e106081d40c2041fd06783040fa04f020f8833c18207102781078419e0c1030813c083fa0cb06081f4096041f106483040e2049020f0832418206102481072c1920c10258124083fa0e105a81f40c2035cf06682cc09e04d019fd830416607b02080cf241820ad024810405bfe0e105481fc0c2029f106f82a40e205f014fe833c15207d02780a7c419e0a9038813c053e20c905481c4092029f106082a40e2041014f7830415206f02080a7841820a903081040539e0c1054813c082029c906082a4092041014e2830415204502080a7041660a902080cc053820af054810405e029c105682a408202d014e9833c14a0530278097fc19e09903f813c033fa0c904c81f4092019e106482640c204900ceb832413205702480675419209902a8124033a60c904c814c092019cf064826409e04900cff830413207f0208067f418209903e8104033e20c104c81c4082019ef06082640de04100cf0830413206102080675c18209902b8104033a60c104c814c082019cf060826409e04100ce483041320490208067bc16609903780cc033e20a904c81c4052019c9054826409202900ce282a413204501480670415209902080a4033ae0a704c815c04e019c1053826408202700ce08294132041012806784192095030812402be20c104a81c4082015c1054825408202900ae7829412a04f01280570414a095020809402b008203fe0fefe81f3f60fafc83e3ee076,0x110f10c6107d10340feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085006e00580042002c00160000))) else (if page < 14 then (if page < 13 then (0x7f02b00fc02cf005601c0059c00ac03000b3581580560166a02b00a802cce0560138059980ac02600b2b008602cc005601000596c0ac01b00b2d01580340165702b005c02cfe05401f8051e00a803800a3801500600146b02a00ac028d405401500519c0a802700a33015004c01454010c051800a802000a2d81500360145a02a0068028ae05400b8051580a801600a3f80fc023f0038008f800c0023d602b008f3809c023cc026008f00080023b601b008ed0068023ae017008ea0050023fe03f004fc00e0013e0030004f580ac013ce027004f30098013c0020004ed806c013b401a004eb805c013ac016004ea0050013fe03f002fc00e000be0030002f580ac00bd402a002f3809c00bcc026002f0008000bb601b002ed006800bae017002ea005000bff070833c0fe061027f8838419207103081275c1aa0c902b8154093aa0cf064815409e049,0xa470a1809e909ba098b095c092d08fe08dc08ad087e084f082007f107c2079307640735070606d706b506860657062805f905ca05a8058605640542052004fe04dc04ba0498047604540432041003ee03cc03aa0388036603440322030002de02bc029a027802560234021201f001ce01ac018a01680146012400db009200490000) else (0x3f81e007e0387f03800fc060f007001c00c1fc0d603f015bc01ac07002b7003580c0056fe06a01f80a9e00d40380153801a806002a6b03500ac054fe06701f809de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133c01980700267003300c004cd60660158099a80cc02a01333819804e0267f01f8087e0070021f00180087ac056021e701380879804c021ff03000fc040f006001c0081c00c00300103581800560206a03000a8040ce0600138081980c0026010300086040fe05b01f806de00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b5b010c06d800b602000dbf816807e01a7802d00e0034e005a0180069ac0b402b00d35016805401a6602d0098034b402180d30016804001a5b02d006c034fe05701f805de00ae03800bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c01757010c05d800ae02000bad815c0360175a02b806802e,0xb3e0b0f0ae00ab10a820a530a2409f509c6099709680939090a08db08ac087d084e081f07f007c1079207630741071f06fd06db06b9069706680639060a05db05ac057d054e052c04fd04ce049f04700441041203e303c1039203630334030502d602a702780256022701f801c9019a016b013c010d00de00af008d005e002f0000)) else (if page < 15 then (0x6202f016e6023ac0472808f08104043840420198202100ce101080760808403b8404201f8202100fdf01f807ff00f803ee80f403b7403a015db02ddd80ee7c03f3a01df80773009dc027a2051b1018d08086880c6880871010d1004c2009a200d8401ba009a200f8401fe009f006cf017803ef00f803e3401b3401a005b401a005ac017e00b92029004d2019004c90048016900480172009002c50128016500a801650068016a00d002c5004801650048016a009002c3801e180163002cc00b6005e046efc48611bf45e7,0x65306330620060d05fa05d905b80597057605550534051304f204d204b10490047b04660451043c042a0417040503f003db03c603b2039e038b037703640350033d032c0318030502f402e302c202a2028d026c024c02390228020701e701c601a60187016601460126010700e600c600a70092007e006b00590048003000180000) else (if page < 16 then (0x324132089c7053821f1c12e087a704b821f1c11e087a3043c9821e2c10f0e085f6073019f503980cfa81cc0a7ec0ea073ee075039fb03580afd81bc0d7b40d602bda06b025e7023809f7819c04fbc0ce047ee06f033e9033811f781a40cfb40ca025ea06d032f50348197cc0e7ce067e606bca043f605b025fb02e816ef81740b7c40c2051e2051024e102881278814409b840a204da204d024f1028813f0814409f4409e049a204f026d3021c7021fb01d80afd80ec067d80cc057ec07e03bfc07602bf603d01dfa03b015fa03b019fe03d01df102080c7880c405304062029e2031016c101880b7101680a7880c405f0406202fc405e029,0x7c207a0077e075c073a0718070306ee06d906c406a3068206610640061f05fe05dd05bc059b057a05590538051704f604d504b404930472045d04480434042003ff03de03bd039c037b035a0339031802f702d602b502940273025f024b022a020901e901c801a80187016701470127010600e500c400a300820062004100200000) else (0x7d83dc1e7d60cb055fd83ac197de0eb055f783ac197f60ef075f683ac157da0eb065f783b41d7ee0e7053f7839c14fde0e9073f2831414bea0e5062f6839418bd20e5052f4839418bda0e9072f983afac1cfe60e5eb072f38397ec1b60cbdb069832fec1be0dbfb06e836f741b60cbdf06e836f4419e0c9fb05d82afec1760b3bb05982aefc1760abbf05d82cfc41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b784142099c105082668413a099a104f82677c17e09fdd04e82367412a08dda05d02781380920456d82eeec13f3e09dd0058028011c08c044588286c411b4208dcf047821f3415a08dcd04e8236b413a08d,0x83f081d07fb07d907b7079507730751072f070d06eb06c906a7068506630641061f05fd05db05c605b1059c058705720550052e050c04ea04c804a6048404620440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198014f013a0125011000c700b2009d00880066004400220000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x5c025c0f005702000e206e01e80bc05a026004dc01e008003881b80a003d01800b40576407203781a80d206402100e8068033011004a6607203501980c80420117f83d81b00d7067831812c056e806c03401920b805802a411008702400a3e01c008003f81e40d006102c015c0a00380104001fa0c105c02d41600a002080fe000ff07e83b01b80bb05a81f2000ff07e83681820b805a82c014009c049022bfc1b40c105f827012408ae805c02d415a0a904400a3e018008003c81d80d005802080f80700300107d837c17e09c049022aea07203501980c80420117f03781a00c604701c40de02ffe07703801ac0d0067831817e08e02f013a5c0fe07883bc15c03e0178098013fe0c105e02e01600a00207f02b810007f03c81b80c205701f00c005e0260077f03dc1ac07903bf002000c205c02c014007802000e8050019d00d5068032418c0880247e83841820b805a82c00814c06602a00d805c028011005000cf807002000f207603401840bc05802800e00411e08702700bb041680a904e026412c0880420060029b00d006483181520880348123f41c20d806803040c005dbc03e010007903b01600aa03801ac5c0e406a0330190084022fd07083601aa0d006082800c1c20c904c825812808800c5f81fc0a804001e40dc06102b80f8051fc0f004001fc0ec07103701a00bc05001f00c3a01b00d50668324110048b1054810005db20c905402640ba02800efe83c41820bc05c0280081fa0e106082f01700b00207f83f41f60e6072021f541920b805a826412c08800c5e41e008003881b80d0050018780380102079020dc82a413203601a70832417009904b02200317107002000c205e02c0140041b00d506082d41400990440063e817c0bc05d82c8155b00d705b82d41320940440063f41e20ee07403401600709402a00d003801a80c00520058b816807401e00e0048015c80d406603201080440120050018009d00c105802a414c0a404cff038010007f03b01b80c205e02e016007c020f006001fc0e206c02801040700300178082000f1076034016007903480a6fc0fe04001fc0f206e030815c07d7807c02000fa079034016006a029b0038010007903081780a0019f306982cfec1e60b3,0x196f18d7185917c2176b1708167e15e715761512147a142413ce133712ee1297123411aa113910e3103f10030f790f230ecd0e5c0dc50d960d190cb60c600bef0b980b350adf0a6109ca0974094508ef0899084307fa0797073306f706bb06650601059e055504f2049c043803e10365030f027801ee018a011900a8004400220000) else (0x68032418c0c404401e40e2069e006a01f40f206102c01540a00440100053b01760b0056829011802cdc06682f014009d04a4001fa0fa076037016a07cbc03e010007903401600aa035014dc01e008003881ac0d00500185000fe07102080f80780380105c01e007f03881b00d005001853019807b036017009a04902100e804402100f007002400a0035a02100e804401e00e00480140060027203501980c805a02100e804401e00e0048015d00e706082d41600a904380a2800c0040010407c03c01c7e83841820be05c02b4141d00d806b833c1920880245801fe0df06782000c20580280083b81bc0db068033c19a0c60475e01fe0f706b82000f206802c00e25c0ae03700f806002f0130087e015008003c81d80d005801c00c00520260044a41f008003c81d80d005801c7c02a010007903a01a00b003801800a404c008f005702000e206c028013c07c030017809bc01c008003881b00c205802b813c06002f0107e83681820bd04f02481157807c02000f2068030815c070037bc03f41ea0b504001e40d005801c7e82e016a0b20520250069fa0dd030817680079030810407c03c014d801c008003e81840b004d0105801c008003081780b8058fd07a03601aa0cd06482500a90006082ec1700b00500102500a803c812407003001480980116f8b2609e04e00780392902800c004000e0060023c015c08003881b80d003e01780980136107802b0100071035814006002d0120032000fd07d03d01e00ea07202f015807ce006a02000c205b02c015c0aa0500220080029e20e505c02d41520880147f83d01d80dc06082f015007c0147f83601ae0d206302580ad5406a01f40f206102c0154088014f007683a81c80cc0565e01f008003c81a00b005702080dfa01aa0d006482e01600a9044021c090028fd06682f01600ad05200b2580ec05601f00e407003501980c804c02100f006002d0120088019f00d404001e40ec07403401700b005502200539c1920b805802a411008701467832414c096044021c00d7105701b807c030017809801d7e07f038010007603881800ae04f01f7e83e01e80f007603801b80c005e02000f9a00cd05682a414008e04470035010007403081700b00550280110040014c9063821c0ac04efd06e03601aa0cd06482d4128054cd06482c015a0a00470222e012e07802b810007f03880f405e02d0130026580ac03881bc0d203001680a804800c,0x1b9b1b381aae1a581a0f19b8194718e3187f181b174f16d3163d15da1583152d14d7146614031392132e12971233119c1112107b10250fb40f430eed0ebe0e670e030dac0d490cf20c810c350bde0b610ad60a5809c1096b08fb08a5083407eb077a06f0069a05c1052a04c70471040d038f030502af021801dc016c0116007e0000)) else (if page < 20 then (0x3771b0c1b40d602d015b6283681ac05a02b6ee36283680b5bb0d860da02d6c706d016b631a7419c04ed3e0ce02770237683800c1bbc1c0060ed60fe03f6ee363ec634fec434eec234de9e33be9c33ae9a339e4c312e4a311e48310e222fde202fce102f4df82e8da42bed801c007f03c81840ae0500107f83f41c20db06802800c1fe0e106e033c182060a081400600200070030011f407c03d81c80d405a01d00780380120054001fe0f1076033c160070a0030010007f02080e005e020d806a82e016a0a004c8258111e20c905c02a414c028a004b81800ae04001b808203e01c00c005e026a0030010007f02080f005e020bf03f810007f03d01d80bc02fa0030010004101c00d405a020ff078830416e0990207e83d01700b505682a4128034ee05f02ec1600af056823805d2805401a007003501680a40117b03901a80cc064021008bfc1fa0da06082e01600a004e0248114040ec06e03341940c40265c01e008003881b00d0050020f0035810007603081780b00570280118040016ff06f834019e0ca063023809d2e05701fc0e2037017809801d2e05701c409e03e017809a5c0ae03700f807603001780b401d4006002000fa04101c00b40410007883b019e0b005781c2500a803400e006e02f0148023681820bf057827012408af405f82f01760b805a82900697807c02000fe079034015c092038c0054020008203c01c00dc06002f01480900113506002b015008002080f007002f01680a40480089602b007e03c01800bc05a02701200333c19a0b0050027411c088c9462105d00eaac0d603f81cc0bc05802b815408d6007001fc0e206102c015c0a0020,0x12f212a612671235120311de11ac118711551130110b10f310db10c310ab1093107b1063104b1033101b10030feb0fd30fbb0fa30f3f0ee90ea00e490dbf0d680d040ca10c580bc00b5c0af80a940a4b09e80985092108ca084007f7079306fc0699063505de056d050904b2044e03f803950324028d01e8016a011400e200710000) else (0x6a03301900b405702a814c08403a01100780380120056e82e014009d04c8258110018ff068033c1940c604701bc09d2805401a008203701780a40114e084014009ea414e084013cc825c108017f505a81e40ebe20e9034fe83b40db1c07203501980c804e02100b804401e007802800d6f03901a80cc064021008a8e07203501980c80420114fc0e406a03301900840229e81c80d406603201080452703901a80cc064021008af605a01d00780380120055740b403a00f007002400a9f816807401e00e00480153d02d00e803c01c009002a6605a01d007803801200555c1e407a03b01d00e60520195841b407a02f01700b605202550417407a01f00f00760320155fc13c05e01f008003e0160074a413805c01e008003a0140065840a00300100038018008bc81400600200070030011570420110048014006002000b710420110048014006002000b350420110048014006002000b2d0420110048014006002000b2f0420110048014006002000b290420110048014006002000b610420110048014006002000b370420110048014006002000b790420110048014006002000b550420110048014006002000b190420110048014006002000b7f0420110048014006002000b410420110048014006002000b5f012408a009002ac915a4124012ad008a0420028009c0c1d40e607201a80cc064e2c6ed072019327188c1740b601d00db2618841740b601d00db26188c16c036c9462105b00db1d189416c036c445f905700bb0917a415c02ec205fb05700baf416f41500a2014008af416fc144022bcc5bd051008ae8169c144022b785a704f007ade164c13801cb4c57d04e007327189417403ac9862305d00eb1d1844168034,0x13a712f71294123111cd119e116f1140111110ef10cd10290fd20f7b0f240ecd0e760e1f0dc80d710d1a0cc30c5f0bfb0b970b330acf0a780a2109bd095908f50891082d07c907650701069d063905d50571050d04ce049c045d040403d20386033a030802d602a402720240020e01c20190015e012c00fa00c80096006400320000))) else (if page < 23 then (if page < 22 then (0x2d815007f03b01a007003701780a402c008ae05401fc0dc06801c00dc06002f0148038011b00d0066832c1920c60468220091c20df06782e81380920457e83841b00d006683040c10007e83841b00d006682800c17e07f03bc10007f03b017806e02fbf03f810007f03b017809e037017f803601700a004b02200e0018e405602a014a08701680a6e00f003f81e40e206802780c25c0ae03f80c005e02a013003ae00f004001c40d005002680b6e00f004001f40e206802800b6f00f803e81e40ec07103401600ab7807c02000f206802b80dc033dc0e106b834019e0c6047013b180e406a033019009c0480238108044006ee06d03041600af053027012408e04500bb3015809c0468228109fc0f0073033817c0b0057829811c07f03880ba500a803400e00600290130067f81f00e606f03601ae0c605b02580ec056bc05c02d416409403c81d40696c0b505280d8052025e406a033010805a029012808802400a0037e83841aa0d00648304140060d605b01fc0f207701b5e01f008003f81e40d00570148066f00f804001fc0f2074034015c0ab2e05701fc0e203701780a401d2805401a0070030014808e980cc04201b00b804e022009002800c0049402a00d003001680a404c005d706482e0140099044021c0319e0cb06082fc15e0ac04e024811a08a0426b832415e0a904c821fac1a00cf06302c015e0a6047013805d7007802000fe071034014005f7807c02000fe079034015c070019fe07803bc1cc0de068033c18c0ae04701b809dfa0fa07a03c01d40e406e03301780ac03e5bc2c98278139fc0f007303781a00cf06302b811c06e0277f03c01cc0de068033c1960c605702380dc04e9b02d80fe07601c00dc05e02900b7e830417c0b80580280081b00b805b8280132088043806311179f8016a0a503000a404b0006082f016e0b005001032418c0af054825810fb00d5066832418c0880246b83241820b704c8220031820b505682a414c0880147003541920c105a82200c0018bc03e010007f03c81a00b003700cf703041760b005782b411c02ebc03e010007903401600aa04101ad0018008002080f006e0300105301fa0e106e81b00a004d0220033f41d80b505802b415208c0167f83d81760b805b82d412c036e406a03301900ae055029810807402200f007002400a,0x1a6e19e4194d18dd1887183117cd175c16eb1688163215ce156a150614a2143113cd136a12e01256120d11761112108810250fdc0f530ef00ea70e360dc50d610d0a0c800c1c0bb90b2f0ae60a690a05099408fd0873084107b7072006af065905f605de0595053e04f5049f044903f30390031f02bc024b01e70176011300b00000) else (0x3d81c80d4066032014c08403a01100780380120055c01e007f03c81c409e030014de01f008003c81cc0b005701c00d75019806102e80778419e0b004c8238118088f106482e01520a404400a35016807d03c81d7b81b60d0067831811c04eec06d834019a0c40460132b4022809200a004c001fa0e106f833c1820b80580248114040ff07e83841be0dd05d0248115fa0e1066831015a04c8003681820bc05782801380920450103401600a7050023010f5a011402900500278015008003c81a00c205e02800e00600290130066b4022803200a004c001e20ee07603a00e16007002000fa07903081540a0020f005602000fa071034014008202d0120032e01600a905302200e206901cff83c41d00cf06081c2e007f03881b00d005002080c005f4c07e83841ba07c038815409a049016fc03c010007f03c81d80e206802c014007002ff005702a00fe079038814006e02f014e783241600af05002301112805401a006a030014806400b5c0aa05302100e804401e00e00480140060026f03741b60d0067831811c04e8003f41c20dd06082dc16a0920450102fc0fe04001fc0e206702f015c07d928c420ba00fca4108055022009003200c00400175c1920b7057822010fec0de06c035c1920b7043815ab402280140060027302d815c0a8053828805e0299602b00e204d01e00c005a0249402a00d003701780a40332805401e40d003001480980330007083601ae0cf0500182980e406a0330190084036014009c0440069702b80fe06e01d80c005e02d0075f81fc08003f81c40bc05701b80be000da06082f016e0a004e026412408a0207c03c01d20c5054029c0d1b00b7054828013208700c7083401600ad04e8238111800b805a82b414c08802000a3d01780b705a8290128034bf03f810007f03c81c40bc037017dbe2b4827813809200f0070025f60be05d82c015e0a604700bafc0fe04001fc0ec07102f00dc05ffc0ee06002d81600af053027811c07f01b80bbf81e00e606f034019e0cd06302b811c06e0277e83d01760b805b82d4148034a603300ea06c02a814c0a004d0067e83e81e80ec06e02ec16a07cfd06e02d414009d04a02300394c06601c40b8050026811005b5606b01d80e605e02c015c0aa016,0x199e18fb1897182617ea1794173e170216ac16561617158c152914e01462141913da133612f712ad123c11b2114f1106109510170f800f030ead0e490db30d500cd20c610c2f0bbe0b750b120ad30a700a0c09b5095108fa087007ff078e070306ad06570601059e054804d70471040e039d0306026f020c019b013800d500710000)) else (if page < 24 then (0x3c01d00d80680324110070024011400b60078038010007002c015c09e020f006b02d80f20770387803a415207903801a7e010808003c81d80b005502200e006a024006002000bf008404001e40ec07402c011007002400a0030010005da05d028413209204558413c06102b80f806e02000f803a800c0040010407603801b80d7f41e20e806803341600810386202d2828813c02200f5d82e016a0ab0520250069c20c904c825011005701b805ede15f41b6061010dbc2be8278138061010ed835c19e0cd047021c09d8a0b405602941440248003f41e80ec06e02ec0f9d00d8068032418c088022de01f008003f81e40ce05801c00a7d01780b705a829c14809401a6002d80f203900cf8833c17c0af05300bbb81a00cf06302380fe06102ffe83c41dc0c905481c2500f107483240700300148098011f00e003f81e40e206102b80e0052020a083f810007f03c81b80c205701f4d016807902a80f007003501200178183c00e1c5c1e007203801a80cdfe0f006d833418c087038013b781b60cf066831811c04eff078836c19e0c6047013a5c0ae03580f806002f013003ac00e004001840b00570278083841920b804c8258128088dd06a02d012a0920420052800c003f81c408203801b80c0041a80bd0528254124014ff07883841b00cf0500182f00f803f81e40ec07102c00e0053700b0054829011007903481273017a0ac046822810800c8c01e40ae03801b80800320140046c030417009904b0250111f00c003c81a00c205702080f806e030a003000f206102080f8070030ff07e83ec13c09c049022af00f804001fc0fa07902c015c0aa029f606082e016e0af04b021c06d7f07002000c205e02c01400416107f02000fe07903701840ae03efd07883041700ad0500103f41e20e807082c015a0709b02d80fe07902080e006e02600b4001fe0c105e02bc140040b803c010007203881a00cc05002100c005a029012808802400a0036082f816e0b505682800812e05701fc0e203b01780b4043f40f607a03cc1a40b2bf03f810007f03b01b80b603ea704200dc04f7807c01fc0fa079034016006a029,0x184a17cd175c171316ca16191568151f14ae144a13e7139b134512e212a31257120111b81161110b109a10370ffb0fb20f4f0f060e950e180da70d360d110cc50c620c0c0bb60b520aee0a980a4209d10988093208c1085e08080797074106c40660060a058c052904c5045403fe03a8033702e0020701b1014d010400a000710000) else (0x8003041780b50580264081e60d505e02ec1700b504a00d3f81de0ea073033815c07ef807003641a80cf05b829812c088043816000d6007002000c205c02c00c6500a803c81a006a0300148017b51c0f4019e0ca06302380c205f02bda02a00e806802a80f006a0300148090033e00e805c02c014c08803800a28008003f810407803801b80b4041e00a9053821c0e004101fd6806302dc15e0990450220014006f007002000e206e03401840bc058028003f00092040004dc01fa0ed06682000e206802800c3d81dc0e706482a410f0007e83d01d80dc06d02d413c09204501f3f41e20e80708334160070c002000180097807c03c018007903401840ae04001c00dff41e20ec0740384160070b0038010007503081780b005500aca410805502680d404800c0040017f81e008003f81d80e206802f0140082030017fe836817a0ad04f0248115b00d505a82a414009900c7e83c41c20d804e8183b01780ad0550290059d00e1068032418c0990440122500a801c00d405a0290130023480e405a02a014c08403a00f007002400a9702b80dc03e01d80c005e02d0134001fa0f10740334160070b0038010007f030816009e020b003800fe07d030815c0aa050f805401f40f2076034016006e02f0148022fe0ae037013c07c030017809afe0ae03700f806002f013003a500a803c81a006e02f0148022f20a803400e00600290120022f00f804001e40ec07402c00a6e00f003f81c40d806102800c005ffc0fd07c03841bc0d806803001400800306783241820af0500230111fc0f804001fc0f207603701a00bc05801f00e2a80e406a033019008403a01600ac04400abc03e010007903b0184092038014df81fc08003f81e40dc06102b810405f7007f83bc19e08003881a00a00309702b807603701800bc05a0260075f82e014e0a004c825011008400c4001e20e806782c015e070e805c02c01520a204400d005c02c0147c03c01800810308103a815c0ab051022807602fff07e83c419e0b005681c3f41e00c005400c7fc1c20cf06302bc09de00c906001040636808403c815408803c01c00d404800c0040017a00e407003501a40cc0640240108050022ff07e83d81dc0de05f01fad415a0a90530264110028,0x1988193118ce187817e1178a1726170e16ab162115be154d14f7148413fa13cb135a13111286123012011176112010af103e0fa70f510efb0eb20e690e060da20d180ca70c500bec0b880afe0a9a0a3609d2096e090a0899080f07b907220698062705a9053804c7045704000383033a02e4028e0252020901cd013600ac00560000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x12e05701fc0d603e01780b404d3605b029c0fe07601c00dc05e016fe07b835c0fc07903bd68094038019e0c905b826412c08703000e00520240045602a00d806801e00e005a0290120030011ec0ee074039c18c0a69402bc14e08701c00dc06002901200226c07601f00e006e02300b6b83541820b805a8264110087a9053821c06c02ed706483041700b704c82501114803c81600a00490230110052008bf03f810007f03d01e40c2057017e803041600a204c824811c08c0454b815c07f03700ec05e02d0135a705402880b403a014008803ddc0d7068033c19408e02777035c1a00a804381fc0c205f01450018004101f00e006a02d0104001fe0fd06082dc16a040ff07e830416e0b50580283a01700b505802a4110028012fe83841820b80568102e00f004001c40dc06c0347e83c41820b505482800816004001840bc05c02c01400837e07f02000fe06e02f015c082037fd07a02e016a0a404e8264069fa0ec06682d41600ad05480b2f00f804001fc0f207303401600ab6106d01e80bc05c02d815c0aa04ade05f02dc14009f04c823bfc1e20e106b82640c14107f83dc1ae08003c81a00b0038ec03e01c80e006d03501980c8042016008aac0d603b01780b605802b815402d0007e83d01d80bb05a81f00f7c20d505a82a4132018bc03e00fe07903a0160082037fe078038010007f03b01c40dc06803081780b005001f5c41c008003081780b8058ff06f833c17409c049022ae014009904a022010801800bca41f007f03c81a00aa03500ce082f01700b705782800810006082f01700b70578283c010007103401840bc05802a814009a02d0104001820be05c02c014007f01f80bee20f007002b810007103701a00c205e02c014007c030017809a6c0b603c815c07c03801b80980330007f83041700af05001022c0b704c80d803c01800b801b5010807402e01600aa0440120050018008002d801c007903081700b0050020eee2be836814409e04e024811405a01100780380120055bc2be836c03c01cf683f7c41b00c906302a4110048fe04c82540fc015002f8834019a0ad0500238111fc0c105f82d80fc03f8003841ae0cf06482800c128054010406e02f0148090011e20ee074033415a070,0x1979191518a4185b17a7171d16d4165615ff159c156014fd148c141b13ab134712e1128b121b11b71160110a10a7105e10070fb10f4d0edc0e790e160da50d340cde0c950c240b9a0b290ac50a7c0a180967091008ba085707f3079d074606af063e0572050104aa044603af034b02970258024201ec01a3014d010400ad00490000) else (0xf806c03001680a8050026412808801c00625208402a812406a024006002000bfa0cd06082c015a03501600a404b580a803601a008203801a80b405200c0047c03501980a804382000f206802c013008203801aff83f41e20ef06683041780b0050021c0f8040da05d0270132097049022810ffe0fd07d83c41d20c90515be2b48278138092030808402579c1b40ba057010805dfa0d505e02b414009d04ce2506d02e8085fc0d605b01f80f2077fe06b01f80f207701bfc02d815c0ac05402000f206802c015407003501480239816c0ae054029c1440840146b02d815807903b80b3f41d80d0066831013a04cfe05f81f808203fb003f41ba0cd03c81840b0050020fe83c41da0c0043820009804101c00d4041fe0fd07d03c41c80d506682c014407c0386002b010006c02080e006a02d01480800194006002d815c0ac04001040700350180083e018007903401840ae04101b80c005ffe0de06b832416e099043815bf41e20ed02600b300150080034010407003501680a404000894838010006102f01600a0020d404381500090007e83841bc0d80680334141fc0df03f01840bffa0f306e03601ae0d504a01537715f414406102e813408403a01100780395a419809202656906a02480a9fa0d505e028013a09904660020009e04902080e006e02f0100030011fa0f207883b41cc0a2e004001840b0057028013c06002f0100030011fe0ee06b834019e0870276ee2be82880b404201d008803c01cfd07a83a81cc0b50517203501980c502a8017681ac0d406982480ae0558003f41e20ec07203701a00bc05802880f8070ff07b83a81c80b705175036819c0cb045016c09ffc0f807803040d00600280120081bb8b260a2021008b3b19340859d0c96042ce46490216763258300084040ce86490600108081fa0fb07303901960a204f027012408a8003f41f40e6072036c19a0bc05a82880f9d40da066032c11404aea06d033819608a0257903681ac0d3049014bc81b40d406982480a5b40d606a034c124052f207503981c80a2e806b034014408702b015009c048,0x17d0174616d5166515db153714a0143d13e71381133512df12ad1264121b116a110710be1068102c0fbb0f310ea70e1d0d920d150cb20c760bec0b880b590af50ab90a5609c909970965090f0885083c07a5074f06dc0693064a05f4055c051304bd044d040e03e903c4039f0360032102a4021901d00187013e00f500ac00700000)) else (if page < 28 then (0x33010804c0025402100f206802a812406a0300148030010005ff07e83c41600a80380138098028ff07e83041780b70580280133500840140013fc1fa0f107002c00c0051024ca016c0ae05602a00d003801a80a4011f00a804202000f206802c0154092035014802000bc00a204201800099c0cc0288127e010808003c81d80e805802200e006a02d00a0030010005b6057010407e00bb803c015808003b81c80e2068032014009a0300030012c00e006b01e40c205802b014009a04101f80e80380060026b02d80f2077021de01f00d605b02000f207203501a00cc06402c010400c004fa07b03d01d40e607203481640a20396b01c80d406603201580840060027f02100fc004f004201c0009fa0f107703b01c20b00384b815c04101d80c005e02d013003b7715f414406102f815c08403a0110073f41c20dd0540130051ac0cc05b01e40ee04cc005701e40dc06102080f8070030017809801de00ac02080c7fc1ae0c104f826411d0007e83e81d80e006d033017809c03e0173b817c0af056829811c02eff07e83d81bc0cf05f02bc0fd2703901c40da06a033010805a022c005601c4080031ae05601c4063fa0ec06d833c19a08c0266701c80d406603201380840060024001fe0fa07c037819e0be05b82000fc07903881a00b005001c00c2000ff07d03e01bc0cf05f02000fc07903881a00b005001c00dc06164c1500a20147f83bc19e0ae04001c40d005001f00bc04c00ef005702000e2068028013c07c02f0135802980e006601e40e206102e016c0b005002680b65c0ae05602a0076037014009801dfa0f106082d4132040ec03e01c80da06a033019009802c002de01fc0f806b02d810007e03c81a00b00419483fc1fa0f4078035418209904381f00f207103401840b0050020eee2be95a01e00c60510264114088038016808404101f80e804401c005001b7715f414405a021010407e03a01b80880396c0ae02080fc0474102800c004000b0047f83f41f00f407803b01b80c005e02000f94c06601700a00430065601c80d406603200b000c004fa05f02f01760b201780b40577007802000e2068028013c05f2c05601ac0780300168090019aa0c105b826410e018d706482801320940438063fc1fa0cf066832c1820b004e026411c0870207f83f41be0da067830417a0920457802000e2068028013c06002f0100030011e00a803c81a4093f00d406002b015008003c81a00b004101c00d4050020,0x1bf61bc71b301ac01a5d1a2e19cb194d18a9186d183e17801744169215d3159714d8145b13eb13bc138d133712c6124611fd11b4111d10ee10a5101a0fc40f610ef00eb40e850e2f0dbf0ce60c0d0bdb0b440ac70a2209b1096808eb086007870692060505c9057f04f504ab044803e50381031d02d4027e01e7017700ed00b10000) else (0x2f81600af05302380e206f027c001fe0fd07b03901bc0be05382880fdfe0fd0780304150099044021c0f207703a01c00ae04101a80900300140045581d00d6068032411008703b01780ba05802b8154090045002f403001600a904c822010804001b00a3e01c00d6066832411008704202000f207403881a40c205802b815409e03801b809002800c002f70324180087030817c0ae040f807802a010808003c81d00e006802c00e006a030e806a833c19208804381226c0d805b028013208804201d80ea03801b80d404c01800a8016da12907e83d01aa0cd064826410806402a0130090024006002000b6007f837c19e08003081600a00099a03f41820bd03a00e006a02400a5801fe0fd07a03b01c00c104c821c10007c03081600a0020b003fc1dc0e0068033c19208704001840b00570280083a41920a803c81a7fc1fa0f006082a0140040018ff83f41820b704c822010e0840200060029fa0cd06082c0150035014009400b5406a01d00c205802a8134028005f005402100f20690024d02000fd074835019a0c105a02c015009904201f40f204001c00d40512806602a010e06802600e006bfe0fd07d83c41b00d5064822010e048f805402000f2074034016007003501800a400bfe0fd07883341920c105e028010e07c0204a41b00d5068032418c0880420120048014006002000bae0d006483101320870247302d815c0a805382881080298003fc1a00cc06082c015e0ac04c822810e0840204001fa0fa07a03541980ac046822810807ca083e010007903b01d00b0038e806a83341920990247f83f41e20e807003401920c0054026410808003801840b004802080e006a028002ff83f41e20e806802b40e1e20c00548264110084034810006c028d4060013408a040002f203501980c5042015409bd00d706803241320870246a02100e805c02c015409a029012005000b9e0cd05682a414008e0445d02d814409e04e024811408401b0013fc1e00e1063026410e077038015bb81c00b0054821c0c004101f80dff41d80d5066832411804c9403801500680300104070035002f702ec1600af053023805dbc0da05f02e816e0a004e026412408e0455c01fa0f006d02f413c09204382000ee07203881a00c805002680c00097007f83c01de08003881a00a0030f804202000f206802c01540880350148030010005f00700318152096047022010808003401800a004f02080de000ff06082f016e0a004c8102a0108049004fe83b01b40d0066831017409e04902280990007e83c41dc0e803801b6580ac036013408203501680a7c416202e0167f83f41e20ee06802b40e10007e83841aa0d004c8183f41e20ed07002a00d006002080e006a0290040017801ac0b603c81dc0c1fa0f10708354132060bc830010004101c00d405a020,0x1fe61f831f051e131d471cca1b971b341a901a3a196e1895182417b316f41642160615a3151914a9143813ef130912a512281191110710550fff0f9c0ef70e6c0e080dbf0cb30c5d0be00b970b410aeb0a610a0b098e091e08ae085807e707910707062105b0050c044e03ea03bb033102da0276024701f1019a00f600ad00640000))) else (if page < 31 then (if page < 30 then (0xc906082e01520a404401e40e2069dd857d051010807402200e5801c0080030816c0b005702a81433c1920af0568280118088f805402000f2074034016007003501680a40110007e83841bc0d006482e814009e04c8248115fe0fd07d83c41920b005101c2000fd07d037017807c036c001fe0fa07702f80fc07903b815e000ff07d03e01b60cf05f02dc10007e03c81c40d005802800e0061bb8afa0a203081740aa04201d008803c01cbc03e01e00d606a02d810007903401600820358003fc1f40de06782f815e07ebc03e01ac0d405b02000f206802c00e006a029ff06782f814009f04b5e413806102a80d405a01dab03580ec06102d81600ae05500b7f83f41820bb0580280081d20d4066032418a0a9042015409b3407f82dc13209603c815408203801b00d405e02d014809c0480058003f41c20d4064826410e084030012006a018e906a033018a084e406a033018a084f806002000f207402c015c08203c01c00dc06002fbc83fc1e00e006002c015208704001a00c005002080e006e020e906c02a414e0a004c822010e018d805c029c140099044021c031c00c0054829c108080038818009e04101e00e006e0309a03fc16e0a604c82580f205502080e006c035016809000bfe0fd07c03c41c00d506002a014009904201f80f2068030016007003500c7883841920b805802a413209204502100900189482100aa04d01a8090010005d8068032418c0a804401e40d2048e706c03401920a9044021c091b40bd055827811a087fd070837419209904b022010803500c5041f00d4054021010007903401600820359483e010007903401840ae03801bc001fe0fd07603981b80c505e021c0f9a80b404e02541080358003f41f40ec06e01e40ea035fd07883a01c20b0056028012a08e0450220108070f007483240f2070034f0303901a80cc064e060e403901a80cc0649702b80e406e03501980c806102f816809e04201f00c005e02d011007002400a8003f41f40dc05e01e40ea035ff077035c19e0c9047013a7c0ff05b01f807e03a01b00b803d2803400e0060029013009000b6007f83b81c00cf064821c10006102c015c0a0020f807803a41cc0c505401a3801be0da06b032417c0b704b022010e07e03781980bc03f01d00d804ffe0f807803801800a904381e40e006803081600ae04101bca41fe0f8078038019209904381e40e006803081600a004101c00dee00f004001c40d605001800bc05b7007802000e206b028013c06002de3833c10ffe0fd07c03d01e00dc06783341800ad054826412408e045022010007c02667832416e0a904c822010ffe0d406782c015208702a010407e037e805b82c0152099044021c0517007802000e206b028013406002fb6057010407e01f,0x1f5c1eec1e931e221dcc1d351c9d1c3a1be31b721a991a0c197419101878182f17d81767171116a115c8153014f414b81414134812d8127511c4110510130f7c0f180ea80e450dfc0d7f0cf40c830c050bbc0b580ab40a6b0a2c09e008e0087c082607b5075106ac0656057104b303da036902f802d501e3018d011000ad003c0000) else (0x2e00ff07803781a00cf0630238100071034017c0a0030b003fc1f00f006b833c19209904382000f207103401840be05802800e0060020d4066031414a084ff06482e015c0a904c821c0f207103481840ba05602400bba01700af054828812408a04380a3fc1ae0cf06482bc09d5606b026412e08703b01780b00570237f03b81800b605802bc14c09904b823810e07f01b80bbf81dc0cf064830016c0b0057829813208e044021c0fe037017001b3c1920a604f82641100870037f83b81a00cf06302fc11c07f0275c41fe0f8070035c19209904382000f206803081600a00380107f83c81de0e4067828afc0fe07782000fe057027810406ffc0e004001fc0f206e03081780b005002080dc041fc0f807b83bc1bc0d806b831816c09603b015bc018008003f81c40d005002080e005e020e005882a40c002efe077838010007f03c81d80c204f01f0067a01b00d006783241100870245c01fe0f006b834016c08704001a00a003601800bf5c1a00c9054826410e07903881a75c1920a604b0238110087f807801fc0f207603a01c40d005802800bff41ac0d006783101820ba050027812809204602280c205d02b0157c01c008003881a00c205c02c015c0a004f017fc035810007903b01d00d005e02c015c08c016afa16007003681800a204f027010005c02c015c0aa05002057d06d030014409e04e01840b40420200088043b18b7a0c005101080800228003fc1f40e406f033c17c0b705101fbc41b00d0064831011007903480a7f41f00e106f03601a00c005002000c14106b01d80bc05802b811802d5606b01fc0ec05b02c015c0aa016ddc57d051016808402f01680ac04401e00e4001fe0f1076034015e070a0030010007f02080ec0700350187c038010007f03c81d00c205802b8140070020bc03e01ac0b604001fc0f207402c00e006d7807c02040fe07903a01a00b00388003f41e40f107303901a00cf05802880e1f00a803c81d80e806802c00e006a02d01480236396f8b260da05d8273f41e20c004c81800a8040fd07883a01c20ad0387f03800fe07903701840b004f02080defc0fe04001fc0f206e02f010406ff00c003f81e40e2068030816008203801bf383681980cb045012be018007f03c81c40d005802080e006e0300107c03000fe07903a016008203801b80c0041e00cc03801840ba055a0030015c0ac04001fc08203801a8083e018007f03c81d00e205802080e006e0300107c030010007903b01d00c205802080f8070030a003fc1800bf04001c40c204101c7f82fc08203fd406002b015007903401840a803801a8080011800a803c81a00c204101c00d405a0290100023fc1fa0c105b82b4133bb41c007203501980c8060e8070035c1a80d0064822010007403481840b005502801340400148003f41c20db06c035c1a00a0,0x201a1f681e681e2c1d6e1cfe1cb51c371b861aae1a4b19db190f18c6185517b1171a1690165415ca156714c2145213fc1372129a1203116c10ab10110fb80f3a0eca0e4d0de90d780ceb0c940c230b8c0b010a900a05096e092208cc088308060795070b06c2062b05a1055804da044303ac033b030c027501de0195013c00640000)) else (if page < 32 then (0x94830010007f02080e005e020fd07603681600af056829013c09c046021e000fd07a03cc1d80dc03e01ef2418a0c0022810000dfa0f107083701920ad05101c008203d01af783a81cc0df06702b80ff0007e83e01d80dc06002a01000790340160082035014808000bf00e0064830015009904382000fe07903401600a003801800a0041e20e006483141800a804c821c10808003f81600ac05002480e006002800cd001ae0c906002a011008704001fc0700300140083fc1fa0e1067832418c0990420067f41c20dd06c03401920c604402100917907f83c01c00cf064821c10007103401840b005702800c00414e087014809f5815007f03c81dc0517907803401800a0047022010808003f81c008803801a80900400140047c03c01c00c003f81e40ee07103401840b005002080e0061f00e006002a014408403f81e40e205802080dc06a029cf064829813208702b00d80314e08701b00b804f3604c825c10e07601f00e006e032f8078032416e0a804b022010e07f03c81d80e206802c01400700300147e83c41c20c9054826410e08403c81c00d2029f807803841920c0054826410e08403f81e40e006902c00dc06a029b803c01bc0d0064830011c08703f81e40e20680280100061fc0c9054826410e07e02700dbb817c0af054829810e02efe07702f815208703f01c40de02ed806a03401920ad054829c1400880438210091b00d406803301920c60548220108048e906a03301920c50548212f00fe07c03841be0b604001f80f206802c0138083fc0e106f833c1800b605782a414c08e037810406e02efe070837c19e0ad054827010e07e03780baf20f0064830015209904381fc0f2071034014008203801b0083f81dc0df06002d815e0a905302380fe0370177e83841a009904382100fc06001a806402b920b6054826410e07f03c81dc06c02ef807803841be0c005b02a410e07f03c81d80e206802c014008203801b00c3f81dc0c005b02c015e0a604f02380fe0410176482c41520a0044013805c02cfe07703841be0c005b02c01580a904381fc09c03701700b3e01e00e606f83241800a904c821c0fe07903801a00ae03801b00666c0e106482d813209404401d80ae03e01c00dc065fa0f107403841920b0053826410e0840380062100f205702200e006e035012008003200c002ff03bc1c00c005701fc0f2057028010006e026e806b83401920b7054826410e029fe07c03801ac0c005802a413208703f81e40d006002c01040700360180083f81fa0f807883801920c0054826410e08403f81e40d206002c010406a029fe07c03bc1ac0be05b82a414c09904381fc0f2036fe07c03c01c00c906002a413208703f81e40d206102c010406a029f807803a01c00c9060022010e07f03c81c00c2058024010407003701a80c3d81bc0d7064826410e056fe07c03c01c00c906002a413208703f81e40d00580280100070037fe077838015c07f03c81d80c205702800dc05e026e8064830015209904381fc0f207702000a3f81f00e606b832418c0b604c82580fe076030817c0adfc0f807303781ae0c906302d813209603b015bf81f00e606f032418c0b604c82580fc07902b6482d8152099043815806c02ef806002000fe07903401840b004101c00dc061fc0e006f830010007e03c81840b005002080e006e0300178083e0100079034015c0700370100064028008,0x267426102586252224d9244f23f9232d2255216320be204e1fd11f051ed61e8d1da71ce91c381bd51b991b281a4319ac18d4181517b2175c16ec165515d8158214dd142c13a212d6123f11b5113810460faf0f4c0e8e0db60d110c7a0be30b4c0adc09ea08f80854077c068a0634055c04b8042e037d02e6024f01ec0155008a0000) else (if page < 33 then (0xfd07c03c41aa0c906082a013208704201fc0f207003401800b00350148067f41f00f107003241820a8051026410807f03c81d00e0068030016006e035014fe83c41d00c906082a013208704201c00c00288003041780b005402800fe04001f80a3f41e20e807203841a80cc06482c0158099045022010e084030003324158099043813806c02c013e7832416e099044021c04e006cf06482dc12c088043809c00dfc0f806a02a010808003f01e40d005801c00d4060029f805402000f206802c015407003501800a400bfc0ee070033c1920a604c823810e07f030813b601820b704c822010e018ff067832416c09904381fc0f207701b7f83d81ae0cf064826410e056fe07703801a00cf064829813208e04381fc0c204efe07703801be0c9053026411c08703f818409dae0c9053026411c087fe07703801be0d6064829813208e043817809d7e07f03ec1c20c104001fc0ec06102f010406ffa0e106f830417a08702700b2000ff07e83d01d80bc04f027012408a03e4a41fe0f8070035c19209904382000f206803081600a003800cfe83c01920c104c82100f2070030016006a029fd07803541920c10380183e01e00c906302a012c08704202000fe07903801a00b003801b80a4049fc0f0064830416e0a804c821c0fe02e0146683241820ad0500238111c00d404001d00c205e02c01540a004d00a0017fc1fa0f006082a0140071018fc03c01c00c9054026410e08003f81e40d006102c01580a003801400678010007103081600ae05002780bc04000c0046b83401920a804c821c0f2071034fe83841be0cf06082bc14009c0438102000fd07803241820a904c821c10807003000d7fc1b60cf06483181820bd05a02c01580a504c823810e08403c81c40d2019f804001e40b005702a80e006e0350100064010005f805b02000f2068030815c07c03801b8098033fc0f807303781b00d706482d813208703f81e40adfc0db05f82d815c09e01f7f835c1920bf04c821c0fe056fe07703801ac0cf064829813208e043817809dfa0f407983b01b80bc04f027010e07cfd07d83cc13c09c043fc03801b00d7069031818209904b02000f206803081600ac05002080e0033d00d006483041680a904c821c1080410140066e016007f03c01c00d0063023810007e03881a00c205802800c005e020b803f81e00d0063023810007e03881a00c205f02800c005fd00d006082a4132088043821006a02800c6802e01680b00538280132088043821006a018fd07083241820a904c821c10806101aff836c19e0cd063023809dfa0e1064830415209904382100c004101aff02fc16c0ae04e80fbf41c20c906082a41320920300103e01e00e006001fc0f2071030817c0b005002080e00532907f83f41e20e006c033c19208804382100e006002a81200480140044001fa0fa07883901c00c9054028813208403c81a00c004902080d4052019aa04602000ff07e83e81e20e407083401760a6051026412c07e03c81dc0e806002e01600ae0380100064028008d4067033010807902e016009c035014805000bfa0f807883801920c0054022010e08404001e40e006803001600820350148066f014007c03801920c005b822010e08003f81e40d006002080e0033fa0f807883801920c004c821c10808003f81e40e006903001600820350148080028008a402a010806802c01400920460225f82f014007e83e01e80f107603801aa0c9060026410e08003f81f00f207703901900c005802080d4052018,0x27c826d625d7254024c223ea2387232422c12210217920e2208c200f1fac1f081e711e281d911cf91c961c0b1b3f1aa81a52196d18e3188d17f6179316ae161715a7152a149213a012fc126511c1116b110810710ff40fab0eb90e220d3c0c7d0bf30b5c0adf0a8909ff09b60946089507af06bc055404bd03be02e501cc015b0000) else (0xfe07e83e01e00d00648300152099044021c10007f03c81c00c00580288104070035014008000bfc0f807803241800a903c81c00bc05802880dc06a028fd07c032413208703c81600a0035c278ef27eee009ff83f41c20d0064830416009904902280c00409604001fe0fd07883b81b80d506482f01600ac04381c006a03001680900192807f03f41e20c906082a014409904201f80f206801a80a6500d405602a010e079034015006a029f107781fc0df2807e83341780b005682a00d003801a80c00580290047e83341780b005680d4058029012e082fc16c07f01fea83401920c605402200f2069014ca41aa0d0064828013208f043821009002400c0030010005f805402000f2076034016007003501800a400b0007e83c41d80e106e03241780b005101f00e10007e83841ba0c906082dc16009904382100c003500cff03f41f00f1070837c1ba0d406603241820a804e026410e08403f81e40e005c02c00dc06a02900cc001fa0f106c03501980c9058022010807903480a7f41e20ed06a033018a084,0xc2c0af90a4809d809cd09c209b7099f09080815075606d806a905f70587054b04db041c038502ed023b00fb00560000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2135 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (7541+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7541 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7541 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7541 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7541 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7541 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7541 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7541 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7541 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7541 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7541 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7541 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7541 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7541 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7541 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7541 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7541 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7541 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7541 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7541 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7541 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7541 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7541 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7541 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7541 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7541 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7541 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7541 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7541 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7541 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7541 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7541 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7541 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7541 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 23, refAt (2112+i.val) < 7541 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2135) : refAt (i) < 7541 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7541, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2135) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7541, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2135
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ef06ec81994004600b101ff82a5c0de2000b012e81ffc1c66040d037b80fdc146e0a430519828d41cce016b00b48070c0516027700bc81adc003a0e7b070b42b2e0fde0dd903328008c016203ff054b81bc40016025d038781ffc0d8e08a7073883984081a0acb01fb81adc147a0311083880142168f015b08548120c0df607ad037480ffc0f6606df05e08201c0f6e074d03a581d4c0fe607f103ff83a240d6e0b470411814dc0762083504c3823ac07e2094d05f7c0c3c1dc50b47854b81bc40df607ff0363802bc114e0acb075583a54151606f7014c80c4c1ea60c69007f42b2e0d8e00af03f783764152e06f10005809740fe6063503f881874145a0bc5038281b4c0c9607f503ff838cc081a06f701fb823d604ee028b014c80a7c01fe00fd05f7805ac01b200c500ab834b209070753022d820940a6a048303d681ecc0dd206df023b8350a0907053503a981254092e0465023b807060dbe07a903744056e2152074d03a981fbc0fea01c100ad8120c0f7607af03da81ee4116e059f033181bf41bde06e7036e802c4112e02ed01ff80a44152e097503774167e104607ef022d814f415960af7076b8196c0dc20dff036c832a4168d048380ad807042152074d03a381d4c0e8607ef03ff837640dfe066500588414c004607ad03d981edc05de06e9036f80ffc152e06f1012e8002c1c9e0e610719810340dee03f7013682fd202b701c10411842a40e96074703a981d0c0fde07f303f881fd40ffe03b1041a823d402b607bb03d781ed40f72059f037e837bc0dce06dd017680ffc1d120807048282a5c0d6a080f04c3819ec0dde00a70137800a400160287051b80a6405d6011f048f83924081a0aa3037a8127401e20b1f055c8264c088604410241831ae09ae02d2858fc1b9c0dfa069105888086403720b0c82cfc1fbc0fe61019080a4056e11ea01c1041a80ec4104610a903a581d1c0ea6074303f781c3c0fe607f103fa81ffc0c960dd9031a82f140da6061d037f8167c0e0a0a2d037d81eb40f6607b7017781ba40dbe03ff07448201c120a06b704c3819f4014e026f001480a1c053202eb015080a8c123e0aa3007882a5c0de2000b0770828dc023a011f072481bdc034e0889049f80b54031a015b03f080614030607d7000b8048c1a5a02a781538299a152f07ff022c82a5a123f00c30635423d60382083501d8842a40e96074703a981fbc0fea07ff0095812941c660b1f03dd807dc03da10210742823d4123e00b3022d81bbc1bde06f5081c81ad2163f10a9009581d4c094a0e3300e0820d41046074703a181fbc0ffe0dd9037f81bdc04da059f037d81eb40f6602ef037481b7c07fe0e890403839bc120a040d035b81bc40cfa03f700538097400160dea82cfc1fbc0a7a101d081e407062152074d03a981fbc0fea07ff00e081eec0f5e07b902cf822dc163e06c5033181bf41bde08a707ee81b9c015e0e4f035a80974062206ef022c830a2163f10a903a9807040f7607af03dc8167c116e07b503a681c3c0ffe045b058f81b240cae0c59035f81af405da00b1072780ffc04ba0a97036042c7e08b610a903a9807040f7607af03dc8167c116e07b503a681fbc0ffe00af017e82c7c0cce0ddb037581b841c9e03ff012e82a5c0de50b1f817e802bc104a045b085481d4c0f7607af03dc822dc0f6a074d03a581d1c0fde07ff078d82c7c06220c29032e81b5c1a92067505b380fcc1d6e09c10465c1a2c11960e018413824121853070f01ff824541673040b020780d2c1d310b1f805781fbc0caa06ad03578352407fe066d054b820141d6e0ef9056bc27040d0508b783ff807bc03da0663045b819720b3f10a900e081ee40f6a07af03dd81d340e96074703a981d0c0fde070f03ff8167c15ae06c9062c81b140d7e06bd01768116c104a03ff07448201c152e040f0354824340d820ff90053809bc0cde000b0143800a4146d0ad7885481d4c0e96074d00e081eec0f5e07b503dc8167c0ffe00af056b81bf40dce0f1b074481ad215af01c1017e802bc2152075303a581d340f7607af03da81ee40b3e07ff022d8209418520ad7037581b841d12080707e082434053209b5033f42b5e2152075303ff807040f72045b075e80bf40f7608250614802bc0e96074d03d781ed40b3e0f1b059c80cfc163e0e89070081b8c15160299007f82704136a00e503458232c1f5e0ad68700c1b5c015e03f3054b82d9c12120675070082ac2167300af035681abc07fe0807023a82a5c121a0ee90700819b20b3f07ff00f78167c0d8a06bf045bc116c1eb1059f80f7807dc0ffe00af00f981bf40dce0e89073781ad40dde025d0789407ce015e07ff022d82094081603ff03fb824240dd606d70486809b4116e06750371826d404ba0e4080e0c42a40e9a074703a981d0c0fde070f03ff837640dfe06c70057807040cca0023059c807cc1b06059f037d83e5c0f5a07b3035b81ba40dbe031101ff839bc122a040d037880d3407ee000b05ffc28f400a10b39833281b1c015e02f103f7837640e9a074b044b8239c02120291035b82704050e0693013681686167206f682cfc209408b607ef06ec81994004606c7005780bc40e96074703a981ffc03e60d830205838cc17fe03ff03fb81bdc0dd2026d03d481b7c116e06f1012e8002c1fc20c2c80e0c1b1c015e06ff0178842a40e9a07ef03ff807040b3e07ad037483a240d6e0f8507e883e620b3f01c10363802bc0dfe02f103f7837642152074703a981d0c0ffe06fb022d82094185210ab047381adc163e0e8902d081ba41d7a07a907d581b7c0dee0401072482a5c0b3e0e1b03784239e05e2074d03a5809bc01b608e68855c209408b607ef06ec8008c0d8e00af017881d2c0e8e075303a181ffc03e601f107e88102c17fe06b701ff81fdc163e06e9000081ea4145e06df04da82fe6121a067c80e0c1b1c015e06ff0178842a40e9a07ff085681eb40f6e06e9074481adc1f0a10ab05fc807041f2d10ad8363802bc0dfe02f103f7837642152074b03a981ffc2159) (ReplayFast.packedGroup 3 0xdd306e9054580a6401fe00dd806e8035c148706910519c0cf411eb04d307e541ba60d8a02fd005781fbc0fea0def03778002c04ba07f3031981fc40c360a2d0368827bc0c9207ff04bf83d5407ee08f5037a4070e08b60825029a81254092e0465023b81b5a02f3015b085481d340e96074703a981d0c0fde07ff06ec8120c0df607ad03d981edc0dd206df01ff8201c152e06f1012e8002c168e066500588008c15960823029b8412c0cfa0179073083cac1ce2089701808022c147a0e67008f8385c1c920bfa80bcc056c2152074303a981d1c0e96074d024181bec0f6e07ad037481ecc0dbe0b470565814dc1046))
def a0 : List (Nat × Nat) := [(110,0xff070033c152087030010407e037), (173,0x1fc0fd07c03c019209904381e40b0035), (188,0x1fa0f8078032413208703c81c00b0035), (224,0xf006703300e0051), (225,0xff07e83841a00c904c818009c04c), (249,0x3f81f00e807083401920c0054826410e08003c816009c04c024010406a020), (339,0x14703f81ec0d40660320108076022), (577,0x7f83f41e00e106482640e0051), (719,0xfe07e83e01c20d0064830415009904381e40d0060026012006a030), (720,0x78032416e0af044021c0e0056), (884,0xff07c03801a80d006783341920c606002a413208704001e40e206002c015408203801b80d4060020), (1115,0x3401920a804c821c0f2071034818009c048), (1125,0xce066832415a0a0044021c09c02e), (1139,0x1f00c003f81e40d00580288104070037), (1146,0x7f833c17c0af054829810e02e), (1167,0x14004001fc08203801b80d405a020), (1305,0x3fc19e0be05782a410e02e), (1313,0x7f838019e0be054821c0c002e), (1355,0x1aa0cd0648318132048), (1387,0x2800c005b02b810007f02080e006c020), (1423,0x17e07f03c01cc0e0068033418c0ae04702000ec071030015c09c037), (1436,0xf807803601a00c906302dc1500a7044021c0d0048), (1527,0x3fc19e0be050027c132087), (1532,0xf006803341520a004702200e002c), (1535,0x54021008803801800a404c02400a0030010005), (1556,0xf807803601a00cf06482dc150096044021c0d0048), (1589,0x2fc0fe077833c15e08003f81d80bc03e), (1792,0x3341920af056828011c088)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74b03a681eb40f66016d071f81d4c1c6607ef03ff8225c041606eb035f81b940dc6026d012e80a2c1e3202990357803fc067f033f04d6c03941f350897805380154015e0e388105c1d2c0e9a07ad03d981edc0946016d03ff81d4c07fe040d01fb81324098e0e89071f838cc0e7a074703a181fbc0e1e05eb02018010c0082020b062c81b040d5206850005803b40fef0a3f003a4082e0e7a074d03a58082a0bd70fcd037981b240df20695012e809dc01ae0f108201c1324098e07ff07448201c07fe04a303db81d2c0e9a07ad03d9805b41c7e07530719820dc0fde040307c781b041cee06c3034280974034e028b0274c0bac15e50403825181ffc0ea607b70206832341c7e083703d681cf40e9a074b00e280c84137a0a750105c082c04ba0f19034180c2e01c20dcc8105c1cf40e9a06b103468036c1b9901c584078322408420d51022180b8c03620f2103598307c0d05016d83ff81b840dae06bd0744839bc015e06ad036c809741e31008988548004c0f5a002903a681d1c0ea6045b0412814e4038a008900b6820e404160465062d8126414de030b032e81bac0162040303718097412ea0ef70148819d420b210948201c42a40f5a065d0058807140f6e07b303a380fcc152e0b670484810060cea026d04aa826b206170029041c8082c18b60a6f024f8126c08b610a903a9820940a720465024c812c4038a07b703a381fbc0fe607f103fa81ffc07fe080704c38265c08e60479079682a5c1912102b04a683abc211205fd02f5822bc153600b5014280a44052a0df3072a4082e005208390854807140a72045b03db81ecc0f5a074d03a381d4c0e8607ef03fa81ffc1bfe06d7032d8008c07fe00b10205805e4081e089707278126c093e0ed301fd80a44147a025d07968118c050e00010185834fc20d20dce80b6c0224002610a900e2800a40a720825022d81ecc0f5a074d03a581d1c0ea607ef03fa81ffc02da0465024c8082c0802065d035f802c41a92067505b383fdc07e60eb7007e410060f6e07ad03a681d2c0e8e075303a181fbc0e1e07ff01ff8201c152e040f064480fdc05fe00b10785809741c360953077b8316420ea08e706ed40bfe0cae00af06c04082e08ca04b1029c81d4c14de0179062d82d6c07fe04030405820b40dd6043500f9c21dc1fe9016d829c81d2c0fde0dff036b8196c0d7a03ff0058805e405fe0d57023183fca011300130854807140f6e07b303d6800a40e96075303f7820dc0946101d062d807cc0d7900138014842a40e9a075303f781fd400260def037e805b40cc600b10044812c404a60839029d8222c18ea0291010581bbc04ba0f2f04ba4082e2152074703a681cf40052066300588022409620253029d820e40ea6088b02708425c0fde07f506f7831d401020401037381eac0f52029105c08022c00de0c3d024f821a41046002303a181ffc08b2046b083f8423407e6089f06928269c20d20c8901e0821dc0d6a067b05e3801a41b1e0d03083e81f34041604e907354100610720823033181c3c0ffe0997034882bf40d6a031101d482454069a007501e88328204a700890331802c40fde07f506f7842a40e9a06c5012980bc4080203ff037a81b9c04da07ab084581b1405e207ef03fa837bc005210a903a581d1c14de1005071f81fda011307ef03fa837bc0cc600230058800a42152074d03a381d4c0e8607ff036e81ec40f5206e701ff8094c10460839029d8096c18ea00a3062881bbc08b2107f0207841a407f606b5051e809bc20fa030b0044839b406520b83001883f5c0d220261807882f4a04b70a6f08478222c04af108102064094e0cc600b103f781fd41bde0029085481d340e8e07ff036280bc415960e4f063a8381c2012025d01298095c04b60261008480b74052206ef080080a1a159706c501788198c0fde07f506f7800a42152074b03a381d4c0ffe108f080281fde001606ee80b6c004c0dfa0029085481d340e96075303f781ffc106e04a300b6830f40a7606c5005781fdc0d6a0e8507d083e741f3d07f78362802bc0e9a074b047383c640256025d02cfc38fc0ddd016d80148128c106e10a903a681d2c0ea607ef03ff81b740f6207a9037380ffc1d120e6f020681ad40dde0ed3005380974095e04df029d83c640d8900138014842a40e9a075303a181fbc1c06045b0412814e418920495024b8119408d2015b0009820e402da0ded076b8421c080a059f03d481bac0cba1085035741016107207ef03ff829bc2106107a80b6c116c0e9a074703a981d0c0fde07f103ff80ffc100e0b7700bc80c0c1726049f07698103c0f620dff036c837f40cb50013823481194104a045b0014842a40e9a074b03a981d0c0fde07ff017f81fec07fe07f7020183ae41bda00b304d4829bc002607a9035e81b8405e20d768009c02cc07fe0401020281fbc0e1e0909035f81bac0cba062f032281b340c2a06e30136806e405e20ab1012e8001c1e960e4f075b80a7c002600fd079a805b4018a0b4484d4c14e40fde07f107928102406060ed3040782154095e082d05ad824361fea0c7a817fc1d4c02f202ff01f6c102c081e049f076940bfe0e8e07b1035e81b841bfe06d9032d80bc41be1017983a9829bc0256040a80adc116c104a0539024a811941c0607ef03f881ffc106e04a3026f82e4c095e10768014c42a40e9a074703a981d0c0fde07f500ad805e40f7607af03da81ee403860def037381b7407fe0a9703778097400160029045b8198c0162002307278225c05fa02ff01488022c147a06c501448399c023e0823070b839241c09002980ad842a402f207af03dd81d4c0f6a01c3037381b7407fe0807080d81fbc0fea0def03dc82a5c0dde000b012e81d340e96074303f981fc40ffe06e907448208c07620835035a82434130e00a7033d826a4005202fd0565814dc050a0299014a8399c07da03f1006180f6c02090acb805381fbc0fea0def03ff8129412fe01ed07aa80fdc20420fa5037a41ba60ffe0e89035a81bbc07fe06c5005780bf40dd1) (ReplayFast.packedGroup 3 0x4038201829bc1ca608e7008481ab413820c6703444100e07fe07ef06ff81ffc1c660e6f020681b6c0db2011f019fc09b417ed016d88548004c0f6e07b303d6800a40ea607ef03ff820dc0946016d029d8137c187a04af036b80ffc1cde020b87698103202db10a9000981edc0ea600290251838cc106e0bcf03d981eb40e9a074b00b682fb404160403037581afc0dca109700578239c04da01a7035780cfc1849040383ff83a24080600a7005781aa20807074b03a681eb40f6607b70251805b40ffe075301ff8103407ee04c707448082c1c7e0e3303a381d0c0fde070f02f58100c1dca0299044b831641c3606c0844bc1d2c11ce0ad68105c128c0f6e))
def a1 : List (Nat × Nat) := [(9,0x3f81fa0f8064826410e07903801800b0035), (20,0xfd07c03c019209904381e40b0035), (68,0x3f81fa0f8070832413208703c81c00b0035), (173,0x3f41e20e1068032415209904381c00c000c), (182,0x3f81fa0f806482a413208703c81c00b0035), (188,0x3c41b00c906302200d2051), (226,0x1fc0f106b034019e0cd06303141800b605802b814008e04402000fe079037018409c04101c00d4060020), (249,0x3bc1cc0df067032c15c07f), (261,0x1d00e406a03401980c90630220108048), (297,0x1fa0f807003241800a804c821c0fe07903801800b0035), (299,0x7e83c41da0e806a03401980c90630220108048), (301,0x4001fa0f106803301920c605802a011008403c81a4090029), (304,0x78833c15e0a603f80fc06e02e), (383,0x7c03501800ac05402000f206802c00d4050020), (389,0x6002b80fe079037018408203801800bc04c00e), (415,0x3e010808003f81e40b005702a81100700350120030010005), (502,0x1e20d806a03401980c90630220108048), (512,0x3e019c0ac05402000fe07903401600ae04e01c00d4052008), (513,0xad00f8078834019e0cc06483181800a804c822811008704001fc0f2058028813009004101c00d40480200060028010006), (514,0x4001fa0f106c03501980c906082a013208703c81c00d2060), (628,0x17907f03bc10007f03b017806e02f), (719,0x74038019a0c904c81800a8048), (884,0x3fc1f00e006a034019e0cd064830015209904381e40e206002c00d4060020), (1019,0x15c084037011007c03001780980480140070030010005), (1099,0x14007c030016c0ae04001fc0f206802c0144082038), (1158,0x3f81de0ea073037c19c0ae), (1236,0xfe07e83c41d00e6070837c1b00d406803381980c9050027011c08804381c009000c), (1238,0x1fc0f8077835816e0a9053026410e07f03c810407e036)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ad0237825da07bb06c5033d8030c0fde07f506f78008c168e09b504c68262c021206b5002880c441db102ff822d8209415e9029580148004c004a10a90299802cc000204b1009d81d2c0ea607ef03fa81ffc08b20e09023580fcc1bde06e7036283d040f5207ab07f98389c1c7e0e51017c8202c02e7049f06aa40006215200290299804ec168e074d03a581d1c0ea607ef03f981fc40fea07ff06f6802bc197e0e03022d82094092a0497062483b5c13960b690234811f4173e000703d4837fc0d7a06db036c8008c0002025d01298047c1e82040f0204831d41c9e07fd03fd8127c00ae0173014880bc4201a02888129c1d1c0e860c968003c1fbc0e1e07f303f881fd40c5e064503668185413e606e304f18001c1a36100b04ee82cd40e060a2b00cbc274c15560a1100b6c283c0e0209d704ed8346413c20f2904fa404ee0ea60663032e8116c104a049503d483742016708370251830f4016600b583d681ecc0dad00b383a981d0c02b600af837381ea40db9002580148004c0a6610a903a681d2c0e8e075303a181fbc0e1e07f303f881fd407fe0807026282f3c1c160b470012802cc0f5a07b303db82ef40882043f0697811dc091600b50057831640d7a06c1033781b0c0046000b02588105404ba0b5b024d8127c1ae20a6f0681831d41c9e0f2b027a828f405de027702978047c0d5203dd0709402be0fde10a903a981d2c00520013026282f3c1c160025005981edc100e03ff03d6810fc08ee00b503d982d1c0a66074d03a381d0c060200af06ab819dc1e6e0b5b05378250a016b0b4706fb8195c060202ff0537838f20167002500148004c098a0bcf05a3842a40ea60e0b029981d2c0e8e074303f781fd40ffe008906f781b1404a60663033d81bbc0046025d0005802cc0dba04b105ad835c414de0e250795804241afa1011066d8115c1e1a0eef037a402ce0016002303a381d0c1c620119009d829041c1d00af86a48354c14de0e108044c116c104a0bae8012c00a4002604c505e782d1c21520753070580ffc0e96074703ff8116402f2002503d981edc152e065b035e83c240ce5002583ff842a4005203ff022c805e4002604c505e782d1c0ea60e0b029981d1c0e8607ef03fa838240d8a02530331819ec1bde0e25000f8381c13860b5b04068127c1ae20ec50807800041c9500138014842a40e9a074703a98004c0f5a07b303db805b4004a0839029d802240cba06d70375802c4096202ef0445802bc0dc6025d04ba83bdc0522067506bd80122015f0029036b812c40cba00b1085481d1c152e0e27048482014080100898014800941072082300b6802242152075303f781c3c0ffe01970053802c4015e00b3005a819541b521069080f80c441b1a0c7880cbc00a40ffe10a903a98004c0f6e0025041c814ec017e0a6f040380ffc1046016d03d981d1c0e8607ef03fa8065c052a02ef01808199c1bb606e103798426c0046000b08258097401160a3d0733819fc1e56011f054d839241acd0295885481d0c0ea60747000981ecc0f6e016d001280ffc005207ff041c814ec017e0a6f00cb8201c1046073d03a681fbc0bd6025702588412c130e0997027081324052a094303468426415fa0109014881ac40806028701d4836a404da0eb1067581bb21287070f03ff809741ac6107304a94100e0d1a067700708030c1285029583f7842a40e9a07b3012b817ac0052053b041c8208c0f6e074703a981d0c1bee065f072d8194404ba000b014280bac052a0a3707338047c1c92066104448038420f1025786ff8196c20da06d880cbc1fbc0ffe0459054b8103c0dc20dff032d8394c07f602ef001180a44147a02870000809bc20d206ac805fc0ffc0fde0e6f026f830f404ad002580b6802242152001303d981eb40052074d03a581d1c0fde0403025880714168e00bf032e81bac0d7e00250537835240cea080504198389c0dc60eb70545803f4052200c7806384252004b10a903d681afc0c2a06cd0322818bc005204b103db81ecc0e9a074b03a381d4c0e8607ef0387838cc1c7e06e50371809b4034e025d014580a64054600ff007e826d41e6a09c1049f8038c018e00c5033a83834032e018d0402824740866096b001280fdc00160a3685a3c02c4015e0656805fc42a4002607b70014805b4080603ff054b807140e9a07ef0387802fc14de05eb019f8195c18b2106d0360417ae20de0666819fc1fbc1d6e03ff03a681d2c0e8e070f03ff82704067e05eb018882454068a034d0346828d604ba095282f5c1d2c0e9a07ef075b803fc01ca09c1047381d1c112e06b105e9809741fb20952819fc1ffc1fda05ea80e2c0bbc060206c8805fc42a40052001300b68100c07fe07ff03a981edc081a03f7071982a5c0e8e074303f781c3c017e06c9032b831640d8206c3001180cfa017f10a900148004c02da040301ff81ffc0ea607b7020680fdc1c660a9703a681d2c0e8e074303f781c3c0fe607f103fa807140cce064d06ed818dc13da06d5030f81bcc0df200230005831cc145a025d051a828bc02d20a37038280a2c01fe00fd00c6806541a3a0277005f834b4145606b9006f8319c0d2901c588548004c0f6e07530719800a402da040301ff82a5c0e9a074b03a381c3c0ffe05eb00e2820b410660f15008480a64168e0311048a80d3418860679033b8230e04da08c285a3c2d1c04ba0f19079842d1e1a8a06b1034682d1600460c8280e2c1ffc2152074b03a6805b407fe001303db800a408060a9703a9838cc0bd6040d0205812c40f5a074703878138c212e04c70261807140622091501a682b2c0d1a068f012e809b4051602990148803f4136a0f1500288031c21250acb839e81d34061501c5840380ffc0fde070f03fa81ffc1c8e01c5018c824520bd7070f03f981fc40fea0db30310818240cc2065f0515809b404ba028b078c80a640caa09c1063381942080707b703d981eb40e96074703a981d0c0fde070f03f981fc40ffe06e106ff834ec0c2606d7032d81af405de002301ff802c40805) (ReplayFast.packedGroup 3 0xc587128393c0522006f051e80be40512011d008f839240dea02690139803140cf600c30087c363c123500c58258835740fe6063303f88186c145a06e70368819240fea0e0b0402812f40866043705b7811bc1a160d21009a83a9c13e209f904f28277c1a2e09d904ea82744141a0a07006282932011b07ef03fa81d4c0a6602ff06f78008c0dde04b1079b81a440d8a0b4703a681d2c0e8e074303ff838ec16b6067b02608030c07ba02f90200810340ffa07fb00468042401160cdb006b83b1c0d69008d8362819ec0186002305a380144190606b507638043c011a0989066d410060016025d03a381d0c0fde03f701fa8301c04a6))
def a2 : List (Nat × Nat) := [(0,0x1fe0fd07c03381980c906002a013208703c81800b0035), (3,0x3681a80ce06602ec13c09c04381e40b805802700d4052019), (9,0x1fc0fd07c032413208703c81c00b0035), (18,0x3f41f00cf064830013208703c81c00b0035), (68,0x3fc1e20e10678324132060), (70,0x3fc1fa0f1074035019a0c906002a013208703c81c00c0058028812006a029), (87,0xe006703300c0051), (89,0x2000fd07883381920a904c821c0e0051), (90,0x6703300c2051), (95,0x8003f41e20e8068033c1920b0044021c0e0048), (98,0xff07e83e01e20ec07203801a00ce066832415009904382100f207403801a00c005802a813009004202080e006a030014809004402000a0030010005), (99,0x4a01fa0cd05802b415006802080f407003501800b0052008), (135,0x9603b015807c03901c00cc0640260108078030016809004400c), (157,0x10007e83381920a804c81800a2028), (182,0x16f8b7a59306d03381760a204e0138084022), (185,0x7f83f41f40f1074835419a0c905802880f8070), (203,0x1840b260da06702ec14409e04e0138084022), (226,0xfe06002040f2061), (297,0x35010807402e01600aa0510220090028005), (299,0xf806a033015008404001e40d005802600e006a030), (330,0x7e83e01aa0c9060026410e07903801800b0035), (383,0x8003f41c20d00668324132060), (415,0x1f00f106a033c1920c0054026410e08003f81e40d00580288104070035), (494,0xff07003001580a804c821c100079030015406a03001780a4040008), (757,0xfe07c035015008404001f80f206802c00e006a030), (1121,0x2f00f804001fc0f205802b8154070035), (1306,0xf805402000f206802c015407003501800a404c008), (1381,0x30015c07f03c81b80c205102080e005e026), (1442,0x128054010406e03501780a4010005), (1443,0xc005401e4072035)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb3048b80b8c12220b1e8012c116c0d220029037e808640a7e07ff074481ad40d8a00d7037a809dc01520c0903f9818cc0fe2061b0516800040d4606d104f781924100e03ff042281c3c0fea0e2f033d808d4164a0911016b806e4163e0bbf0221810fc10d6041d020f82454062a030f018b8009404bb0817012bc0f1412f1002583af80ee40a160025028b80adc05150235810c8035c05c602df017482ecc12ca073b03a5808ce11fa00768063c1a44043206c5037781b741a5207b5043380d5406b2082f053a819ec040e088d011d8030e0e7609128014c0ffc108a000103f781fcc0fe207ff0352837640df6045b04128022c0dfe0029033281c84016200c30828814f4118a03ab057b81bc4092a0497059581b7c02320467037b82be404da0233006380bc4207e0b41034981adc15fe0a73000a82bba018f06a50332804740e4200c7009a408ce0a7a07f303f8802ac016e0b41035b404d6185e0286808ec1d440f1a08d08063c1bc40d4a03bb00108009c0e36067d048c8258c14e209908061c1ffc108a03ff037d8116c005200b103f7837640cca072104128022c0dfe07f3031a81fc40c3a0a2d05e281c140da6064b000081c3c181a06c7005b80bc41e7e047b023a81bdc04da0287014880a5c0096004900108009c0cfa00c303788031c20e606b68063c0bac053207ef038781fd40ffe00db05c18259405aa091503cc80316062a00248061c1a9407860475037b820940ffe03070277835ac07260b19057c80e140d6e00db07d4402c61b060ebe8014c1bec104a045b03f783764000206a5040380ffc108a07f303f881ffc075a00290828814f407760af7041a8405407e20495024b81b7c16ee0467039780c0c15f20333041d820f4072e0511027680dac1da605e50207400a60ffe0e89035b821140df6045b04128022c0dfe026f000081a94075a063503f981fd40da6064b05e281c141a3a0a2b03f881874145a07ef06ec8201c07fe06c70604802a405e200db079f811ec08ea06f7000382bbc196a0323018a81fe40de20309018282be40ebe00290717819f40e5a002504908029c01610025814c80a84004a00fe8058c0ffc108a07ef03f88129408160bdb01ac8049c16da0337001fc291c02fd0029800081a940df6082501d681ffc08b6084501ff83a240d6e06c706048022c0dfe02f101378036c1e7e047b023a81bdc000e03230184832d40de20aef018a802a40fde0dd9036f800a40e5e011903908029c12420297051b800fc172100a782528023603e2040a8045c11dc0a6a04968014c1fbc1bb206df039781ffc1d1206b70363802a418120001035280eb40df60825022d81fcc0c6a07f1030e828b4178a070503698192c100e03ff042281fd405e2026f006d83cfc08f60475037b8001c15de0cb5019180c540ff206f101828300415f2030303af82ddc10520693000983aac12420299015082704004b0f3b0011c1dac0ede0d2c8009c104406b20867071a4001e01520773000a803fc0316029900bf82484024e08c68000c42a40ea60029000081eec0f5e07b5000381b9c002606d68003c00a4215200010119808d40f7207b503dd81d340e96074703a981d0c0fde07f501ff8001c003e00250058814ec004602ff054b8022a004b10a903a9800a4000207bb03da81d0c0e8e074b03a681ee4046a023300038007c07fe07af03f781c3c0fea0b47001182a5c004a033f02f58070c01170def083681bba004b0b470793841b418b10023836e8380c04ad001f83318196c0027045b04128002e0a720af48003c0ffc0fde07f503ff8128c1d120c8d07198234c081a045b037a837bc0dba06ef035a8002c07ee025d005383e041c361021037481b141e2606fc8000c00a42152074d03a381d4c0fde07f50009814cc00020823041c800940166000703d681ecc0cba06d70058812c409c2088b001181b8c04ba008b033a8007c1e560ef7017b80c0413660da906ba81abc077e03c1013b83ac418de0d8b03724022e004a10a9000381eb40fea074700148004c000208390299802cc0f66065d03a981b5c0962088b001181b8c04ba0f370345802c41046074d01de83c1c0d5e003104a980bdc06020e4c8011c14cc0dae0c3d024f812c40cba00b10779811ac1c4e0d5507578201405ee0ef7033a4001e215200290009814cc004a00b30000820e41046074d03a381d4c0e8607ef03fa804ec01620007025880bfc11160def0373837d400460c7503d480a440116008d037780974001602890733828f4023e0e49037a809dc1bf206b48046c14cc187a049f0258802c41de60e2706aa82014110e067b015f801be057a0cf68003c14cc0166013b0058820e41046074b03a381d4c0fde07f303f8837b4015e0cbf07018116c118a0495024b831241dae09cb084f8101416d2047d0843816dc000e0fb703d481b6c1ca606ad002b82e9a004b07f500148004c000208390779814cc2152074d03a381d4c0e8607ef03f981fc4100e04c505a98270c181e0ce505e7829bc096a04b1018182ea410360ea3001281eb40f660dfb06978352c01620f2b06bc826cc1b9d00258299820e4138604b105a9829bc098a0bcf060781fbc0fea09c906f78198c0dba067b0011831d400de0ec1084e81bba000300290009814cc2152074d03a581d1c0ea607ef0012802cc168e000103d681ecc0d7e065d036b80c04011a06e30061829bc1a920eb704ba819d401fa029104198031a018700250854800040f5a075303a381d2c005200130299802cc0f6606bf0180802340dc6025d036b812c41e6e068b032e81b340f6e0b4703a681d0c0e1e0e3b0719819d40dca001f0061826d41a92098b0768804240216029900f1807a40d5e005106c782dec062200330763836e2011b06d70258819740d7e0b4703ff8116407e60e2707a0820141a9206748000c42a40052001302998009401660b4703a681d2c0e8e075303a181fbc0fea013b0000812c4052a02ff0324837bc0da206e7036281bbc004607a903d5809740016008d024f829bc0189) (ReplayFast.packedGroup 2 0x7f303f8832b2018f07b5006b802a40ebe03b901cb80e1401420111014b8051404860965007f80a2c16060e83006481dac04a2018f04b4400960ffe0e8901ff81294108a002900f58102c08b606b5036281fd40fe207f3000081a8c075a0f7703488035c1eaa06f5013b802a418120e6f037781fbc1bde01f704bf8201c0dfa00c7001281d3c101a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa903f7837bc0dde011f03688186c0c660649040381b741a5207b504328219c06aa03590417829d40cf60207006383324028a0951021f81354047602450120826ea028b) (ReplayFast.packedGroup 0 0x63c1ad40d8a07f503f881fcc0d4603ad07bb81a4401ae))))
def a3 : List (Nat × Nat) := [(0,0x7e83e019209904381e40b0035), (3,0x7c03601ac0d006483181800a904402000f207602f01600ae04101f00dc060019), (5,0x7e83c41c20d80680334140060), (9,0x3a01b00d406803301920c605c02a414c088042015409a028), (15,0xfd07883401920a804c8180098028), (17,0x6ee2be82880b404202080e8044021), (18,0x3f81fa0f8078033c1920c0054826410e07903481800b0028), (20,0x3f41f00f0067832413208703c81c00c0058), (31,0x1ac08403b01780b0057023011004801600a0030010005), (55,0xfd05602a010207d03400f007002d0148090018008), (69,0x7f83f41c20d8068033c140060), (70,0xe806c03401920c604401e40d2029), (83,0xd8068032418c0a904401e40d2029), (88,0xf006c03401920c605402200f2069), (97,0xb882b80dc03e01800bc04c021), (98,0xddc57d0bc83581800a204c825c10e08003f81d80b005702a810808203e01d00e0060022), (99,0xff07e83e01e00e807003501a00cf066031818a0c005b02a413208804382000f207603881980c806002c00d0060028), (142,0x3f41c20c105c02d4062029), (154,0x7c02a010007903b01a00b003801800a4048008), (162,0x1fe0df06782e8138087), (281,0x2e012e07802b8100071037014007c03d01800bc05a00e), (282,0x17f078030015c08003f81c408203801b80c005e02d), (299,0x3f41b80cd05a828013a094), (302,0x3f41b80da06682e816a0a004f025012408a)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa906048201c07fe0845007f813140e960f7e835fc02a412420287037a81abe04f60f948345c18bc0d8a07ff074481ad4015202fd06048201c091a0485022381bd41242029901508197401fe074f0322813140dba06758717819ea0cbb0e29006b83d72098b07ff074481ad40dea02770362802a4075a07f3031981fc40c360a2d0368827bc0c9203ff042281fd4000e00ff04b28312c064a076b03b780304098a06ee8322c0a94075a06c503da80c640cf6082f0600823a41d9e07730766418be0d8a07ff074481ad4015202fd06048201c07fe06fd01378239c050e0b4d015281a440472033d041482a6404360f7081e2c00a4108a045b04128022c078a0615817680bf40d9103c584228116c104a008b0012800a4100e07ff079f80f141c5e007f0280c1e441b7d007f83ff83a2408ea04ad040382094078a0e2f0232811cc000207f303f881fd400fe06c9034c81aa40d86066f01d681854116a0685048b8261c067a0f77028082be41f7204a101dc817ac099a0d2b068181f24070604e701ca80c1c1a4e06c0830ac1c3c18b2072d000081a640d92047b04128116c07fe084503f781fcc0fe207ff007682c5c043202e90175822e419a20a8f014681d1c0f720a6d010280c8c14e2040f018480c141ff20af9051880ee4005605150270c2104072d04ad821182b240d71007f80008201c0ffe0e89023d807dc075a082501e2838bc08ca0475023c811cc08b603ff042281fcc0fe207f5027081ae40d66066d003f833b40d06082905a483ddc122e098701ad81cc409420501057c80cdc077205e505ea832d4064606b101c780e2c1a4e05eb025681ebc156a05e985c38340a095b07f505ab817a40a2a02a50256833141bbd05eb83f981fc411ca0b1282f4c201c0fea0aeb063082ad40a6505e583f881fcc15f203b90341820a419da0465023c8201c07fe084503fa83ecc050e074b03d781ee405320ab50207826641a560d030215840b200ff07ff0403820941c5e0e89033681acc0d56063f035c8116c07fe0845038780384189e021903a581cf40f7202d306128102c152e02e3016f80b9405d202eb05ea83b340d620101066880a3411460cc5012c8018c03fa0315003f82ca40fb6017e8270c0004100e07ff0744811ec03ee03ad041280f141c5e0475005480a1c053202eb015080a94096a04e102f2814860a42068e82f2c119408f2080701ff821140fe607f103fa80cf410520f7707df8245c130e04a10668808e415f20a6d010281ebc07720ab502dbc34ac0a67102d06814148601520287014c80bac054204e1015280a5c075a045b01ff821140ffe0695031d818940d0e060b006d83c6c11ce0b3f04b280b54000e076b03b7825cc134a00c1065a8228c0402068d018a83f5c1e7604f583f6825a209c300a901d681fcc0fe207f503ff8035c162e0965007f827b40c9a0637036a8187c0df200c9006081dac0ee60c730516832d411460705037981316062a0cb90696412d601520287015280bac0cfe0679006d83094164a04b480fbc1a9c0d2e026f006d802a411ce0c2505a6807da078b0475023d8116c0ffe0e89000081314181203c48262c2094100e07ef038781fc40d920c59035e81a640d5206c3039781ed4075a04bd033780c6405d202a5059282a3c116a032305bb81306060a0302825ec0eb404de0b1b047480cf41d9a0685005682d32078b0475023d8209408b607ff07448201c000207ef03f880afc075a03c5035c81ab40d6607b5013683ecc189e0bd5067681a0c06460c01041482d24060a0ad881e2c11d4078a0423813783592078b00a900008201c0ffe0e89023d80afc075a0825022d80a1c054a03c5021180c640dc200db047383094189e021b006381a2208470807023d80afc07fe084503f781fcc0fe207f502118127409420ed3020781ee4047209a50536811f40cfe0c4f025ac2bac04360faf07d6411f6105e03c3019982c74188e0af901b0820fc085b0d2b01cb4108e07fe084503f981fc40fea040b07bb823a40f7206690559819fa078b00a901d68312c060e04ef03b9826c41e36067f037080c660f6a0ae6815fc1a9c0d2e069d01378036c0f6a08b90627807de043606810063c0cf41f71002583ff83a240052080701ff82114000207ef038781fcc0fe207f50252825fc03ee01e500ef83d5403d6040b07378116c1bde06ef036281a8c0d6a06f5060480eb40152027707bb81a4401ae0025006380fd4057e08e9033d81cb405f2042d0211811bc04860403048a80d5c06b2030f018b80c641fae080b019b80974088a04cb0267834ac1a06038701ca80f14078e08170081836ec021600698536801a204bb07f303f88104c083a025c8201c1b14015207ef0764803040805046f840381fcc0fe207f50221810fc20360437020e8107c099e0bf301e2822b4102e09770187814841dc5042382168116c0d8a07ff074481ad418120691017c80fd401ae02770054800040d4603ad00148201c07fe0845038781fd40ebe03b90211810de0886043f020a81074083e04cf0217c34ac121d042d80008116c0d4607f303f881204085a0bf300a280c1408da02568216c111c08b606c503ff83a240d6a0c09034880be407ea00d7013b802a4000206a301d6800a4100e03ff042281c3c0ebe03b902008110408470735010e81ebc08060915018b8090c1fae038501ca813c405160ed1014980a940465024383d7808740e6a011100528090c0813023304b24100e0f5e06c503488035c015207f3031981fc40c360a2d0368819240fde07f5053a83b2412a2099d0064807f405260efd0145827c404a20ea68200c0ee40a0a044703fa81054083a041f04bb80cfe1b32051d062f834aa05f300a9012a8032c1da102bf822d81a440ffe0e89035a800040d4606c500148201c07fe084502178108c085a02bd010380afc05ef09a1022140afe0f6a00d7005480eb418120001038781ffc043a0951011d80d0c048a02a501218245412ca028b07eb80c5c078e0a7102f480e52057b067b014ac20bc1509) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8a28012c1ffc1d120029040380ffc108a000103f780094078a06c5035181ad4181202fd0054818bc01ba04c5022c8115c0dde06f5013b8248405320293015080a9401fe0965039d81d2c0ed6076f070e808e4134a067507bf810fc1c32068b80a783dca0ceb0a6d01e381bd40ffe0e89035a803740fe6063303f88186c145a06d104f78192407fe07ef038781fd4091a067500608018c1a5a015700c1829cc122a0a99053a801f600fa0690833ac1fbc0cf602bd019983004188e0801019e829d4028a06910322c0d8c00f904c5836281ffc1d1206b5031780374015203ad017e83024100e068b035f80a6401fe074f03b981914157606dd033a81b140ffe0e89035a80bf40d7e02a5015080a640c5e) (ReplayFast.packedGroup 0 0x1e2c035c006200ff004f81dcc14e6))))
def a4 : List (Nat × Nat) := [(18,0xfd07c03c019e0c906002a413208703c81800b0028), (52,0x12c07e83b415803c01800b404800c), (62,0x12e07002b80c003e01800a804c00e), (63,0x3f81fa0f807803841be0cf064830015209904382000f20710340160060028), (99,0x7f03b81be0c005b02bc15208e04381fc06e02e), (251,0x1fc0f8078037c1800b605a02a411c08704001e40e206802f0160082034), (289,0x137078030015c080038813c08203e01c00c005e02d), (302,0x3f419e0cd06583141740b50500278128087), (330,0x3f41d80b505682a411802c), (350,0x7e83b01c00b505482300c002c), (351,0x1fc0f006f83301800b605a02a411c08704001e40e206802f0104068030), (379,0x3fc1a00cf065031811c04e), (380,0xf806002000fa07902c015c0aa04101b80c005e02d), (396,0x5c01e008003881a009a02d), (415,0x4041fe0fd07c03c01dc0ec075037c1b80c906002f016a0a9051021c10007c), (482,0x28013607083241800b805b026411008404001d808203801b80c005e029), (512,0xff07e83e01e00df06783341960c906283001760b5054821c10007c), (513,0x1f00f007203801800ae054829c10e08003c81d80e206603201800b005502780dc06002d), (516,0x1700a004b81e00c005702000e206e028010407c03801800bc05a00e), (529,0xfe06b01e40ee037), (534,0x1fa0ea07302f01700b50590290144034), (535,0x1fa0f807803b01d40e607003701800bc05a828810007c), (539,0x3fc1fa0f807803801bc0d0067833418c0c506002f016a0a204702000f804e), (567,0x7f83f41f00f007203801bc0d0067833418c0c506002e816a09904382000f804e), (574,0x1fa0ec07303841be0d006782e016a0ad054828812408e045022006802c), (598,0xfe06b02d80f2077), (602,0xfe07c03c01c20df06b03241800b605602a414008804382000f207603881a00bc05802080dc06002c), (606,0xf807803601800b505682a4140099044021c10007f03c81c40d0058028010006e028), (608,0xcc05a82b0132095046822810800c), (624,0x7d83d01780bb05c02d4148034), (634,0x7b03501980c805a02100e806602200f007002400a), (640,0x6002b00e2031), (656,0xfe07c03c01c20d606783241800b505702a413208704001e40ec07103401780b004101b80c005c02d), (665,0xfd07a03b01d40e607203701780a204f027010e07c), (731,0xfd07603a81cc0e406e02f016a0a204f027010e07c), (754,0x7e83e01e00e607203841be0d806783341920c005b02d415209c046822010e08003f81e40ec071034016008203801b00c005c02d), (756,0xfa07b03d01d40e607203481640a2), (757,0x1f60df05d82c015e0a604e023810e02e), (778,0xfe06002040f2071), (791,0x3f81f00f0070033c1920c0054826410e07903881a00c0058), (802,0x25c0bb05702b415603e01800bc04c00e), (814,0x770380152087030010407e037), (837,0xab035819e09904b821c0ec06f02f01600ae04f), (855,0xde06b832413208703c81dc0ac037), (863,0x2f00f8070037819209904382000f20680300160082037)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7014380a94052202eb014c8201c0fde070f03ff803c401b608e7078d82c5c1e42096504b781d1409ae01350025801941706066b048a8209c06220b0e8012c201c000207ff074480094104603b1041a8063c0d4603bb02398236c0dfa06e3015c81bd408ae031307a980d04206902b9801480094031e0001035180eec106a082301d8811cc11b606fd063f80bcc0ffe0e890551842440dc60521035a809bc0fde07f506f782114100e080f039880ffc0fe607f1015c802ac015a0917054881bbc07a6033d07bb82a4c06b6067b019b81e2c0dd606fb068f808e40e460117020382914001b000d019141bee100e080f03f781fcc0fe207af03da8110c0dba0987055c41bae09ae0217021f40f4e0dfa069103c28086407a608b90374c06d4155103d3837e81a44043207af03da82c340db902b9801480094031e0001035180eec106a082301d8811cc11b606fd063f80bcc0ffe0e890551842440dc60521035a809bc0fe6063303f88186c145a06d104f781924100e03ff042281fd4050e02eb014b80a9412220443021f821dc04360c2505c280b5c19a201b7015c829b40dd20a9901e480f4c09a20fd7069581e841a5a075b040b82144109205148374c1bf40436026f014380a4c0d2204d905a68245c0e7a0ac28371c1ffc1d12018f035a80094000206a301dd820d4104603b102398236c0dfa026f063f80bcc15461091001480ffc108a06e3037482adc157604890348802b404320c248374c20740d6a06fd01378424407760807037a806e4091e081504268211c07ca033d03728309405a600ab017480bac15260cd10146819ec14da02050373c29c40a2906e5826b8085c16e106e3840e81bf40fe607f103fa8129403da0f5507bb81bd407ca01b90317c2054091d0473801280004031e06a301dd81ffc1d1206b504228201c10460835040780ec4005203ff03f981fc405fa07910054811cc0a6e03f101ea80f2c0d22062f036681afc054a06d703d781ed4088606dd04c38104c11d506d7870e83644087d06cd829b80eec106a080701ff821140fde04a504bf807b40b920967021480fd40856042104568145c0bf204428317c2114100e0835040780ffc0fde048500a281bd4130e0801013b81b740cf605c9014381796054a031882e4c129412fe01eb077f8234c1ef5047383ff83a240d6a00a903c880bf40fe6063303f88186c145a06d104f781924108a08070411820d4101e03ff03fa81bf404de00db023981484050e0299017580a9415d60443021f8086c04720c2505c280b5c0e9607b503dc825c40dba07990825810840cf60e49006481bd40a6701b70696414860ffe0e89035a81bf404de083501d88201c07fe084503f781fcc0fe207f50252825fc03da0f5500f583bfc11a6035704b383ddc0dea0867053a81a441da608e105868244405be099c8239c1ffc1d1206b5037e809bc01520791017e811cc050e02eb015282bac0a220ab7024482c5c0d210511837e81ffc1d1206b5040381bd403720b25066581a4409ae033d0817411ce0ffe0e89035a81bf401b600a903c880bf40fde07f506f782114100e0823041a8203c0e6203b101ff81fcc0fe204a504bf807b41eaa01eb077f83ddc11a60357037a80cdc0d2206ef03fc829d403720b17010c8047c05be02e1003a832740e72032b0184828c2031f07ff04228201c004a0823041a8203c0e6203b10744800a407fe000103f781fcc0fe2045b029e822fc202a008b057b81254092e0b2b017e8117c08ce0479025682be40606094d04b18264c1076083d00298063c0d4e0697034e81a04015203c583da82d32031f03b1019980e5c0a22012502e48311a024b03b1041181fbc0ffe0a93047483f1c0b4e0ecc8078c1a9c0d420b2503404014e094a01eb0205400960ffe0e8900148201c07fe0845000081fbc004a01ed03c7803c40d8a06a3035a818bc05fa00b701d68037400a606bf014c80a84054a00ff03a781d2c0ee60e1d011c83dfc1576043f037a83864029e027707b94014e01e206c503ff83a240d6a00290012807b40c5e00dd005b80bf40fe6063303f88186c145a07ef03fa837bc0e420001035181b4413de064903c781c3c091a04810245812140dea0277049080a64053e0291015080a9401fe096503a781d2c0ed6076f03b980f1c134a0a6d0092811640dde018f00108030400a60d2d01a18055c06f7091501aec0c540305018f8377812140dea048b024081a8c075a07f3031981fc40c360a2d04f781fbc0fea0def03248201c0cf602bd071780ccc10020c47036e805141926011905f48063c02ae01f78184805ba024b06f501d681fcc0c6607f1030d828b413de064903fa8312c064a0323037780c54060a018300ab8324a01e30029001281e3c03da07ff07448201c07fe0845000081fd408b608250045807dc0d920699035480bb404de00ab079f80a1c08f60473023c811d405d602a1015281b0c162e0aeb045a81a1416ee033d054c82c3c156a031502688135c02fe0d2b011c8309405b20cd1009281ed401e202b905368103c081606bd01bd8217c08ca0987075d814ca03ef0845022d8209401160029001281e3c03da07ff07448201c07fe0001017e802dc1e7e047b023a807dc095a0287014c80d740d720fb3044b81d2c0f6a07b9041482d24138206ad02078102c1d7a090504c38217c0bca066c81aec07b405fa00b703ff83a2408ea04ad014380a94052e02eb014c80004100e047b00fb80eb408f20825022d81e3c07fe084503f781fcc0fe207f501e280d74063204c5023281484067a082907df8261c04720cd1057c81ebc0f720a6d010280ee40bd60ab5075e819d61a5605148290c1ffc1d1204ad017e81482098b02fd037081a241e42021b019e812d610520b0e81aec0bf40ffe0e89023a812b4050e02a500008201c08f601f7041282114096a082f071782c7406ba0f1b07de81b8408fb07b5011c40d760666082f01d68201c108a07f303f881fd40ffe074b03b98269411460a6d03fc811f4093a035c81e2c1ffc0789) (ReplayFast.packedGroup 2 0x8bd018a81fe41fae0cf1004f81d5c0fda02b905878209c05e60135003281f3c019a0671053140bce0cb2003906e08193a057302870150819440d1e06870305804d4030607cf05bf4063e0ffe084501ff802c40e1e06a7032981a640d4202ed005b809b4050e029100c781a5c06220915061480d340e4e004a80c7c1a9c0d42026d017681a640ca6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f3818680e9c084600a9014380a94052e02eb014c830340002070f03ff8036c11ce0f1b058b83c8412ca02d504b7825cc0e8a076b03b781dcc0436021101e380aec0f32) (ReplayFast.packedGroup 0 0x473837080d7c0f6a03790203c135c0471))))
def a5 : List (Nat × Nat) := [(6,0xd805c028013208802a806002a005), (18,0x3f41f00f0067832415209904381e40c0058), (41,0xd8068032418c0a904401e40e2069), (120,0x2fc0fe06b02d015c080038817806e034), (146,0x6c03501a00c906082d415a0a904c821c082028), (199,0x3f81f00f006c035819e0c906002d015009e04c821c0f207102f0160068030), (251,0x2a80d405a826412a05c02c01540a4044), (348,0xf806b02b815008003d81e40ec07203681a80d006602f016007403801800b804401e00e0058024008), (377,0x7f03f41f00f007083581920c005c82d415009e04c823810e08003f81e40e206802f0160082037), (430,0x2ac0d604c825c10e07602f01600ae052), (445,0x2ac0d6067832414c099044021c0ec05e02c015c0a4006), (482,0x7c03c010007f03c81d80e206802c013407002f), (489,0xfe07803981c00de068033c18c0ae04702000ec07103401800ae03e), (515,0x2e00f0077833c15e08003881a00a0030), (569,0x17007f03c019e0cc05d82c015e0ad053023810007e03881a006002e), (574,0xb803c010007103701a009a030), (602,0x7f03b81800b605782a414c09e04701fc06e02e), (610,0xbf03f81980c005b02a413c08e04381e40e205e026010406e02e), (648,0x5f81fc0e006f835819e0c9054826410e080038818009c041), (665,0x1bb8afa0a203f817c0b405702100e804401c), (740,0x6803301920c606082e015208804201e40e2069), (754,0x5e41e008003881a009a02d), (791,0x3f81c00df06b02ec13c05e), (826,0x1fa0fa07603a81cc0dc05e02d414407c), (870,0x7f83f41bc0cf06483041700b5054823411008703c81c40d2041), (875,0x2e00ff07803781a00cf0630238100071034014006002f), (882,0xdb068033c18c0af04701fc0e206f), (883,0xfd07d03b01b80bc05a81f00f2075), (884,0xfe07803981bc0d0067831815c08e03f81b80be057), (885,0xde068033c18c0af04701fc0e206f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65481bec21140ffe031108348169c1851019d83ff8211407fe0025022d802c4050e02a50175800a40f2207f1002b8208c0a7a049703f98125408ce0af9023d8117c16560af7045f8201c0002008700ce81ab40d7207b5018c82d340472066d03418086c06cf0831054640676054a02eb03c8811ec108a03ff0058814f4100e07f102398036c1e420b11016a82df40436044100ce80d9c10aa04ed0686817cc0bda0cb7042e8102a06cf03ff042281fbc0fe20ed30207810440bda0f1d025340676054a02eb034e803c40632082b0546819aa010f08230329819540cce065b01d582c440632065103278264c12c500578012800a4100e03ff042281fbc0e1e07f303f881fd40ffe0c0d00438038c0c920def0319827bc0c3606d1033181b140e420d1d00f6802dc05fa0a2b03e381ad406220c67048a81a44069a095300258042405220081011e80a1c0fca0057036b81d2c0e7a07af03da81ee401fa043f036e830a4152e02c5026a8115c0dde0cd1003c81bd404b20a6d03ef8018c04e60da6802bc021c000200e30351800a4004a0c0d036281f1c0d6a031101d38198c016e02fd00f681fbc0fea0def039081c3c0ffe091501a68012c05220287027e82a0c0fe607f1024082fcc010e00e3001480094181a06c503e381ad40cc600b7017e807b40fde07f506f781c840e1e07ff018882454069a004b014880a1c09fa0109000081a8c074e005703a581ed401fe00fd036e83c34078e03a501bf8051402630305008bc11b412f1005780438038c0d8a00250331802dc005202fd00f6830340fde07f506f781c840f8e06b5038781ffc0622091501a68012c05220287024281bd404e6044702408254c0fca023d00988015c000206a3053881fc40c6607f303688192413de0d1d051580ffc0c360c67034880e9c100e084506c8825cc046e0441053680b040f9a08e301318045c08b207db01be80f0c1b32019d036e8369c08da036703fdc2c2c0289019d839081cbc0232042700ce811c4060a0cc901958009c167507db8536812040fde07f506f78201c108a0b6303ed80c640dba09870212805140772090e83edc29b40cf60da701e18241410020d9903e7c067408e1011781d380c44016e0721042281ffc1852032d01928045c061207730674805f602fa001c83e3c0bf40cc600b700f681fbc0fea0def03908201c07fe0845038781ffc07be06bf014880a84054a004b053c82e0c0d220915082f8134c062a06f5021f809dc0f5e0f7f011c81eae029e017e81efc198c016e07ef03fa837bc0e42080703f981fc40ffe048102428111c0dea0921013b80a44026a004b053c8008417060691033d8209c06f2035f05f98051410020ef88071c211408b6082500454021e004a0c0d001480ffc0fde070f03f981fc40fea07ff030a8021c0c920def0319827bc0c3606d1033181b140dfa0721068e807b4016e0a2b007181ad406220c67048a81a44069a0219002580424047a09c103a5808e201c7063303f981fd40da2064904f783474145606c50331802dc03da07ef06f781c840dfa061b030a8201c07fe070f03f881ffc04de08e70143804d4169a02910152800840d22004b011c819ec18ce0b83010d8209c1edd0087801481854108a045b041283cfc0002002900128303408b6047b023c811d4031e07ff042280ffc0162082500438038c0cae06a9036481b0c074e0aa1005e82b1c052206fa8071c021c0002002900128303408b6047b023c811d4031e07ff042280ffc01620825038781fcc0fe203af00718235c095a031101d382a84122a0c2905db81dcc068a07b9018282be406fe03a501ef803fc02120245037d808e40cce0757810c81942075f03af005b802e4154206548071c021c0002002900128303408b6047b023c811d4031e07ff042280ffc01620825014380a4401c60375833380bce0df606b88071c1ffc108a03ff00128116c01620287015280a840522029900438000400520c0d023d811e408ea018f041281c3c01a20ac1037d818a40d56060f035980bcc06ea082703368038c061a0307035881d4c0e8e074b03dc804d4009609c102058103c00420fd9042f8129c0f8e0abe83a9c2b0408ea047b038781ffc189e023904b7825cc0f520211010081d5c122900e3885280094181a045b041281ffc108a03ff0058800040052047b023c811d4031e028701488021c01a206fb015280bcc053203750413819b4063206ad02328202c158207f5050d81c0c13a60a110307818a40542070f03f981fc40ea6074703a5804d401fe00fd00108038c078e00c9059a825e416290753818c81ab408ea06b3030781aac0c520ac1023d81c3c0ffe0c4f011c825bc12e60c6103a98084404020e27048a81ac40eaf031500c18056414c20acd0449800dc1d390375822d820940df60479023d8201c0fe607f103ff80dd4189e023903ab8086c061a0305057c8388c0f5307ff03fc83f6415aa08a281bac201c07fe084503a381d2c0f72004b04e0803fc0816040f07ec8039410be037502688129a0eaf0c4f011c8086c1f62075383ff81fe41fb20ad5045e41bee0e1e07ff018880e9c154209150371c1c940a43034d002540bce050e029903418225c189d00d183ff8211407fe00b1032a80c441faa07b906144021e08ea047903ff8211407fe0025022d802c4104a0c0d00148201c0fde070f02118021c0cae0c590364802ac175a0721014880a94132a0135002581a1400420b83033782454104e0905018882c3c0d7a021b023e4021e08ea04230000800a4004a0c0d022d811ec08f2018f03ff8211407fe00b104128201c0e1e07f303f8802a4050e0299017580a5c054a0473006d8239c1e360b17079080bcc12ca02d504b781d140ede0773010880c8c078e02bb03cc82a8411460305018a81fe41fae0af906788027c0eae07ed01c280214010e00d1001c8033400ca01348239c11d4084600a9014380a9405220807042281fbc0fe607f103338376c0e420a79009a8012c0d2a002105c1819fc104e0b1d0482811cc15f1) (ReplayFast.packedGroup 2 0xab0333819840cb60651032782c9405d203188043c12b4078a0087014341f7e104607f303f882c8a078b06ad035c80f140d050087815280bac08ce045f029e803c407560b4106698021c0be6068903edc0c640cd105f3814880bac132a0b1703908376a033b045b002b8208c0a7a0b2b03ff8211407fe0025005880df4095a019d02f6c02dc0152))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x94d023382be408f60b2b03ff80ffc004a00b1057b800a4000207ef00ce82d940fbe04ad004380ecc19a603ef06de80f34078a06ad035c81a0c0f6a07fd810c822e2078b) (ReplayFast.packedGroup 0 0x8784228208c0a7a0495022f8125c08f2))))
def a6 : List (Nat × Nat) := [(43,0x3f41f00f0067832418009904381e40c0058), (67,0xfe07e83e01e00e106c033c1920c104c824811408704001e40c0058), (104,0xf8078036019e0c9054026410e07f03c81d80e205801c00d8060028), (113,0x3fc1fa0e10678324132060), (139,0x1fa0cd05e028013a094), (152,0x3f419a0bc05a828013a099), (190,0x23007702c015c08e0380100064028008), (377,0x9403f81b00cf06482d41500a004c821c0fc06801c00d8060029), (435,0x3b81820bb05782b411c02e), (442,0x4a01fc0d8067832416a0a8050026410e07e03400e006c030), (446,0x7c03c01b00cf064830416e0a804c821c0d0041), (471,0x36016a0a8050026411008703c8104072036), (482,0x1fc0f006b033015c0ac05402000f20710340178072037), (495,0xff07c03801be0cf06482a013208704001e40d006002c010406e030), (569,0x7f03e01e00e106f833c1920a8050022010e08003f01e40e206802c010406e030), (656,0x2500b7054029c10e06801c00c0052008), (758,0xb605401e4082039), (761,0x17907f02a010808003c81c40d005e01c00dc05e029), (881,0x2500b7054029c10e06801c00c0052019), (893,0x2500d8067832416e0b5054028013208703400e0060029), (937,0x5c02ac12807f03c01c20df06783241700a804c821c10007f03b01c40d005802b81540a004202080e006c03001680a402400a), (939,0x15c0a803f81c40de028), (980,0x2500e106482e01500a704c821c0d003801b00c005c029), (981,0x2ac0d606781d80de05e02c015c09e016), (995,0x7f83e01e00e0067832415009904381e40e206002c010406e030), (999,0x7003741b40d406602700aa04d), (1005,0x17007802b815808003881a009a02e), (1007,0x10006d03041780b704e026410e040), (1021,0x7f83f41e80df06782e016e0b5052027010e034), (1022,0x7f03c010007f03b01c40d005e02800f806002f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f5025280fa4114a06b7035c81eec03da0f5507bb81acc0d0609cd007080864172d03e9825281ffc1d12002503bb83024038a007f029f8201c07fe0845000081c3c0fe607f103fa802a405a207bb0029825fc03da0f5500f58116408460375035381be40de603ad047483ddc0cfe0695006b80be4174201d7014c80724192a0bb90145806ac18e2094500c8829c4087e08e1043b81b8409b20bbf020f821ac1eda0c5c81bac108c0f7600a903bb80714100e07f303f881fd401b60f1905d98075c05c60c3b04c080724192a0d010350806bc03620bd104a280b0c0322025f01d68110c043606db07bb8104c083e02d7062e832dc061e081f01f480cc205a300a903bb83024038a03ff03878192c0da606ff01378036c1e320ba103e58062c03ae02e3061d8034408b20457037881bdc04a201a7066582734127e02d503e8804ac02ba00f583f082b74030900d1837f8201c07fe084503ff8102c025609cd00e481bdc03620bd1018983d4c10d60ad2803fc009407fe0845000081ffc08b60825003f8303401620547006881a6401ea06a88068c0004004a007f06068151c104a045b03ff80344051300b701d78194a01a3002503bb8000400fe07ff042280ffc08b600b106068151c06e6028903dd8071405a200d081b9c209408b6084503ff81a9c01ea06b88168c1c3c0ffe0f5f0136809c405fa04ad03478063e06220345048a4034600020025003f830340a8e07ff042280ffc08b600b1041280714050e0291006880dd40d4d00d1800080094051207bb03ff8211407fe045b003f802c4038a028701528269414da0c0d03bb80a6401fa02c9011c82e840546029102a382094100e07f303f881fd41ebe00d1057580394059a02d1010d8333415be043f05b881104128a0493023c8063c0df60c5d04bb81a0c09d6087b0286834ac1086034701b94151e0ffe084501ff8116c0162028903dd82094038a080703f781c3c0a8e0657062c81a640d9207210055809bc050e0b4d009a80a44054a0685001081bec00960fcf011c819bc1706047902a5c086c0a93082705874151e0ffe084501ff8116c0162082500e28201c0fde0777005483c6c08e605430211809ec0a8b027707ca4150e0eee00a9078d8376c0cce072103dd80714050e0135014c80a44054a002105d0830c400960239033f8356c0d2a0b8300b1c135c1b89007f801280004051207bb04128116c038a080701ff821140ffe0e8900298058c114a06a9034b81ae41812077701e6802dc0172007f065a8228c157606b1018a812b40d6601a7062781a0c0dd6023901528093c049a028d0666812f602ba018281e6c1aa41f760f5f07da80a1a02c707ff042280ffc0002002501448116c00a60e8903dd82094038a080703f781c3c079a0c59034c81b24075a026f024b8150c01560bd5003f812f4196a08a3019182aec1f9e066f036080c540ff20309036180ba4054a024f012681cb4034e0ac505888060c02ba08b500b18073406b60745019b829120a8706c901378201c108a028705a680a940d0a0fcf011c80cf40a83021b07dc4125e0f16078f025e819ba079b07ff042280ffc08b6005307448071418120777005483c6c05da0da504a580a1c19f602fd823a83e5205db00a903dd80714053202a505d0808e41ab600d707e480aae09ae06948144c209408b601c501ff821140ffe06a5036381bfc181200570332802c4016e0f85035b803d6062203a705508021e0b820c28802bc1b1c18120825022d80ffc108a07ff074480eb40d6e00a9006d809bc1f0a0ba102528062c0816012702e082bbc15760315037b800a6034e017e8012c201c07fe0845000081fbc0e1e07f303f881fd40ffe002900128015c10460087029b8038c1bde0663035181c8403da03bb01d5803d419b208db064d80fbc0d6a0831034880f6c0156067b04ca800c400420291005180204133a0143061b8027c05120a730538824541c8e0853042c8133c0676092f021f8332411c90143813d809dc20ca06f4807ac015c00020087007181a8c075603bb0014800940cc601ed03f781fd41bde072104118411c0a6e07f303f880bf40f8e00b701e681ad41e0e031101e780df40cf60ee3022b800840dea01350024809e4047a0a83018c81b7402620b9f00a2814b2010f00570411800940052080701ff83a34108a000102aa81fbc0e1e07f303f881fd4191e07ff0043818cc0c360663035181bf4145a03bb01d58156c0ab203cd00a18155c0d6a0311065381514122a069101a580d3404320497005e8151c15220a950195815b40dde056f037a80c24060a026d007a806e40dd100f582c08150c0dfa0691010c815ec0a96055302af80bb40b16066300f6815e40f1e0def039081b4413de064902c4815340aee057d02c1815c40aea0839061682b8c14e2058702bf820a40e86074b039e81ebc0f6a07b902b48159c0dba05630825815440cf60021055e8152405ba0081011e828f405a609b705748338c19a2016500b18047c01ea00f30031801740ae6056b02b081574149a054f069681f040556056502c281502105306fd010c8198c0f1e0ab3045c808f410510839837e8198c05d602910169820a6157a00f505c5819ea092f070f03ff80c44122a034d01768198c0f1e01ed03f781fd41bde072104228012c0522023d014382acc04da07b9037a8115c185101438331802ac028503cd81768198c0f1e01ed03f781fd41bde0721041181c3c0ffe00b700a181ad40622037d048a8115c069a02f5837a806760096026d04aa4050e05da066303c7807b40fde07f506f781c84100e03ff042281fcc0fe2026f0143804d4052202a50010830c40096067b034882e0c1062104b077c820040dba07b5011c8086c0dca0ada8043c015c10460025001480ffc108a000103f781fcc0fe207ff022d814f4117e0af7005881254092e045f0233811e4129a0087017680bd405fa06a703338376c0de606e105b281f7c0756072103da81a540d720cd306188347c0cfe014305a74021e0fe207f3002b8116c010d) (ReplayFast.packedGroup 2 0x8a08286c1ffc1d1206b703dd81ae407fe050d07c381acc1fb60c4f018980d041f19050d83ff83a240d6e07bb035c81ddc100e01a704e68313c049e0ced0341808e415d604d7083540bb60ffe0e8903bb83024038a00a907c281bfc05da07bb06d28252c050e0ab7067d81a541f060f9481f4c1ffc1d12002503bb801fc038a0845000081fcc0fe2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39f008480144004e002101cb80f0c0cf902ed801281ddc1812007f00e281ffc1d1203e9017681adc0d7207bb01e6802e40a1a026d0138812b41f0e0f9502a3c2acc0362) (ReplayFast.packedGroup 0 0xfa618f2072105d0829c4069a))))
def a7 : List (Nat × Nat) := [(18,0x1fa0f8078033c19209904381e40c0058), (20,0x15606b01fc0ec06102c015c08c016), (43,0x7c03c01c20cf064830016a0a904c821c10007f03c81c00c2058), (63,0x7f03f41f00f0070833c1920c004c821c0f2058), (67,0x7c03c01c20d8068033c1920b7054026412c08804381a00c2019), (104,0xb003f81f00f007403801b00cf06482d813208704001e40ec07003481840b0020), (122,0x2ac0d606301ec0ec07203781980c805e02c015c0a404e0240108044006), (161,0x1fe0e0067832413208703c81dc0c0037), (177,0x6782f815e0ad05302380de02e), (199,0x67832416e0af04c822010e006), (206,0xf805402000fe07903401600ae03801800a404c008), (324,0x3601500a004c822010e07902080e406c034), (341,0x1fc0ef06781f80de02e), (360,0x1fc0f807803a01c00cf064830016c09904381e40e00690308160082037), (374,0xfe07e83e01e00cf064830015209904381e40b0041), (378,0x3e01c00d605402000fe07903401800b003801800a404c008), (382,0x7b03841ae0cf064826410e056), (441,0x1fc0f8078038419e0c9054026410e07e034018406c034), (442,0x4001fc0fd07c03a01c00d6068033c18c0c506002d815209904381fc0f2071030816009004101b80d0060028), (486,0x1f00f0064830016c0a904c821c10007f03c81c40d005802800e006c020), (500,0xfd07c03c01c00d906a033c1800b805b82d4150096044021c0f207503801840b004101f00e006e03401800a400c005), (587,0x7c03c01b00c005a82a4140099044021c10007f03c81c40d0058028010006e031), (606,0x2ac0d603b01d40bc05d02c015c0aa016), (646,0x1fc0f8078038019e0c9054826410e08003c81d80d006102080d8060018), (672,0xfe06f830016c0af054829811c07f03881bc06e02e), (673,0xfe07c03c019e0c0054023810807903b01c40d006102c010406e030), (674,0xf606f035c19209904381e40ee037), (675,0x7803801be08003f81c40d006102c014005e020), (676,0x7f03b81800b605782b414c09e04701fc06e02e), (677,0xfe06002d815e0ad053027811c07f03881bc06e02e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ad03ff8312c15760325037880c5401d3015d00c04015e00fe002501ff82114000207ef038781fcc0fe207ff022d8209408ee053507f58126408c6046504a28117c08ce0057060981b1c18b20699036081af40f76072f008c80ca406260311018781b0c0d52081705cf809dc077200e906068195c016207210055804d4050e071b014f80a741232092500a4c2a1c14e200f585368146a01d30001002b81a640fe207f3022d82114104a007f029a811dc0932045f023381fbc07fe0feb019480c3c102e03b9018881aa4062606c3013b82e7c0ff204630360811940d7a070f062c804640e5e0025036381eec1826094503ff803a4075a032301848246414e20255028d829b4027a029d01248315c063200ab0600819ba00af045b04228209400fe0535023b8126408ce002504a28118c0fde03ff07f58201c000207f303f881ffc1812030103bb8015c0162014903dd803d40aa6028901438155c06520313018880c3c0d66106705cf809e4073a052c82abc209408b6084503f781fcc0ffe069706bf80c441852059505da4154e0f760301022d82114104a0535023b8126408ce07ef01ff83fac000207f303f8802a41e3e09210143809ec05fa06a102a980ca6104a045b03ff8228c039b030d0194405260ffe084501ff8116c016200250412814d408ee049904a28119408c607ef07f5800040d4a0dd9024181bc40dbe011900a481adc074e0aa080a4c1fbc1bb206650390802dc0dbe072f03bb80c0402920921071580a1a029306df033280a44053a02a30524830c4028201cd03498052418150057801281ddc06020c09022d82114104a007f029a811dc09320467022f8251408ca046303f780ffc1fd60807000081fcc0fe207f503ff83a2401d20057007a8155c114a06ad034b81ac415760325035981fe4061e0d27040b82e7c0772055902ae809e404d2053102968132c099e083b069580e5c09ce03350681415760d6206ad03dd81ddc0602084503ff80a1c051a0ae3005b829c418020013028d819b409420ca302adc248c10e20c7082acc1eec0bc601a706008328c0cd9055783dd80c0408b608450412814d408ee0499023381fbc07fe0feb000081fcc0fe207ff005483c7c12420287013d80bf40d4203ad01928154e061e0b9f06da80e760a620f0f0176c0914183900f583dd80a8c054a0f7f00e64015e0002045b041281fbc00fe03ff07f5821140a6a0477024c8118c08ca00e903ff83a24004a030106048119c0fe607f1035281adc00ae03ad055d80c940dee030f05d18353c173e0f0d077381a4a01d303ff042281fbc0ffe04a500298029c0d4a06f1036f80eb41d960012803fc00940002070f03ff8071400fe00f50363831640d3206c903dd803a4181a065700f681c8405da06a9018880e9c122a034501a681a141566024b011e8012c157a004d005e819bc004e071b045580f0c0d82039d013f809b41cb206c3035e82aec0a9f080d048e40e760d520311034c81ffc074e08ab036081b1c0f760345034282acc049a0241012780864069a0f51053880e5c073a053f04c0807240d8601b107ca414fe0d0a06a90308818ac0e1e07ff03a781cec0eda0771055d82ba400ea06c303cd8069c1df6089500e5810c6193204bc8176c1c3c18b20657039081b1c03da07bb036480714100e084503f7809bc01560bad014880a9400960fcf011c82bac170604308074c009401ea06c703dd81b2400020699003f807140ffe0e8901d681aa404de02ed07c9802ac01d2019f00e480b9c049e053f058b81e2c0a870685033780cf41635053f836481ffc1d1206a9013781b1c0f7601c504038211406f60685019e83f3c04720aeb0218c086c20c1019f83648201c07fe084500d3806c417a206c307ca8115c06260f608074c1ffc1d120025007a81b1c0f76007f036481aa400020699017683e4c17aa00ab013780eb40c22062b00e2814fc100e03ff042281fcc0fe207f503a781d240eda0771055d81b0c034e037b045a81a14101e0917019e82a641eee0c01018a80c3c09420b0f010d81334047208b9068180ba4054a024f0126803a405b2028d00e58060c056e07bf02848251402ba0a5d04bb8067c0862092281bdc03b40ff902ed836481ffc1d1206a9013780eb40d8e07bb030881aec0c56064100e280ffc108a070f03f981fc40fea04a50029807b403ca01df07aa811641eee08e9036181b040d0a066f06de8069c01da0219059280b7c05ca02e70174826041df60c2b039d81db40ee20b8900fe801d412d2034300ac80dea01eb007f001280714100e03ff0422800040fde070f03ff830240eee02ed007a8150c0a9e07bb02a98199c1bb606b9005b81c840622091501a280d340d2a055580258073c047a102482a9c07140eee054302a781eec100e03ff042281fbc0e1e07f303f881fd40ffe0551005b802ec01720db30310818240ca60655051580c4418ce091504558194414ee034b032f8038404320ab306d78093c03920c9500d880644161a065a82a8c1eec0eee0c0907ef83fc4202608cc82a7c30240fde070f03ff837640dfe06b7033280c44016e0721048a80d14069a069302a6c3ffc0095054383bb83024038a080703f781ffc01520f85037f8199c1bb607bb02a181c840846027b013b80c4c1ea60f95001a8350405a30d470025403d605da002503bb801fc038a03ff042281fbc0e1e07f303f881fd40ffe0d8307308395c016208d3071981c1c0e1202d1007a81eec03da0db3032a8199c0cc20a2b04c08319c05ce065101f4c038404320888807ac1fbc1cae070d03858360c0eee01c5038781bfc0d6e0665037881bdc06220c79005b8078c03d2026d00d380d140d2600e104e08062c03ae02990171830ec127e028b06738222402ba0251007a40b4605da0d830422839841c66002503bb8302400fe00a9016881eec03da0667033082ecc03ae09808168c02a4108a07ff01768398407fe0d830469802c40fde0e57001281ddc1812007f000081c3c0d4a06ff01688199401b60f19018880e9c07d1) (ReplayFast.packedGroup 2 0x7bd0221810fc10ee04d50267834ac002a080d0002809ec04ee029f87ca81bda000b0005014540056021a072d03fa81fc40fe60f7703f782eac06ae0337053a828bc00f60763079c40016075a07f303ff800140dee0313055d83e54124e032d0279816ec109e04490683400160fde0dd9014f80054174e05bf00c080014000605bb022781bc2053f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x64b0252801fc100e03ff042281fd4014e0411020582f6c11d20f770093804ac025a067d034981cb401ae0d3505d08041c031601d7014c8271c192a01c904af81ccc128a) (ReplayFast.packedGroup 0 0x161bb2))))
def a8 : List (Nat × Nat) := [(2,0x1bb8afa0fd07c03c01c00d806783241800b805a82a4132092045022010e08404001e40e0069030816008404101c00dc060020), (43,0x3f41f00f0070833c1920c004c821c0f2058), (63,0x3f81fa0f8078033c1920c004c821c0f2058), (116,0x2ac0d603b01d40ba05802b815408c016), (122,0x4001fa0fa07a02f00f806d), (164,0x5302000fd07d03841ba0bc05a81f00f2075028013408800c), (207,0x7f03e019e0c906002d813208703b01840be040), (230,0x6c02e416a0a004c8258110018), (335,0x7b03c01bc0c904c821c0e0056), (360,0x1c00a804001a00c205e02c01400700300148098040008), (374,0x14107f83bc19e08003881a00a0030), (404,0x1c20c905a826412c018), (445,0x7f03c010007f03b01c40d005e02800dc06002f), (500,0x2fc0fe04001fc0f2071030815c08202f), (536,0xab04581ac0b704c81d80ea05e02e81600ae05501b0078030006), (671,0x1600ab04b81c00c906002e015c09904382000fe07603a81b80c205802a81400800360180098042018), (673,0x1800b805a82a411008702000b8058028), (678,0xc005402000fe06802080e006002f0148098040008), (679,0x3f419a0bc056829014202c), (680,0xf807803801920c0054026410e08003f81e40e20680308160082038), (682,0xfe07803801a00c6054023810007e03881a00c205802800e006002f0148098040008), (685,0x7803b41c80d0067833018c0ac04701840be057)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9840182c12013307ff042280ffc000a0053022c83d5403be01e500f6825fc004a02fb03dd812941d120057000081fbc0e1e07f303f881fd418120777004c822940d2e06b1031f818a40d56060f035983ddc11d20a2d0341819b401f20c9500eb8076c03b2024f0748804c407ee00190141805a402e2015700ac83aa411260705039681c4400120a4b003681ccc0202001b8060834b200330c9500ee80a8c03b601d7034181acc0c1e06ab0314818fc0d62077703f781c3c174200fd074080324089201570496805c404fa0251076f8230414e6001b000c404c61da603fd0356403e6013207ff07448001403da00010452812940d2e08e9033681fd40fe207f307bb81a0c108a0f5503598183c0d560629031f80ffc00a604590358800940eee0c0900ef8079412fe02fb03dd8015c00fe08070387806340326019100ca81ab407ee018100eb80a8c03a6024f0748811240506006d0080804c4078e046f040f8208420360437040b8111c0801006d80e88076c01f20e810069825ac12d2072d00ac805ac0e3607110036801c600e20a4a8098c1eec0eee018100e98075c1812080701ff821140fea010101e3804c408de0437029ac111c028a040182008110208df0735010e8253c08c70063003b4112617420e810069825a404d201f5812880a2a0303080701ff821140fea095f05dc806f2013310a7001281ddc181207ff042280ffc000a0053022c807ac1eaa01df00f2807b405f607bb025283a2400ae007f03f781c3c0fe607f103fa802a40302080d040f820840642035505cf83ddc013208e900fa80cdc192a01d701518077415120bb305d081e4c01ae00d906f4836741d0e068f050b819a40c4a0687013b82844133200c90145824dc04a20a2b051481cb4126209690533826ac0ec201a100ab80ac4030a0a5300a38048a013307ff01ff82114000a097f0029811640fde01ed00c080c84094a080d01aa8219c1da600a9001281ddc181201eb07aa8077c03ca02fb03dd8015c00fe0807000081fcc0fe2069f03508042c04ee01d7014c80a2c192a0d59004c82d6404be01910745819aa030310a70054800940eee0c0903ff8211407fe000500298116403d60f5500ef8079403da097f017d81eec094a0e89002b801fc100e000103f781c3c0fe607f103fa80604075a08e907bb807d4192a01d701518076403ba024f054482e84078e0793006b803641bd20d9d03478285c0d1a0669031281a1c04ee0a1104cc8032405160251022480fdc0262046f021b83a3c08c608928237c0fdc075a0777060481eec100e03ff042281fbc0fe607f103ff8122c088e0145049b8100414560441051483a3c08c70969049683b7c08bf03090001832aa08930ed3034480ff607fa0b0280fac1fd40fe207f30002807b4094a03ad07bb81ffc11d200a9001281ddc1812084501ff8014c08b20f5500ef8079412fe02fb03dd83a2400fe080704a2807d403ae02a3012782a24174203c703c981d94059600d7006c837a41b3a068f0346819a40c4a0687013b8063403220a2d069680a2c0d1207050538809441d520d9900fe83a3c083e0a7b011d407d60fea07f103f98001403da04a501d683ddc0ffe08e90054800940eee0c09042280ffc00a6045900f583d5403be01e504bf80bec0f760e89002b801fc100e01c904af81ef403ea027701358378c1abe0f790323818c40c3206ed006b8064c0322019505d08373c021a02450224407d6004a0777002b800140f7602fb00e481ef400fe095f03fa81fc40fe601ed025280eb41eee07ff0474802a41812084501ff8014c08b201eb07aa8077c03ca097f0403807d41ef20647031881b3c0c3206ed033c8035c0326019100ca82e840db6010d012280a64051602510224c07e4037b043701dc806f203f307bb010e83a3c1d4901f5801281ddc00ae000503dd80bec039207bd003f8257c128a07f503f881fcc03da04a501d683ddc0ffe08e9005483024108a03ff00298116403be01e504bf8201c0fde0bb90731806a4099604d50267834ac03ea019300c88065403f2010d012280a640476028b053680944121e03b900de81a2401ae044880dec0ffc108a01bc8224c23a41da60643031681b2c0c260689033980cd403fa035904b480ace14ea0c3e80fcc02a40eee0a8905d080f1c01ae04370344407d601520c09017d81eec07fe08450346819dc01ae0ba10122808ec14da020501038243c0db203b900dec0fd408dd0181860481eec100e069f00858075c192a0191034e838bc07ea009903354042e015202fb078782e8401ae0a33034040266032a019300c681a8404ee069b031e8189c0c1a00a903bb8302405f607bb01ff821140e1e07f504c082ee403920e6300d48132c09a604d502678340c0d0208ad03e48035c1742010d00c5809140532023b0145807f402ba0a6704d5825a4024602b303af8030400b2018105288026400f5000583ff83a2400ae007f00128201c07fe0845000081fcc0fe207f503528192c0c6a0bc5030e81b1c0d6e03ad051681c14181208a703bb802a4000a0459022b81bc40dee027701ce82e8403ae0299014580954037a0c9500e483bec0216019100ca806a418e2081f041081b7c08260c9280dec1bdc0d8e077700eb82ff40da607ef06ec81294100e03ff042281fd40ffe012b03d9810340dbe011f01fa806f4127e048d021b80ee408dd01bd83a381d0c0f96018b03f781c3c037a015d00b380614145e07d300918010c03f201f48085c1b1c181200a901ce82e8403ae010b064a40e7618d20f0d006b823d40d25010b836381ddc114e0c0905e281c140fe6061d03f8818d4145a06d303f7837640c9604a50403821140fea018d00c8806540dbe0e2f033e81cb4002a010b00868075c03920e6300d48134c09aa0d2d03498034c018200590036801ec0086012d819b8041e06860358800ac02a40eee0a8905d0803041b3d0005836381ffc1d1206b70054800940eee0057045383024178a070503f9818740fe206350516800040d4a03ad036981fbc0009) (ReplayFast.packedGroup 2 0x8e903fa81fc40fe60f7706de80bec0f7607ef020080a2c04a20167021b80904148a012d003a410de0e5a08e906de83a4404760ea904b4829b40e0a005904fd801dc1b760a3f0405833520803070f03ff80a4c054202a5003a801dc1d220343002c8245412d203150580406f6100e03ff042281fd4037903fd835d819040902048b07a3404c6060a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21d0396809dc03be01e5017d81eec0fde07ff014580a4c054202a5003c83a4404760ea90030805641cea040180c180c241955012d8012806540322018d039681ffc075a) (ReplayFast.packedGroup 0 0x155e00b605538120801e200c3))))
def a9 : List (Nat × Nat) := [(2,0xfd07c03c019e0c906002a413208703c81c00d2058), (10,0x37715f42800c005102000f206102d010808203701800b404401c), (12,0xf807003581a80c005b02b813208704001e40d406903301900c205c02c014008804101c00d806002d), (13,0x1bb8afa0a202d010808203d016808803c01c), (48,0x38183e01e00e006b03341920b805a82b814009904381e40e807103481840bc05802b815409e03801b80c005e02d013006001c005), (54,0xb0835016c0ae05601d00d406603201680b005702a814008804202080fc07203001780b404402000e0048014006), (56,0x16102800fc06002f0158080018008), (76,0xfd07c03c019e0c906002a413208703c81a40b0041), (124,0x7e837019a0b5050027412801c), (131,0x7402e01520a4044021c050027), (133,0x2800ff06783001680a904381e40e206102080dc068030), (150,0xd8a0fd07c03c01d00d606783341920b5054826410e07903b01c40dc06603201780ba05802b815408804201f00e005e02d014008803c0120070028010005), (152,0x7e837019a0b5050027413201c), (192,0x16007f83f41f00f0070033c19a0c9062830016a09904382000f806102c015c0a0020), (222,0xff07e83e01e00e006f033c19a0c9062830016a09904382000f804e), (250,0x17807c02000f207603981600aa038), (252,0x2e012e07802b810007203881980c806102f816809e04201f00c005e02d011007002400a), (345,0x4b815c0a905382100dc03e01d80c005e02d), (462,0xff078033c152087038010407e037), (510,0x15f41fe0df067830014409c0308168080021), (512,0x5581ac0b805a828013208804201d80bc05802b8148030015), (539,0x6c50b803f41e00e806783341700b505702a411008404001c80e206e03301900b4050026011008403e01780b405002200f00700280120070028010005), (548,0x1780a003e01800b605702000f206a03301900c205a02c015c0aa04202080e006002f011007002400a), (559,0x1700b5050026411008402a805c02a005), (561,0x25c0ae03701b407c03d01800bc05a00e), (567,0x9703c01c00ae04001c40c205802b813c07c03d01800bc05a020), (666,0x7f83f41f00f006f834019e0cd064831818a0c005a82a413808e04382000f804e), (681,0xb882b80dc03001780a804c00e), (683,0x17105701b80d603001780b404c00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x307054b8389c0b7a080901914039e0eb600e6808dc1ffc1d120451030781aac0c52063f053680eb4100e03ff042281c3c0fe607f103fa81ab4063201ff0101819b4105e03c301998311c150a073104008052c0282011900898046c166a040d0207828ac093a04a1022c834740e0a033f021f811140426046d843e8289a067f048100a2811c406c2033e80a5c201c07fe084503f981fc40296043f05b88110409160145020d82e7c107e033f06e38143c072d045181d681ac408b203070277826c40cda03190227c24f40d59013180008009400fe07ff07448302400ae0005002d8211407fe0807045381ddc0132010b01d681eec0fe607f50098805540d660f87022b80c4c1ea6048507ca8249c1eae0341027d80a941ed200b9027980a34157608ab040481ac40322015d035680e761a0e095d06dd8132c02c304b7068140556108a03ff040383024114e0777002d802640f7600a9078782e8401ae0a330347812141f2a0f69027d83dfc119901318012825140002007f03ff83a241812005700028016c108a03ff04038229c0eee0099008581eec0fde07f303f881fd41fce0921031f818a40d56060f0516804c4031a019300c8806540d5a009305038283413a209d5050e8346413c209e700e880584048a039d00ed8093c046e0e1d011c825cc18c2020102198269c0e6204150209827dc13f609e903828278c1a360a1f04eb81c04141e0a090515828a4067e043f00aa8084c14960ea9038881c54086f025101f9c056402d5033f83fa805140772033f047740e760c7e07f505068274413aa06ab03bb8201c03920bb900d48406c13ee09e904f18346c143e09d703808283c1416081301878207c1dc60a21078680d66018201008122c1eec0ffe0e89040380ffc108a070f03f981fc4030200f90127838741b220ced0341824541f96030f01f08051412ba081680b0c0eb408b2030702778058407e60a970228816f40c02060306258406c17e60d0901dc831f203a3066d00d0c20bc09720cc68098c2514075a07bb03ff83a24108a07f5035881164060e04ef022781134136203f301fc819b40d5a031900cc8093c047e0e6302658133c12460d0304878220c078e0947019b82cc20217010b034b402660f7601d70122801ae0392095f07bf4016e114e0c0903ff83a240d6e00a9074a80e740dee0ba10242800ee197a0f948002c1ffc1d120057003f8009407fe0845000081c3c0fe607f103fa81294000a07bb017d8014c12fe01ed07aa8116401320c59034c81b040d520ff9036180eb411d20f77033781a141b7a072d002d80abc00d6075b03b88002411aa01c704be8074c049e00f9010e834c408de003b047f403e6100e03ff0422804c200d70025003f8015c000a07bb017d81ffc108a03ff0029811640132097f038783fe41eaa06c3002d807b40002069901d68129411d2066f03fa81fc40fe60f7706de80abc07ea01a100f28077c03d60641062c81aec0d820e890354809dc0d0a016f0308818ac145a006b00e38093c1d220ea90382804b413aa09d105068281c01cf08210182811b401f1006b8012801fc00ae000503dd80bec0ffe084501ff8014c08b2009904bf81c3c1ff20f5503618016c03da0001034c80eb4094a08e9033781fd40fe207f307bb836f4055e03f500d08079403be01eb0320831640d7606c1074481aa404ee068500b781cb40c22062b039d81db4086e0255021e8072c03a201d3012783a4412d200e7002c8306c00ee0343011780d64066e006a821ec1234034a01bc821bc1db40e76070f062c819bc0e5a0dbd034283fe40d820611035d818ac0c8207bb021b8076c03a201d30127805a41d22071b04b48039c00b20901003b410de0eea074f038783fe4055e07f3030881fc40c560a2d036081eec100e03ff042281fd40ffe01cb073981234034a0c71026a8406c037a041d01028024c04760f49012580c3c02d20401818480caa034306c103fa81f2404a2015900b88076c03960f670739405be0e5a02fb03dd81fbc0e1e01a1077d8055c03b601dd0127805bc02e20edf00c283a440612071100018094414e6032b053381d3c1a6201228157c1eec0d7a0207058180764049201cb011d813541ce5005b83878026418b207ff0002807b40002069901d68129411d2066f039681fd40fe207f307bb836f40d0a06110315828b4108a0f55036180ffc12fe0ff90029811640d82064100ef80794004a02fb03dd8015c00fe080704a2806340326019100ca81af400b6018100ed8093c1d22009305038283413a209d5009681c141d52025100ac805ac0e220d310098c14d40379012d835d8190413d60f4500474024e104201308047c1aec13d609e904f18345413b20d1304f08279c13f60815059e8324200b707ff01ff82114000a097f004c8009400a604590360806440d7a03f500ca8064c031a094500f6800040d3203ad0252823a40fea07f103f983ddc1b7a0685033783a240d520f550361809dc0c22062b051681c3c1ff206bb062c8190403be01e5017d81eec00ae007f03a781d140e76076d03ba806fc02620a0705068274413aa09d906898278413ce03fd00de80874025a0283002d802540126008f00768039c14be05590048c1f240f8a015900c1829540a0e02ae802dc08740ffe03ad0252823a40fea07f103f983ddc1b7a009101208093400ea0077004b8016400b60a7f00c140246043a07ff01d68129411d207f503f881fcc1eee0dbd03f783a4404760a6d0048825a4086e005900af805d400ed0091810e804c4075a07f303f8828b40fde07f503ff8056402ea0075003b801641a5a0a5f004881c1202eb017500c38100402d5009183e480eb4094a03ff042281c3c0fe607f103ff80d0c01220097048a82d540306030f040582954173e043504bb80abc087a0415028f8157619ea0a268096c0874004a019500c681ffc03da03ad0252823a40fea07f103f983ddc1b7a02770516821141eaa01df00f280bec0f76012d0073800ec1a5a07050030809440ab3096902abc155c1d1d) (ReplayFast.packedGroup 2 0x845020a8105c06c2040d01588279c0e4609e10525834640e660a1d05f54141e19da0683024ec0f841f9502b1812782acc042a0ea904d581c1405620cc304fd40e0e04d20251014640d860772049d0250834ac1a06092f03e480e0c0a3a04e68033c0ee414da07f5041780ccc00ce080501b6803f406c2083f005b80e5c122e0d2a819fc1ffc08b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3ff042281c3c0fea0481024581214028a0d2705cf8019c0a0e021504498143c1b2204408287c07440e5a075f024581204091a024f011b8080415ca06ab031f825cc0472) (ReplayFast.packedGroup 0 0x19e040207f3030781fc40c520a2d04e781aac0c7e0973011c83874100e))))
def a10 : List (Nat × Nat) := [(2,0x7e83e01e00cf064830015209904381e40d2058), (29,0x14107f83781ae0c904c821c10007903401600ac038), (45,0x7f83e01e00e006783241800a904c821c0f207003401840b0041), (51,0xb805842800ff07e83c01be0d406783341920c406002e016c0b5054827011008704001e40e407103681a00b805702a814008203601a00c005a020), (53,0x1700b003fc1e00e0068033c18c08e04001c40d006102c0140060020), (71,0x3771884b7857d060016808001c), (72,0x17a07f83f41ac07e03e01d80e807302f01680b005702a80e8064016), (73,0x3f41b80cd05a827413201c), (76,0x5041fe0f0070034019e0c604702000e20680308160060020), (115,0xfd06682d413a099), (124,0x1fe0fd07c03c01c00cf066832418a0c005a82a413809904382000f804e), (133,0x2800ff067830016c0b4054821c0f20710308104068030), (141,0x2e014c07f83f41f00f0077038019e0cc064830016a0a904c821c10007103781b40d406802e014006c034), (150,0x3771884afa0c0051016808001c), (152,0xfd07c03c019e0c906002a413208703c81740b0041), (165,0xff07e83e01e00ee076038019e0cc06483001780b805a82ac1520a404e021c10007c0378170096034), (170,0xff07c03c01c00cf064830015209904381e40d006102c0158082037), (176,0x3f41e40ed075039819a0a2), (183,0xf007003581a80c605c02d413208804381e40ec07103301900c205c02d81600ae055024011008403001780b4044005), (186,0x25e0d606a02e016a0a004c822010807603a01780b005702a8148088018), (208,0x1fa0cd05a82b415202c), (232,0x3f419a0b605a82a406c02c), (290,0xff07e83e01e00e006783341920c506002d415209c04c821c10007c03881a00c205802b80d8060020), (343,0x1fe0f0070033c1980c9060021c10007103081700b0057022010006002d), (344,0x1b142c20fa078036810007c03901c40de06a03401900bc05c02b81540a004a02100e805e022), (415,0x3f41d80d5066832418c0b805a82640aa04c), (428,0x140060020008203e01d80c005a020), (432,0x3fc1fa0fa07803a81d20df06903241760b505602a414407c), (449,0x17807c02000f207303401600ae055), (462,0xff07e83c81cc0de06a034c1a00cf066831814409204702300a404c), (505,0x15406a01d00e605802b8154088014), (512,0x5c02d414009904b0220030015), (539,0x15406a01e40e605802b8154088014), (542,0x1fe0fd07c03c01c00cf066832418a0c005a826410e08003e01840be057), (551,0x1fa0f406c03541920b604a0150098036), (552,0x2e00fd078032416c0b50548264100071034015006c034), (566,0x38183981c80cb05581a80cc064), (590,0x7f83b81760af054829810e02e), (643,0x7f83b81760b6054821c06c02e), (683,0xf005702000e206e035814009e03001780b404c00e), (686,0x1c0c1ec0ee07503a01c80c605301a80cc064)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f3033281bdc0de200b700f1807a40e42011f0077803e401ce03f501b081cf40f5a101b0693813cc127e01db00e7805540d6e031101d3831e4069a0051001381c6c02d20925053881fec037904f3840381fd4091a0c71021f821dc09a604d502678340c1a560693045681f24073a06b70235c348c082f0381027340e76016e00d700188373206c3000100028016c108a03ff0012801fc00ae0c0d03f78395c0ffe0d830730839bc081a0665071981bdc03c601e90077803e401ce070903f981fd40e1a070b05e281c141a3a0a2b03788047c0e4200b70383802c40eee08a7040381c3c0fe20c9500eb8073c174200fd078680f1c02aa06b7018880e9c18f20c6701a681a4c00a20027001081c6c0e32067d048e8242c1a62080d05388406c1dc60b0b040b4055600020005002d8015c114e0c0d0332802dc004a077700eb803f4078e007f05d083c34039e02a301ff81ffc108a0d830730810340fde0e570737838cc0dee01e300f4803bc01f203f503788047c0162080703f981fc404ee00d7061681a4c14e2025502698055405620333825c820140426090f077c8118417e502b1833281c840fde067d03968008415da0a3b0157c0c24072102138413826ba02ab0721038781ffc0642031b048a833cc0042067d00a6c20141df100f983788047c0e4200b703bb8229c100e07ef038781b7c1da607b30397813b410ce0863064a8292c03ae02a300ec82e8401fa013d00a080f1c059207dd00a68243c01f206b701d382c2c1992014505a1811c201f30767038681c2c0e0e0277006b830b404a20a6a8077c00140cca00b703ff8360c1cc20e6f0378821141c6606f700008016c07fe040d03f78395c004a0777002b8229c181a007f040381fcc0fe207f504a2806340326019100ca81b7c01ce009500eb80a6417fa01bd02458111c028a0b9f022080ee4082a041f04bb8243c0a3a04f1069580a2c19ea027701a581ada012b070903f981fd40e1a070b05e281c141a3a0a2b038381fc4145a0777038782e8401fa079306d04016e0d4a01ed032940016000207ff002d81b1c0d3203ad000281e140f16078f02a1400160002005b034c80eb4004a06c703dd8304c000a07ff07448015c00fe080701ff821140fe607f5004a81b0c08ae0ab7018983d4c090a0f95049381a14068204f3027d81b5c054a024f014380a3417aa0abb045581d3c101206c100e38064402ba039d035e402560fe6005b030881fc40c560a2d001281b1c0f7607ff074481aa40002069906098001400ae007f040380ffc108a07ef038781fd404ee0095007c80a940492024f057080a34038e01cb053881d3c0e82073b07398069418e204d303428052c0d820ae300aa8039c20360f49018783b8c122a00ef053a836c202ab06c1034c80eb40d8e07bb038783164182606bd008c80504055e013d020c819bc14da03c30199836641992047080a5c1164189500f9804a81ffc1d12005b0354809dc0002069901d6800940d8e07bb06098001400ae007f040380ffc108a0237070e808e412e60a6d07398072c054601d900ee82b84051a0a71016081f34029600e7009880e0c02aa0813040a814140772051b06cc8084c08d6036d007c81b5c087e08b5034280cf407c20e7e807cc039c02aa0815009881fcc090a05230693803e414660684807cc1c3c18b206c7011b829b401ce0155019f81cb40a0a0815040981d7c02620973011c838740fe6061103f8818ac145a09cf035d81904100e03ff042281fd40ffe0d91007c81104082a041701b080ac4081a09e706318278414960d1303998276417d5036d841780ccc100a036d0287c20fc072d033f833780ace105e03330122c201412f5021383f9818440fe2062b051681aec0c8207f503ff81d3c15760be3050781c0413ae09db068a8278c13d209eb04fb81c1402ae0ea900d4c1f5c03090155836383874100e03ff042281fcc0fe20145036b825740d0a0817018782a62026306c10235804c20297069901d681c3c18b206c7035e80c640e5e066f01e180ccc188e09b106648052c060e0e3700a0402560ffe0e89002d81aa404ee0001034c80eb40fe6061103f8818ac145a0025036381eec0d76064106098001400ae007f040380ffc0fde070f03fa8251402aa02a5012780904047e024d062b82b84051a00ab053880b0c042600e70098806340322019500ae83a2c140e066f05068274413aa0095074d80724177204d3026a806a42036068504fb827a413c60d1504ed8275c0e020a0f05058204c061e081f077182614122a00ef0159406fe14ea007a804ac1fcc0c2207f10315828b40d8e07bb03ff83a240d52080701ff821140fde07f503a781cec037e03fd055d8060c14e60097004a82a640d0a0db106d7810fa04270945034c80eb40d8e07bb060981ffc0d7a0191036081164060e08ab062581134136207f903a78203407f2066f01ad83a6c066e04cb05988248c040303c7048740556004a094503ff83a2400b606a9013b800040d3203ad03f9818440fe2062b051681b1c0f76064106098001400ae007f040381fd4046e0e1d011c825cc1ce6011b035e8039c0262018d00ca8281c141a09d104ea804b40e0a015507f383a6c051a038300ee81f3402ba0ea9010981f5c1d42018480aac304c0d8e07bb070e839cc12e60239011b81ffc1d1206a9013b81fcc0c2207f10315828b4100e03ff042281fd40e9e077501fe838bc157606d7021f819bc0d0a014f01098080415320ea9018a809441e950131836081164060e0906808dc1a64075a06c700c880c640d82066f01838019e09de09b0802dc00140ffe0e89002b801fc004a084506048229c00b607bb009883254049e006700aa81acc1eae0f868033c0014004a007f002b8016c0f7608a70604804c4192a024f011b829b412e60239070e807640546000103ff83a24108a03ff040381ddc0132010b01d681c3c0fe607f1049081144023601d1018c82b9401ce0245019f80e0c00ce06d704ae833b40a0e0d73048a4019e1812024f011b8019c03a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47100a28242c10920283013e8094418e2044305d082304028e00df064c8268a02ab064f033081ddc0e1e07f10054809dc17660a89078782e8405160793006b809440ca20a6302698319c06be00cd028181d6c01f301450601403be00020005002d80ffc0ffe084506c183984081a0e6f0719802c40fde0e57002b8229c181a007f00128201c0e1e) (ReplayFast.packedGroup 1 0x14784338218c192a01d7015180764027a0b0300a0807ec0406064f01e18311c121e0155032a80c44074e0c79063382f5c19920b0b032880c24063e))))
def a11 : List (Nat × Nat) := [(2,0x3f41f00f006783241800a904c821c0f2058), (45,0x1e00b405401e40d2034), (51,0x7e83541700b505682a4128034), (74,0x1400780318180099044021c10007903801840b404101c00c0038005), (119,0xfd07c03c019e0c9060026410e07903801a40b0041), (124,0x1fe0fd07b03b819e0be05d027010e07e), (141,0x17007e83c01800a904c82000d006102e8134080034), (152,0x7e83341920c005a82640a8040), (163,0xad00ff07e83e01e80f207803981ca0e006c83581a80d0067833018c0c506002d4150099047022811008704001e40e206903301900c205c02c015c0aa050026811008404101a00c00500220100030014006), (165,0x3541920b50548280132018), (166,0x33c19a0c905782b4140088), (212,0x15606b01d80de06702f01600ae052), (223,0x25c0ae054829c10806e01f00c005e02a), (256,0x7e83e01e80f007603801b80c005a82000f803d), (265,0x3b817c0bb05782b411c02e), (290,0x3b019a0bb05802b414802c), (343,0x7a02f01700b50520264068015), (344,0x5841e80f007202f01700b505602a01320870380110068005), (345,0x3b019a0bb05a82b415202c), (409,0x1fa0f807a03c01dc0e006783341920c005f02f015e0ad04c824811c08a04402000f802e), (415,0x7603341800bb05a82a408002c), (438,0x1e80ec06682f01760b805a82b4152034), (462,0x30015c079037018408203701800bc05200e), (523,0x7d03d81e80f306902dc16a072), (565,0x3fc1f40f407983a81c80d205b82d4144072), (647,0x7a02f01760b805a82ac148034)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a70430800b20303048b0536800040e1e07f303f881fd40ffe0653032a80e9c01ce031100a282e7c122a03b9054180d2c09fa051d069580a340582051a8069c01fc108a03ff040380014181a0057045380094028e07bb002e8037c049e06d70245838741b220b710697808e4042a02370536825cc039e01d9015181ddc0132000103f781c3c0fe607ff00c0802dc174200fd014380a14158200d3003980b240fca07cd00258013c0e7e07210393801941bfe0e1f06f080c441852045906a28064404be0d99023881d6c019a0d9705314060600ae08a7003f80094028e07bb002e80014181a00df012783874108a03ff04038364408820b71011c80854046e0a6d036b825cc03b202a3004d81ddc0132000103f781c3c0fea07ff031c837dc0cb20653032d819540632072f0101807fc062203a70327824540786034b00c0802e41156065f00c8804640282041b06958366407f30471013ec208404d703050195406060eee0ba1007e80a1c050a00d303f2813f414c60a83006681d6c028900df804d8211407fe08070012801fc00ae0777000283034114e005d00a3802640f7600010387832540392095f04a281ef40dae02a5011e8091c04d603f90073809f4016e1013078782e8401fa0f7d014380a1412920ac100698037c0eca02cb01e38366404ea04b701b18133c094e017b031881b3c0c32096a80bdc072407fe084503f781ffc02f6018102088103408b20e150097805941a89036384af8201c07fe084503fa83a6c06c606b2813ec211407fe080703dd81b5c0482077703f781c3c0fe607f103fa81ffc1b6606390310818240caa0a2b051680c44074e0c67048a829dc04fa00b904558197c032a0a0700fd804041b5e043f026a836c400f6073303cb8338204fb063903bb803f404fa0765050340fe60002002500028303400ae08a7002e8211407fe0807003f81ddc028e0099004d81eec192a01c903de8257c0dae023d01358091c054a094503f781c3c0ffe019b005b82e8401fa0f7d01438252401a600df03b280b2c078e027506ff806441bca0d450731805ec08b2030702678113407f603f902538400c08150275838381c240e420a590024800840199019b83f981fc40fea07ff031c818840c12065b032a828b40322019b018880e9c0cbe04590183822ac065a00b90410809f4140d026b83bb81c3c0ffe060d0313818f40ca6069b034b802dc06220ba1007e8245401a600df03b280d340a06096a804dc211407fe08070012801fc00ae0777000283034114e005d00a3802640f76070f005483c7c1e1e0ba1027980a8c039e024f049080a1c050a0237070e825cc04f6026b013a8026c0f9a0c030242819840d9e0ddd0281c1c84009504f3800283034004a084501ff8201c00fe005703bb8229c00ba0147004c802a4174200d7078783c7c0f7601c904af83df41efe02a5049080a1c0d1e027b06e1410f601520777045381a0409a602c5015182484050e06a101f0c09ec20c902c583dd807241d360f7d03504051e00ba002503bb8015c114e00050606801fc100e03ff000081fbc0e1e07f303f881fd40ffe06a50325837640c6a0bc50369818740cca0705005b81c841a3a0a2b00a381b7c01ce03e1035b80c44074e0c67048a81a4c0696034d00258254c02120291053882e8401fa09c1014383c34078e02c5027e82a0c074a014501c08300c09960d03025b8243c08c20bf3071040f860fde0dd9033281c84016e08a7040380ffc108a00d903d68064c0d2604d307ba810fc0dee0145013b80f84026a021301b0c00840cf901bd80ca83baa032700b706188035c02e3010905d04051e0c6a07f303fa81b4c0c960bc5038283474145607ef06ec819940e4200b7030e81fc4145a0777045380ffc0e1e07ff03d981cbc01b206b701888319c122a069301a68012c021201cf049a82e8401fa0c9503998034c01df0765069e403660fde0dd9033281c84016e077704538201c108a0e93053c8012c0d260b8302698417c0dee092101518398a00bb002503bb8015c114e00050606801fc100e03ff0422800040fde070f03f981fc40fea07ff06c1839841cae00b10719839bc081a0707038481c2c145a005b007781eec03da0db3032f819841456011f00a38039c03260c9500ed8074c01b20655018880e9c18f20c67053b80d2c0ca2005d012a825f402e20309038b81c440006000900ab80cac20860a4b05038207c20360733040b81d7c19c1005d81fa822b40ca2065501d380c440fea005d02658111c1a060d2300de80e04133a0f0d01d2401760ca2065501fa8039c181a080701ff821140fea0361010e81cd4133a007907868038406c6014501dc80dfc02a2089d002e8193a06c70445060180cce082a0d2280a8c0dfc06c6089c806cc009400ae00ef03dd8064c192a02a300eb80004000a005b03ff8211407fe007f00588360c1cc20e33073781034028e00e703f78395c03da065f008f8198403be01e503bb8229c181a080703f981fc401520277054483c3c1742028b01e38035c14e20251012a81944087a04d301998075c01520ba1006c8035c0eee08a705448198404ee01dd032f81eec0fe6070703f881c24145a070d03858201c0e1e07f5032781cb401920a0700aa8055c125a0185038d81c4412620a4b00a8829aa0327000100028016c0ffe084501ff8009400fe005700588360c1cc20e3307378103401de0147007381fbc1cae070903f981fd403da0db30515819840cbe07bb038381fc4145a070b03bb8229c181a070f04598063403260a0700c08075c03a60155032a80c4418f20c67053b8194403f6099d00de8111c06c101fb8069807ea06c303a7018880fd401ce080701ff821140fea01bd022080514082a031f869182a0a04fb077705d0803f40f2601fb806f8338202ab0777005482a2417420793006c83382028f07ef072b807b40cbe011f038481fcc0fea0db305158198403be01e503dd8016c0e1a070b038381ddc114e0c0d040381c3c0fe2065b0769806440e5e08570429813b4028d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f002b81ddc000a0c0d045380174028e009903dd800040e1e07f303f881ffc01be02a300e78093c046e0e1d011c825cc1b2206d70536808541a5e0b7102208122c01a6041500c0802dc174200fd014380a1415820073016481f940f9a004b002781c840e4e006506ca83784152e0c4d018883514122a025f01a583664084e041d010481034041a) (ReplayFast.packedGroup 1 0x7fe0c16096a806fc18340c4e0a5a8069c1c3c0fe607f103fa836cc0c42060903288195400e70a2b0633400b60136084501ff8201c004a))))
def a12 : List (Nat × Nat) := [(22,0x7e83e01e00cf064830013208703c816008202f), (46,0x7e83e01e00cf064830013208703c81a40b0041), (57,0x164818c0b7057826412408a0440048014006), (77,0x7e83e01e00cf064830013208703c8160082037), (105,0x6302a013208804380d805c028), (108,0x1fe0f8078038019e0c9054026410e07903801a00c2058028010406e030), (111,0x4fc16805a01d00d003c01c), (119,0x1bb8afa0a2030817409a04201e80e804401e), (163,0x7e83e01e00cf064830013208703c81c00b0041), (168,0x7d02f81780bb05b82d415a02b), (170,0xb4e14006002a014408003c81840b404101b80c0050022), (184,0x9483000f206102080f8070030), (189,0xb005201fe0fd07c03c01d00e006783341920c005a82a013208704001f00ee07503401840ba05802b8140040004), (192,0x5e01fe0fd07c03a81be0cf066832415009904382000f206d034016006c028), (201,0x300150079034018408203701800bc052008), (205,0x2800cc064830016a0a804c821c10007903081740b404101b00c005e028), (222,0xddc57d05101840ba05502100e804401e), (253,0x5a705402880b404101f80bc050022), (255,0x2b80b404201d00b804401e00e004800c004), (309,0x5c02d414009d04c8258110018), (314,0x4a01780a803e01a00b403d01d00e00680300148078038005), (318,0x2e016a09d04c8258110018), (354,0x16007f83e01e00ee070033c1920b404c821c10007903881a00c205801c00d0060020), (399,0x1fe0ea07202ec1700b705a828812c036), (409,0x7f83dc1c80cf066832c16e0a2), (432,0x1e00ac03800a404a005), (433,0x5801fe0fd07703901c00d606783341920be04382000fc06102c014006c020), (496,0x1fe0d7067832413208703c81dc0ac037), (508,0x7003741b40d406602e016a09904b02200b8018), (542,0x3fc1f00f0070033c1920b404c821c0f207103401840b004101b80d006002e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b7054b81bc40412020d018981fe40dee106b011482222041b07ff07448201c07fe084503f781c3c0fea0915054c829d419fa0075011482f4416e2044104db824fc084207bf00de83924002e09fe8104c1194041101ff801280014000206a5010181ffc1d1206b7005480c040dfe026f014380a8c0eee03ff06ac807fc041300e701dd81fcc108a07f1040381fd4106a0ce501d88208c07fe07ff022d814f40bde0499020780fc411ca042b04bb4080e0ffe0e89035b802a4060206ff013780a1c0546077701ff821140fde06df03d9801fc03ff09cd046681bdc02f7048900a3c0c4c1f15007f836f8208c0ffe045b02d7817bc1896040f020583b6c0de1005d8002800040d4a03bb041a80ec40ffe0e89041180094100e03ff042281fbc0fe607f103fa8129400ba053701f880f2c005a00a702e88174c08b2040d003f83b4c01ce101b0476401fe07760857027680cd4072e05cd01c4400b60a6e03bb041a80ec4104603ff03f981fc40fea07ff063680d54122e08e903fc80cd4115a002d0073823b4178205f9068740176094a07ff074481adc01ae0783035281fcc108a07f1040381fd4106a0ce5018080ffc0dfe026f003f8029c0ba205d300208172c08ae040d037b8069c00ba073d03d9803e40dbd005d837f81ffc108a03ff0352801fc014e0457037b8069c094a05d102068173c0b9600410021817540ba60047074481adc04de00a903f7837640fe607f1040381fd4106a0ce5039880ec40eee0301002e83e441e660a3b0817829c40b2200d181a980e4200ff07ff074481adc0dfe026f02528035c0f0607f3042281fc4100e07f5041a8339407620777018080ffc0fde0c6d01aa823a41eee07f9053a80cd40cfa002d002b801fc01a20c3b002e8115c0e7a012b037b81034034e00f982108110401ef0229061982bca00ff06b7037f809bc01ae0783005481fcc0c6a07f1030e828b40da6064b03bb80c040fea01d7017380a8c03aa01d30082832cc01420cff03ca803240f9607eb077e82894178601e103e8838cc111206f6802ec1adc0dfe026f03bb80c0401a209cd022b81bda00af07ff02d78228a005b07f3042281fc4100e07f5041a833940e6203b1041180ffc0fde07ff018180c14174a032b022c8169c0415000580128201c07fe0845000081c3c0fea07ff003f8015c000a0c0d00168304c0d8e0c59034c8195c0f76072100f6801740d52031101d3824540696034d01a281a1400e600bd007b8039c01f201cf0127801341c3a0d91036b8009c08820145020a834ac161500f98000800b40d320025003f8015c000a0c13002e81aa40cae07ff042280ffc181a06c70387831640e420311048a80d34068a06850039802f401ee00e701d3822ac0d82034b00f681fcc0c5607f10308828b40f76080703fa803e40496023d055e801340cde0027038d81c740972080501e18249406d2080d055d81b0c1df6014700bd8132c1a56039706cc8251408c20f4901cd83b8a02f707bb021f811141e9a041504a2810ba028f03fd04af403e60fe6062b03f881844145a06c703dd8201c0fea0e1d06c881b5c1a5e095f036183bec07f900f7834c80e9c0ffe0311045581b040e1e091501a281a14069a06c7032b807b418b2072103dd83034100e03ff042281af403220119007b8076c039e024f002681b5c004e071b00b4829c416160cc900a2403de074e07ff0188822ac0d82070f062c81af402320191039782454068a068501a681fcc0c5607f10308828b40d8e07bb040380ffc108a07f500e3824fc0e9e073b024682aec065606d7036180c1404920e730638805041b62041901f1833041e91009b83dd80a8c054a093f024681b5a00e703a70188807b40f760807002580a44039e023d014381b5c09fa095f054181d3c0eea026b00a240176005a06c700028195c03da070f062c81c84004a07bb000081a6418260c0d003f821140fde07ff0055801740d0a009b014880a9400e6004b0024808dc0d7a0b8300138008414da00e7048a819bc061e08050413836ec1ff9009b86098315c050e009981f081b0a00e7068502698195c015606c700f681c3c18b2072103dd83034100e03ff042281fbc0ffe0291015080a9400960049011b808e406320b830013829b40cde0915082f8209c07860315036180de406d20277073980d7c1002017f00a28053c087d005d832b802ac0d8e01ed0387831640e4207bb0609830c40522023d062b838741b220d2f0361400b6000a0c0d002b801fc004a080701ff82114000207ff045381ddc00ba014703dd802640136002d0069802dc0aa20f0f00398037c01ce00f701518073c049e02870142808dc1c3a023904b981f940f9a07d5007e80c44074e04fd0541803e201fb0ea90382842841582070f03558183c11260a6103908012c006f0fd9001b403de00ae08a7000283034108a03ff04038009400fe0777002e8051c013207ff004d800b401a600b7007e8000401be03c7003982e840f260f0f02a881eec192a01c904af835640eca02cb03de83df40ed20f7f0152808f4048e028701428252404ea090f025b80d8c09a604cf03478129c02f500df838781ffc0d02018f034b401ce000a0c0d00128211407fe0807003f8015c0eee08a7002e8051c013207ff004d800b401a600b705d0803f40f260f0f02a881eec0002070f03f981fc40fea00df01518073c049e0287014282b04046e0e1d011c825cc0fca02c1053681f340faa0ea90382801cc129203c7048780334062204fd01d382a0c1806031103f981fc40ffe048d0240812141d2e0b5f00a282fcc14f900cd83c981aac0d5a0a65053180c641d3e07590066401ce2142060d034d81a040d2e0d1d00394037e000a0c0d00128211407fe0807003f8015c0eee08a7002e8051c013207ff004d800b401a600b705d0803f40f260f0f02a881eec000207ef0387832540392095f03b280b2c0f7a0f7d03b483dfc01ee02a5011e80994050e0285056081f9401be094901e3809d41bfe0de500c88398c04c604d303e18189403fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x941064a8251403220519027781bc203ff005d03ff83a240d6e00d703c1802a40fe6063503f881874145a0bc5038281b4c0c960001035280014108a080703fa820d419ca002503bb80c04104603ff037f809bc050e0299017580a4c052e02a300828080c209600e7033e8032c019200c105038283413a209d504ec8345c13be09e500ff81cf40f5a) (ReplayFast.packedGroup 1 0x3fc0834053202a30082801fc209600e7033e823b401960d0e803fc0eec0dbe007f01014083601520921014380f840ded020383d981ddc0602))))
def a13 : List (Nat × Nat) := [(2,0x1fa0f8078033c1920c004c821c0f2058), (22,0x1fe0fd07803a019e0c906082d415209904381c0082028), (27,0x93021c0cc036017009c044006), (43,0x7083241820b804c82580c2041), (46,0x1fa0f8078033c1920a904c821c0f2070034816008202f), (57,0x7f83e01e00d0067831816e0b5054026411008704001e40e206102c00e006c03001780a404c008), (63,0x4001fe0fd07d03e01e00e6072034019e0c906303041780b805a82c01520a2050026412408e045022010e08404001e40e0068030816008203e01c00dc060020), (76,0x3fc19e0c9060026410e07903b8158080037), (77,0xbc83fc1e00e0068033c18c08e04001c40d006102e016006002f), (102,0x17007f83c01980bc05b02000fc07c03901c40d4068033019007e03d01b00d005c022), (104,0xf405e02e016a0a90538250068029), (111,0x67832416809904380d806802e), (123,0xfe07782b810007f03b017807c03701800bc04c00e), (124,0x7f034019e0cd063031415c08e04682000fe07602f013807c03701800bc04c00e), (126,0x2500b6054021c0e406a03401980c803801b00c005c029), (163,0x7f03e01cc0de06b832418c0b604c821c0ec056), (189,0xfe07c03981ae0cf064831816c09904381d80be056), (255,0x3f81fa0f8078039819e0c9054826410e079038016008202f), (257,0x2c010007e83e81e00e005e02d40f2070030816009a041), (260,0xfd070833c19a0c906082d415209904381f00c2041), (262,0x5e01fe0f8078033c19209904382000f20700340160082037)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2478010832ea03770005002e80eac0776002d001280c041046080701ff82114000207ef03f981fc40ffe045b029e816bc0bfa05f502f7802c406fa0323044f82aec081e040b0182812b410be04a70769821a420960465021f811041b9601bb057c8107c0a2e0bdd02fd80a3405d60291015080a94048e07bb012f80dcc0caa062903558183c051206b1035981d4c0cd9025f80dd80c0420b604728123c1adc20b606fe802ec00b4004a0777018080014100e03ff0422800040fde070f03fa81ffc0d4a060d0313818f40ca6069b002d81eec0f2200b7002e814dc042a0247016481a5c09fa0f07018880f3c06fa066b048a8116408ae034d034f81a841fce0bcb0134809cc050a025f05b98098c0d3a004f04af83994096e0e7c8027c073c049e0b8d00274098e0f760301018c80644049e0c94810ac14dc1046084503ff8116c08ee05ef07f48126204130465076a401760002002d0329802dc0d4a0791001281eec00b60777018080014100e03ff042281a9c00ba0bcb03508115c06fa069701378092c050e08cd034080a94091201258375808e200bb00010353800b40ca600b7035281e44004a07bb002d80c04000a080701ff821140fe607f103ff8116c0a7a05fd02fa817bc081e040b01be8217c0d2e04a70137821a4050e043f05e882dc405d602a5023c8124420b6023704a683bc2005b0005041180094100e03ff042281fcc0fe207f503ff83a24076208350672800b400ba03bb010a8082404c6053701f880f5406be0125013d81a0c045a068e81afc208c0776053701f880f640796080703f981fc40fea00e7047680514173e095d080d81184099604cf02fc80d4e1a560518813dc0094000a002d002e80854041202630411820d4076203bb029b80fc40796079103dd81fcc108a07f1040381fd419ca07ff074480c0407fe0001013d81ab406a60191064a8093c0dae031900a2820040cd90353842281fcc0fe2080703fa820d419ca012503ff83a240d66020903dd81ddc08a206b1012780d4c099e0e62813dc2114000a07f303f88201c0fea0835067280174024a082301d880eec004a002d010a8082404c6053701f880ffc000200a9011681b6c0592027b004d81bb406a604cf062f4026e0f2207bb018080644192a009b012780a1412920237036b8095414da0525028d40d4e0a6e03bb01d88208c0fde07f10183813bc029609b101c8816d4066a08ad072140b260f2207bb03bb80c04050e08cd0160c0a9404cb048d07bf4098e0f7607f3042281fc4100e07f5041a8339407620301041180ffc0ffe0263022b82adc06260f53067782aec024a034102d3802e40b5205ad0814816ac1c920be102108341c19be085b02d88136204c7079103ff83a240602080701ff82114095a02650131806ae0f2207bb03bb80c04050e08cd0152808e4035606f90135c086c17a101ab80a981ddc060208f300d581a5409ae043e8092c0ec4104607ff055d816740249026583c880c04100e03ff04228092c04c700b9005481432024b073101d88208c0fde07f103ff8115c06260cef0196804940981024b83c881eec0eee0301014382334169a02a5081140826104603ff042281fbc0ffe045b02d7817f40bde0c4b010483f12042b005d001681fcc000a084503f88201c0fea0835067280ec40ffe0e8904118009407fe000103f7812940b92005304bf807b403ca01df07aa807ac1dfe0e6f00738116c0852042b02108245c042a053703668120411d9021583f7820d407620357053a81fe4066e07f503f881fcc1eee08e901dd81e440f760807067281cc40eee03010411812b4042a0ced034a830540d1a068f031d81a1c0c4a00a9006d8069c13020f3300eb80b9c03aa093105388094404aa0105016a802840a2a08f900608179c0109021583dd81ddc06020215035c81acc043200e105cb82602042b04ad03dd81ddc06020215037c808641e460b0d0220806c4039202e705794085601ae00a903c881eec0eee030106388072403ae02e7015180754020a0b11014580284193a064d031b81b540de6067f012881e5406560931047c801fe07160084802ec00b40f2207f30002821140fe2080703fa820d419ca07ff07448009407fe000103f781a5c00ba007f010a8091e048e043c810ac21140ffe045b023b817d40bde0215057d8110a048f00a903c881eec0eee0301040380ffc108a022d0350812141ed206d68116c1e440f760777018083f9c12410215829b80ec41046084503ff8116c08ee0feb02f780c8c081e040b024c8112c1f85007f8002800b400ba07ff0744800040d2e00a903c8800940f76077701808201c07fe08450353809bc01b60b4d014381a04053202eb015282adc12e20237011c81a8407820a6d016481bac034e08f302498124420b60516802ec1fcc108a07f1040381fd4106a0ce501d88208c07fe07ef03ff812940b92097f00f683bfc204e104b040180d5c17be07f90195816341191002d83f980014108a07f1040381fd4106a0ce503ff83a24004a030101ff800040fde070f035281adc0152002d034980cf4156e0a99037b80c5404ee005d00ff81bfc00fe00db00d3830940ba605d502eb8418a03ff03d50519401fe0dee0301035b82484054202970175809dc0d2600a9032581bfc01b601a705c88309405aa017f03ec800e409ae07e100a7808b40455005d835b802a4106a03b10180821140ffe04a5063682244014e05d102e980104066a0459020683b4c08420c7102208134c09ae06ff0790800be05c20b908016c1ffc1d1206b7005481fcc0c6a07f1030e828b4178a07050002800040d4a03bb036981fbc1bb2064b01d8800940eee0301041181fd40f0600d7002e800b40b3a0031055d8052c0dee06f10490809dc05320291014b804141d3a009f0050800bc0e36071d000b817340f2a01bd01cb813c41231002d802e81ffc1d1206b7006b81e0c01520005000081a940776083501d8800940eee030104118201c07fe084503f781fcc0fe207f5048b807fc0a6e002d0250822b400fd) (ReplayFast.packedGroup 3 0xabe075603bb001281ddc06020823040380ffc108a0001038781ffc1b060e6100588423c03c601e90719810340de206f7008f8069c04da013d082580fd40cfa0aed03968008404f607ad019180144055e06b7018880d3418f102af837f8201c108a07ef03fa80abc170610628191c1c84052201cf051e8314c185902af837f8036c04da01a70332837640e420301019181a4c09ae04cd0268822241a5602af051840c8e15e602dd0641409ee0fde0dd904e683ccc14e202b0809ec37640de2011f039081b4c0c9606df076981ecc0322072f02768219c10c609cd079980e4403b20251012a80c24027a0141051d8097e0fba))
def a14 : List (Nat × Nat) := [(22,0x3f41f00f0067832415209904381e40b0041), (23,0x17f05b01fc0f204101c00dc04c016), (39,0x5841e00a804001c80e2068033014008403801800b40520260110048014006), (46,0x3f41f00f0067832416809904381e40b0041), (63,0x2640b505282540e403a01a00cc044012), (77,0x4001fe0fd07c03c01c00d0067831817e0bc05a82380f207103401840b0055026810407002f), (146,0x2e00f006f034019e0c6057823810007f03881a00a0030), (158,0xfd07c03c01c00d406603141780b805a826410808003f81e40e006603201840b005701c00d0052020), (213,0x1fc0f807803801ac0d0067831811c07903b01c40d006102c010407002e), (221,0x7f03f41f00f0070833c19209904381e40b0041), (255,0x3fc19e0c105782a410e02e), (260,0x3f41d20e106e835018a084), (266,0x3fc1fa0e1067832418c0c104c82100c2041), (278,0x3fc1f00f0070033c19208703c81c40d006102c015c082037), (291,0xec03e01c80e006d03501980c80420148094044005), (293,0x7f03e01e00e0068031811c07903b01c40d006102c010407002f), (303,0xec03e01c80e006d03301900960420148094044005), (305,0x3c01c007903881a00c205802a813408202d), (306,0x17007f83c01a00cf0630238100071034017c0a0030), (309,0xd0067831811c07f03881bc0c205f), (317,0x3e01e00e407002f01700b505602a013208704001fc0f207003081600ae05002200e0068020), (343,0x7f03f41f00f0070033c1920c105a82a013208704201fc0f2070034816008203801800a4010005), (352,0x17907f83c01a00cf0630238100071034017c0a0030), (356,0x7f83e01e00e0068033c18c08e03c81d80e20680308160082038), (401,0x9483e01c008404001e40ec06102f01600aa0440148090018005), (425,0x2000fd07d03a81cc0dc05e02d414407c), (431,0xff07e834019e0cd06303041700b5058026410e041)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49005b81e440f76053701d580eec0eee030104118201c07fe084503f981fc4013600e701af820ac07d60bef05cf801cc0dda068f020d80a14054602a504af81b5a00e707f303f8806ac00ba00e700028208c108a03ff01d580d7c07d60bef05cf80004004a002d006c803ec020a0049005b81e440f7607ef010a814dc07760777018083f9c045a0285020d801ca01370001001280014005a005d00d58036401f601050024802dc0f2207bb03f780ffc042a053701d580eec060208230403821140fe607f103fa8026c0db606ed00c88098c192a067901518093c106209490142808dc19ca03f1012a829b4100203d9082b40126016e079103dd80eac0776082303ff81164060e04ef044f80e440b6a072502cb801220137084501ff8201c004a00d903f78001403560215007d80414016e02c903c881eec0a6e005d01d580eec005a077701808208c0e1e07ff07f3808b417960269013980a14055e0073012c8026c1e0e031101e78335c122a080b01a6810e4039e024f002581c841bce0dfe821cc0c441dc6079103dd81ddc060207f303f88257c192a0db704a280654173e037d818280cba01370807005b80b240f2207bb029b80eec06020dcf00c88098c192a066d00e78093c1062097301f88026c01f9007381d58208c07fe0845038781fcc0fe207ff0358834e40c2e0311065282d84122a068d01a6801ca055f0025018080414016e005d007d81ddc01b2079100d581eec0fde03ff0002808541fce0949011680eac0776002d0411800040ffe045901838227c06fa039102da81c94159e004986d180122020b00fb006c81e44004a07bb03f780ffc000a01ab010a814dc00ba03bb001681ddc0602082303f981fc4055e0655018880f3c06fa010507718116408ae065b032f8198401ce0fe705cf8106c051a0ac5027e810be0a5e04278223814b2055f080701ff821140152022d01648198409f604570189823da020b00fb006c81fbc07fe00250002806ac042a002d078380df40c9e045901318197a01f70025006c81eec0fde03ff0002806ac042a0537002e80eac0776002d03bb80c04104608070422800040e1e07f303f881fd40ffe0d8307308395c0162097f00f6841041cde0661032f8047c03b600e701af80fd4105603eb032880abc054601d300828195406220c7901a683b8c06960b9f020d8109c01f600b904ce80cac20360309040b825f41216037f054182514113a0d23043983aca084f028b0799813f4083f052f022383d0a08370a71012a80fee0a3203e3821c8146a020b0025000280174077601ab029b81fbc07fe0215006c81eec0ffe084504bf800b4208201ed03308360c1cc20e6f032f800041cae011f00ed80abc054601d701d580d7c1056065104038208c2096064f039681c340e16070903838077c03ca079103bb80c0401520277006b805bc07c607390389824c4020a028b00648030404a2096903ae82fc2055f0777018082ee4055d03e383c881eec0eee0301082180abc03ae02a301278292c020a028b074881ccc019200c101b4c094412d1016f838681c2c031a016e8157c1ddc0602080701ff8211412be0e6305ac83564088604cf020f83aca03b7065f029b80eac0776065b07698064409da08630433832541992039100ed80c24124a01d90494403660fde03ff00128001403560215029b80174005a077701808208c100e070f03f981fc40ffe0dd9033281c840f1a00b70157803640d6e0f07018880f3c06fa067d048a83b8c08b20457039680084069a06f1037b80124026a095301b48073c09fa020d064a824fc0f66048d036f814b401ce0b9e8106c059402ce0a3c806cc1994016e078d03f7837640e42030104118201c0ffe00d9010681ecc052206df01b180122055f002d0332802dc0f1a07ef06ec81c8407fe00250002806ac042a005d01d58208c108a070f03ff8360c1cc200b10847810340de2011f015781adc1e0e0311063c819f4069a072d00108014407830a3d01dcc0c240006032a8157c1fbc1bb207ff0016821140cca03ff084781bc41b060e6102068047c1c6606f703c681fcc0c6a07f1030e828b4178a0705039081b4c0c9600250002806ac042a005d01d580c041046080703fa809dc055e0743039e81ecc0dbe104b01af819f4105600210349800c419060081051e80c8c1836000906e940abe005a0d830422839841c6606f7013b81fbc1bb207ff033280ffc211e06f102068047c0e4200250002806ac042a0537002e80eac0776030104118201c0002022f082580d7c0cfa082b0396800840d260c8301488073c147a0c2d00b383252045f0dd903788047c0dbe0ed300c8813b410ce0863064a80e44199201db0184824940a2601d9828d806ee1096047080d5c001400ba03ab00168208c004a0807042281ffc037602af00ec806ac06260f53055d8169c1c660b210724406ae03b2079103dd80c04100e03ff042281ffc045e01ab005b8199c0cc200d300d38092e04da0c4e80d5c211407fe080700ec808bc0f2207bb03bb80c040fde070f03ff806ac095a08d7018882e6c122a034d0125823cc0cc2068f05598086401c2023d04998012a049707bb03338376c0d2a072102aa408be0152042300d5c092c035501d983dd81ddc06020823040380ffc108a07ef03f981fc40fea07ff06c1839841cae097f00f6841041cde0707038481c2c0e1a0667032f81984145a011f04c080b9c03b203e90069407660f7601ed033381ddc0cc2098100ec80a8c05ce01d701368069c03be01e50422825fc060200a905888036c19960cb30328825c405aa020f01178085c043606e501288309c0dd60799075481104091e07310382810840eba01bd046740abe03760005002e80eac005a002503bb80c041046080703f781ffc1bb20665037f81c840f1a00b7015780da40dee0457018983d4c1576037d02cc81adc00960379814882a3a06d306650390823cc04da07b3009a81b7c06c700210825819f2055f002d0332802dc0f1a07ef06ec81c840dfe01bb000280abc00b9) (ReplayFast.packedGroup 2 0x165051f8306a00e701a703bf809bc05de028b079980a4c0546073b03b68072c183601bc802ec1ffc08b209be8024c0eac0ffe045b0468820d40161002d80028208c004a080701ff821140fde07ff002e80eac03560215006c803ec020a00b70164800b408ae0313024282aec09f605ad0229400b6000200250002800b400ba01ab006c803ec020a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb71040e82aec091d009b83e58069c0efe0745039d81db40ee20775019580c240716009b01738075403a602d30050833fc183608fa804dc1dfc0fde07f5077d8072c1a5a) (ReplayFast.packedGroup 0 0x26e00e60251004d8273405ce01d5057883274087e))))
def a15 : List (Nat × Nat) := [(22,0x1fa0f8078033c19209904381e40b0041), (36,0x7e83c01c20d006483181820b504c81e40d2040), (46,0x3541920b805a8280132096), (57,0x6ee2be83e01c00ae05101fc0f207403081600ae055028010807003701780b404c022), (77,0x1bb8afa0fe07c03b81c00d0067832418c0bf05c02d816a0ae052828814009904b023811008704001fc0f207603481840bc05802b81540a004201f00e006e03401780b404c0240110048018005), (183,0x1e00e006b035018c0b805a826411008703c81d80e206603201840b605802b815409004401800bc05a005), (221,0x3ec1c00dd06a033013805c), (236,0x8003f41e80ec07003741a80cc05e02700f805c), (237,0x3fc1fa0e006a033018a0c105a82a013208403c81840b00500220104068028), (262,0x12904201d40ba0550120030010005), (279,0x4001fa0f007003501980c505e02e016a09904201e40e006102c0140082034), (293,0xfe07802000fe07903881a00bc057028010406002f), (433,0x3c019a0c9060828011c08803800a404a005), (436,0xf207503501980c805a02a810807402200f007002400a), (444,0x12907c02000fe079034016006e019), (446,0x6e02f016a0a004e826411801c), (476,0xb805a8280132096044015402a005), (480,0x2520b805a828013209604402100aa0440120030010005), (497,0x8003f41f40f406e833417807c), (509,0x4001fa0fa07a033417807c), (525,0x10007e83e819a0bc05a81e40ea055), (527,0x2000ff07d03d81c80cf05f02dc14407e), (531,0x8003fc1f40f6077833c17c07e), (535,0x4001fe0fa07b033c17c07e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ff022d8334c023a067d0010800e4026a026d013880bf40ded00398055802f420d206b68001c0154000a0001035280eac077606ff00168208c004a080703ff83a24106a08af05518424400e606f1001c802740dee031307a980d040005009d837f81ffc1d1206b7013780bbc01560287015180a4405d607f3031a81fc40c3a0a2d05e281c140da607ef06ec8192c10460807042281c3c034e0889049f806440dbe104b033e81e1c00420e9d01a1800c4122a0693000e8135c0f5a1062801cc1bfc0ffe0e89035b809bc05de07f3031a81fc40c3a0a2d0403821140fea0917000180c54062607f9018781bdc034e003903a581cf40f5a1063004e8135c1112088f017280bac01ef022d00c1402760d6e0bc5038281bfc0da6064b034980f9404520af303af8223c149e01bc801cc1bfc062606f700d381fe4062a06b7013780bbc0da6064b0403821140e1e01cb016a80b4c0fc2009d03ec803dc0d260039026b8418c029e0f4b01288062604b20a60807bc201c108a022905788418a013b06ff017780c4c0dee01a7035b809bc062a01cb016980b540ff207f3031a81fc40c3a0a2d05e281c140da6064b0403821140fea00f7026b8418c029e017f04d18062403ba076d03b8802741df6001080e5c069c05de02e5017380bac030601cb0116c0574158900f7835b81fcc0c6a07f1030e828b4178a0705037f81b4c0c9600f7034940076034e0313018a809bc05de07f504a58233405d60297015081db40ee202d507eb83b7c002307a106964000e0dfe07ff074481adc04de063503f981fd40da6064b05e281c141a3a0a2b017781fc40c3a0a2d03f78376407fe070f048a82a6414ea0693007b81bdc15760f8b005681dd4151e0b5d000181224090e028f015180f94003a093f03af80044037900f7813780bbc100e03ff042281ffc034e022d03a681cf40f5a0273005682aec01ee08de8139c069c04de02ef040380ffc108a07ff081b8309415760229046f408b6034e026f01778201c07fe084503fa81ffc1f220129005682aec11be0af1009e80b9c0459013d85788089c1869012980d3809bc05de094b046680bac052e02a303b680b54014201cb03d0806f200e70005037f81ffc1d1208230016800040d4a03ab041a82a8c212206b7013780eec115e0055001280bbc100e08450183833bc09de014b002e81bdc072a00ad03ba82ac40ff201a7047980a5c184a07ad07eb8169420c50055801281bfc05de0005000081a94075603bb03f783764005a0823040380ffc108a070f03fa81ffc1d5600490039819941b0600b1002a81c84211e01e300f4838cc081a06f1037b8047c04da01a7009481adc01b2074303a581d340f5a013d082580fd40cfa0021057680c8c00a2003500188245420c60693018b8133409a201ab869580e42025307ef06ec81bc4023e0665039080014000206a501d580eec005a082300128201c108a070f03f981fc40fea07ff01888329c122a069301a681e0403560ce5055181cc407360129035280eec1bb20027001080e5c0cfa04ed082583b4a01b300250755821141b060e33037b8069c04da07ef06ec81ffc07fe0665084781bc4081a011f00f48078c00aa00b10002800b4000206a5002480bbc075603bb04118201c0fe607f103fa80364062a0311018b809541da6104b0073809ec0eda0771001e820ac035601d5801881a4a007b01a70136837640cca0721002a80bbc0c6a061d051682f140e0a06a501d580eec0da6064b041183394154607310848800f4064601d5001881a4c0792033b04c980e4407320761027580e2404d3008306964095609da086701c84075604da009f002880754045b074904e6400f600aa003d00138027c07220297010ac13c4185900d980128069c04da07ef06ec81bc4023e02ef0002800040d4a03ab00168208c0e1e07ff048a82e0c03560aa301d08036203570dd9033281c840ea20831033e8061e0042072d0094c0c8c00a100d9838781ffc122a002500d3809b40fde0dd903788047c0cca0721017780014000206a501d580eec005a08230403821140fe607f103fa8339415460731004d803640646104b01fa801440e92027a804dc19940fde0dd903fa8009c0042067d082583b4c10a60863072380dbc06d50073842280ffc000a002d000081a9400920eab001281bfc05de03ab01dd8208c100e07ef03f981fc40fea07ff0744820d40d6e0ce50551809bc2122009b002380154014e01f100f1807a400860041022c8115c081a06f700d3801cc0e9607ad009e8108408820443040e8123c102a03e5054c8135c062a08890082c0b84013d0073837f80094034e07ef06ec81bc4023e000503ff83a241046002d000081a94075608350551842440fe6084503f88201c0fea0ce5039881adc04de02ef003980c54013e029700ea828e4185a00f980b38072a00e706f1000281bfc0ffe0e890411800b4000206a501d5820d41546109103f9821140fe2080703fa833940e6206b70137818d40c3a0a2d05e281c14077606d303258009407fe07ef054c81a4c202e0f91006c8412c0842042b0214819f40882044500398177c11ca06e6806cc069c1bb206f1008f80bbc0d4a06df009e806440eea093f019580c241475009b800281bfc0ffe0e890411800b4000206a501d5820d41546109103f9821140fe2080703fa833940e6206b7013780ffc00920eab031a81874145a0bc5038280eec0da607ef06ec8192c004a0c6d01aa823a41eee091703fc829d4066e067d0349801740de2101701818026c0dee0457055d825841f16041101968170c11ca042b021480e3c0a29009b83bf81cc404de02ef040380ffc108a07ff00d38026c0e7a012b03d6803e40819009b80d381ffc108a03ff007d809bc05de080707c88026c015a0abb019580c2401b209cd017382bc411bd00d983f781d14147600d8807dc047c0252040c806cc1dc40eda073b03a281dfc0fde07f5077d8072c1a5a0c1b00c3828fc02520e78804dc09bc1f2201a701778201c07fe084503fa81ffc0135) (ReplayFast.packedGroup 2 0x823040380ffc108a06b700558252c052202a1061881a4c10560aa301eb8309409ae009d018a80c4c02fe014f046f402760d6e06ff0177819940156094b014881fbc1bb2072103f9818d40fe2061d051682f140e0a06d3032581c3c0fea07ff048a80174170606f1009481d340095007383f7837640cca0721001280bbc000a0001035280eac005a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8890437821e405ba004d055e8009c045b0c47033e404a601560eb50618402760dfe002500d3809b400aa0003003981fbc1bb20665039080bbc000a0001035280eac005a) (ReplayFast.packedGroup 0 0x27834981e040e4206ff0177808a409b2))))
def a16 : List (Nat × Nat) := [(1,0x7f03f41f00f0067832415209904381e40e0058), (8,0xddc57d05101ec0b4042019808803c01c), (14,0x6ee2be83f81f00e004c825c10e07f03c81a00c205802b81540a004201f00e006e022), (19,0x7f03c01de0e605e02b815007903801a00c205701f00a404c005), (28,0x1e00d8060826411008703c81c0072029), (30,0x3f41f00f007203801a00c105b02c01580a80510270132094049023811408403f81e40e006903081600ae055028011008003701a0078038016), (42,0x7f03f41f00f0067832413208703c81c00d2058), (57,0x1fa0f8078038419e0c9054026410e07f03c81c00d0058), (77,0xf006a032418a0c105f82f016c0b0054029c14008e044021c0e0025), (78,0xfe07e83e01e00cf06482d813208703c81c00b0057), (108,0x3f41f00f0067832415009904381fc0f207003481600a0037), (123,0x5e02ac0f806b02000fe07903b01a00bc05d02c015c0aa016), (124,0x2c00e004001d40c205e02c01540a0015), (125,0xe8068032418c088034815408a005), (130,0xbf82d80ec03e01c00dc04c016), (148,0x3e015008003c81a00c205701b80bc052008), (158,0x7f02b810007f03b017809e03e01b80c005e026), (195,0x3e01c00a804202000f207603081780b005502200e006002d0148098010005), (196,0x12703c81d40e406a0330154084022), (213,0x1fa0ea07302f01700b50520288128034), (229,0x2fe0f807003580fe07903b01a00c205802b81540a0016), (234,0x1e00ae03800dc052027), (266,0x2f00fd07c03d416a08003c81d80b0029), (278,0x3c01d80bc05502900e002c), (298,0x7e839418a0bc05c02d4128034), (308,0x1bb8afa0b30510168084037019808803c01c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ff042281fbc013a08b9032881a0c042e021b005582f2c03fa043e80b2c1ffc108a03ff041180494034e026d017d81eec100e0653034b81e3c01560bcb01bd8252c0eea0681015282aec10560239010282a8a024b01a7013680bec0f76080703f981fc40a7a0cd3009280eec11a203ef03a8820ac21221017004e822e40ca2068303348085c043600ab021f8252c092208e50152825bc15ca0ef08092c069c04da02fb03dd8201c0ca6069703c7802ac06f6094b034080a9402ca0124811dc0004004a000500168000c001e002b013680bec0f760823040380ffc108a07ef03ff80eac07660653034b8252c169a078f015281a0415d6023903758086c02ca0bcb00fec41840e8a0b8304ab4059610560807081f82c74130e066b0032c0c640d39002b841180ffc108a07ef038781ffc1cae01ef002d807b403ca01df00f584104077603ab00248234c0cbe00fb001580c44194e104d048a829dc010600eb00798019407a20b8b0327401960f0a065f03f981c240fe20707051681c2c04da02fb03dd81fbc0fea072d00b78338402be01d30127830ac040e065b00738281c0ee2019500048235412060065051d4057e034e02fb03dd82604110a0771019580c14140d0083810c81e1405f607bb045d80b7c05ce0075039d82602005707ff042280ffc0fde0e5700f7807b403d608d3032f803ec0fe6070903f881c1c145a005b002480eac0776070b00588410403be01e504bf8069c04da02fb03dd8208c100e070f03fa81954004e0ce5055181cc421220205045d80b7c05ca02e7017482604127e0efb061c81d140e76074903b681dc4128a0191011d8196c14da104b04c3810840c9e0a0700fe833840ebe0165048a80c54062e018300af828c40056039901c88020c09d6038880b2c0eec100e07ef03f981fc40fea0a7706d580d1c06de037104c981114109a05150254834aa004f065f03f981c240fe20707051680eac0e1601a7013680bec0f7607f503a8820ac10620651032782c5c02de02df017382604127e076d03b882e24128a019106708196c01260a068007c0094000602fb03dd800b4000a0823040380ffc108a000103f781fcc0fe207f503ff83a2407620835067282a8c0e620027003980a140d4e0ddb035c8321c07760165037c8115c156e031307a982aec065a101701a081c7c015a000f07c48122408fe048704428205c0546083b04a480e5c06a2033705ed828ea02cb00050411800b407620835055181ffc1d120285064381ae4000206a70039800940006002703f9821140fe2080703fa833940e6202fb01558059406260f53055d8166c04f502ab817d81eec100e03ff042281ffc1a820c7100d2810fc10ee02e1015580c04108a03ff040383504034a043f0155831c410ee02e103ff83a240d7207ef06ed81fcc0fe207f5041a83394076202fb03dd8208c054a024904a582b840156014b048b830040de604d9033f82ae40eb6081b004981b8403220307808c82c0a055708e1015540b860682033d034a80b26043e04d880b2c1ffc1d1206b9017d81eec100e03ff042281fbc0e1e02c9048a80c5405ba0165017080c060472078b03c7830040cfd02e1840380b84029e069500bfc135c205d0165813b8376c0ffe0f4b00bf8268c054201dd03a281dd41296093f00a5802ac0de6035b00b380594066e0a468170c201c1b22021f081740b7604ee02a501278093415c2028d049f8060c0296015d037940b260f7607ef019e829d400aa069503c282384055f0c9f011c40a16000a002d003980004004a0003041180ec4106a0aa3001381ffc1d1202fb03dd8201c2122028501578115c06260f53055d80d04206a0489044280a8c049e0a8f055983e1a055f002500028208c000603b10016820d4154600010013801cc0ffe0e89084880a1405f607bb040380ffc108a04ad035080a3c17a2021b0157808e41566078b03c781a3c0cf202c7819e82a4a055f03ff001282114100e0003017d800141046002d01d8820d4154600010013801cc0ffe0e890848812b4051e0bd100d6806c408860877010d80a140d4203bb035981fcc0fe207f5067281fbc05d202a5016b80a34050e0a71015b802ac122e04d9019e83ddc180204a1055c8340c0eb6081b0049814241559028f83dd808141961028583ff83a2405f607bb040380ffc108a026d00d38027404e60217010d8081420c60abb02cd833b404f700ad081b409ce034e026d017d81eec1172088903a480b9c13010205810b8086c11bd009d83c281ff200e707f3042281fc4100e07f5041a833940e6203b1041181fbc08b6053d0669822bc16d60d4305d44009e0fe6084503f88201c0fea0835067280ec40ffe0e89017d81eec104603ff03f7807bc00a6097f00f6817241eaa0eff07bb80d5c08b604210215810a4122e104b06de81fe414ea0027035381be40d2a0c87033f80eec18e20055047081114088604d904a88267410ea020500e981454110a038f01954009e095a02fb08488009c0d66068f0039806c4035a04428039c0154027a04428013c4244095a02fb03dd8208c034e002701dd80154088a0443010d83d6c09b208890195821d405ce02e901c7824fc047602c7028a40156103a103302474009e034e04ad034b81a04027a0f91046f4000e005a0005041180094100e0845000081fbc0ffe06a506ec81bfc077603ab017780154000606650390801cc004e06f7022b80c4c1ea60cef055d800e40de2009d035b8329c1852034d034981edc0f02022985af8255c09120271059b402760fde0dd9033281c8405de080701ff809bc209e0b8305478008412ae02a3033e831dc20960f168013c1bfc00aa0003003981fbc1bb2066503908009405de0005000081a94075603bb00168208c100e03ff042281c3c0ffe026d00d38027406220ca7048a801740d26034b01a681bc40f020957005e82a54004e0b8b033e800840e5a0abd01488073c06460c2d0026c0594127d0027833281a4c0f0206ff00d380bbc07a20027046f8089c0e6a08d88013c009c0cc9) (ReplayFast.packedGroup 2 0x8230092809b405f607bb040381c3c1056083100fe8033c0ca20683005582f2c1296074501528255c15d60239001a8086c20c500cf80d3809b405f607bb0559808641ea2037b0075803cc05d2024f011e808fc05b20655031f818a40d56060f033682604127e02b703a081dc40f7e096b052c82af4004200cf04c4407f6034e026d017d81eec100e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2fb03dd8201c0fe607f1013d82a8c212208b90147807f40dca045701898264c050b03050196409ee000a00010012800b40006000f0015808ec02ca03bb03ff8211407fe) (ReplayFast.packedGroup 0 0x5960476016503ff8211407fe082300928069c04da))))
def a17 : List (Nat × Nat) := [(1,0x3f81fa0f8078033c19209904381e40e0058), (7,0x3f81fa0f8078033c1920a904c821c0f2058), (19,0x3f81fa0f007003581a80c606082d41620a804c822010e07f03c81c40cc06403081600ae04802200dc050005), (21,0x1fc0fd078033c1920c1054026410e07f03c81c40d206102c015c080034), (38,0x16007002000ea06102f01600aa045), (42,0xfe070037c1ac0bf05b02b80bc03e), (50,0x170078033016808003881a006802d), (57,0xfd070833c1920c1054826410e040), (65,0x1fc0e005702a00fe07903881840b005701f00bc050026), (78,0x3f81e008003f81d80e206802f014007c02f), (103,0x1fc0fd07c03c01c00bc05b02b015007f03c81c40d006102c015c08003f01a00c005e006), (146,0x3f81fa0f807803841a00cf06303041700b6054028011008703f81e40e2068030815c080034), (175,0x2d315f42c00e005c02d414009904b02200fe07903881840b0057), (178,0xfe07e83e01e00cf064830416c0a804c821c0fe07903881a00c205802b8100068030), (191,0xfe070035819e0c9057829813208e04381bc0bc04e), (258,0x7f03801ac0d0067831817e08e03f81c40de05e), (276,0x3e01c00d806b833c1920b7054021c10007f03c81a00c205802b01400700300148098032008), (285,0x1fc0fd07c03c019e0c905c82d813208703f81e40b0057), (313,0x7f03c01c007f03c81c40dc06803081600ae03e), (322,0x6c02e016a0a004e826412c088), (327,0x1fc0f007003581a00cf06302fc11c08003f81d80e206803081780b003e), (343,0x3c01c00ae04001c40dc06803081780b005001f00c005e026), (355,0x6082d415e0ad054822010e028), (356,0x7f03c01de0ea07302b80e202f), (366,0xb883f81f00e006b032416a0a9050026410007e03c81a00c205e02c015c06e016), (387,0x14c06601c40b8055028013405a005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a5002d81a5c0d4207bb013780a1c169a02a5034082bac1ee900d980168001410460003042280ffc00560e5f001280bbc0a6e0807000081c3c0fe607f103ff8069c02a60c9b006c81eec042e0f07018880f3c19b20e1703358245417de060d0313818f40ca6069b002d81a04129a0033004382acc0432076106328093c047a0241059382734157a01fc810bc009401b207bb00028208c00060537001681fc40fe60001042280ffc100e002b00a98326c034e026d01778085c046e02af034b81a0c07760ab3010c83d4407de02e9053880f6c045102af83dd814dc19360e5f0177802ac1696094b034080a9407760e1d057583dac07dd023783dd814dc193601a7013680bbc0ca60655032880eec01da0ab3010c83d4407de02e90538808a60a52052b029380b6c087e02b7030383d34043f0945028c4085e10460537064d8211407fe002b072f8201c0fde07ff00f78016c12fe01ed00f5802c411a603bb032a8194418fe03ef00768202c106203cb01ec814a40a56064f0222810fc0b8a0217018b809740437025507694085e0ca2082303f781c3c0fe607f103fa81ffc122a032b053b80d3c060a09510429823ac14da020706dd83b4a01b3000504118000c0a6e002d03f881fcc0002084501ff8201c004a002b00a98326c05de07ef0352837640d26066501dd833640e4203ef035b814a40a560129021f81eb401b1015381368208c1cbe02ef029b80ea4075603b303528016c0d2e094b03dd80a94169a0e1d057581a04087e0b7106c382e3a00570823040381fbc0fe607f103fa80ec4106a0ce505518236c0e620529029580ef4077e0ba90007c36240889000380028208c004a0807000081ffc000607bb017d8003c005606a7033380eac03da078f00a981be406260f53055d81dd4017a0fe50108c1be40cce07ef06ed81c8412ae004b067d8073c05fa021707ca4054e0006000f00158199c03da0005000081a9c075603bb00168208c004a080701ff821140fde070f03ff8054c06e606b901888329c122a005d01a580d340de6021b01088115c157605bf06144086e0d2a0d4106388069411c20aa68108c0eec104603ab065381a540cce0ddb039081e3c03da02fb03dd8084415460b8b0405819fc157a002103968073c047a093f011b80c64110a0945053681b840656043306458047c1479021183dd80f441b5e08df010f80aba02a7066703f78376c0e42078f00f680bec0f760823040380ffc108a070f03f981fc40ffe00ab013b804a412960957009a81a54054202a5001a8008410560c27011c8245420be067f026b80c54061e080105468205c16e2015303d5400ae001e0025000180bec0f76000504118201c07fe0845000081c3c0ffe002b007980844062203a9048a8021c0696034d01a28086c0f1e02e1022b82aec017a0725011440b861046084503ff81a840d1e005d010c81bb401d601b105e8806b4155d028f843b8110a01d707bb034782acc0482023d0127808640c8e06190367818c40f1e093f00e483194032a019100c681db400ea06db00758412c12d60abd033c4086e0e1e07ff018882454068a034b0422803cc07520087017d81eec1046080701ff841340cc20ab3010c8115c1576024f0614822140b7204890557833720423084500018003c005600f3001280bec0f76002d00028208c100e03ff000081ffc0422021b005681e3c04f6082b055184244051e031307a982aec06920371005e82f4416bd028f83c780bec0f7604ad035980a3c015601b1014381bac1151027b83c781fbc0ffe027b034781a0c06260f53055d809bc01560b8303928255a04f7078f03ff82acc1696023d035980c4c1ea60abb001982cb2015b07ff032a81984157600ad08224086e108a00f3017d81eec100e07ef03ff80eac07660653034b81a840f1e026f022b80c4c1ea60b4d014382e0c0d0202a304ab80d1c0e8a1035010bc122403910211840381fbc0fea07ff009280eac11a2082b0107808440d1e031307a980bf410da0e468108c083c100e07f503ff82d2c0d66031307a980bf410da0b328107c201c0fde07f503ff8198406260f53017e821b41ac10125840380ffc0ffe06970350809bc06260f53023a80bf410da0f8a8079c07b4208206608015c003c000600050092800ac0f0a078f0826400ae004a000f000080014005a000300158049407520087038781ffc0622091501a280d34034e026d017d81eec104603ff042281fcc0fe207f5013d80f4415460831015580594015600bd06c682a54065603010182801e40c76068703128182c0cd2068d0079808e405d2024f011e80b6413020efb055e81e7403fb076d0170403ce0c1606250343818ec034e080703fa8083c042e021b0108810fc16e201fd02478283c10260d6c803cc1eec05f60165005e802ac034e026d038782acc04320f510075803cc05d2024f011e80904049a0c65016c82604127e007903b881efc0e56032d055e8351402ba018303aa80cee112a0c988196c188c0cee0895021840c060f76070f03068189c0c7a069b006f819ac0d3e0ab30075803cc049e023d04c083bec157a02e183b8825aa055702fb03dd81ffc0c72062103048194c0ca20a2d002e82acc01d600f3032f8093c02be0efb0670409ee07520087038781ffc0622091501a280d34034e026d017d81eec1046080701ff821140fea009d045c841340d02063b0343818940c16020f010b8086c0422005d021f82dc40d1a0165005e82a540656048f01828204c1ad20703050a81c04141e01fd0102808ee1716066880fec069c04da02fb03dd81c3c03fa098101518073c051a0383055e80964112501fd83f781fcc0fe2074103b88282414560a29055e80084009b029100e780c8c009a028c80b2c09b411e6074504ab4021e0622084503ff8116c010e08a28092c0004004a000500168000c001e002b00d3809b405f607bb04118201c07fe084503ff808ec024a016503a481d440f1e08f3055181954212200ad055d80a3a02cb0001001280014005a00030007800ac02c9) (ReplayFast.packedGroup 3 0x56c3a2407620835064d8339415460edd046d81cc407b603d901dd80ef4077e094d035281a5c0d020dbd018182e7c028a076103dd80bec177e0413023081174015a06d706d780a94049a034300188417c06ae035b025080ce40b8e06a1004bc09dc034a094b004b8060a015b083501d88208c100e03ff042281fbc0fea07ff00f7825fc03da0eff081d80d5c17be07f9060c8163c1191002b80028000c0a6e002d04118009407fe08450000800ac1cbe00d900a98326c03fa00ad066c81a84041f048506a6402b6108a00f303dd80bbc100e027b0107802b203fb0537041181a940dee03bb081880fba02a702ef01d480eac0766))
def a18 : List (Nat × Nat) := [(1,0x1fc0fd07c03c019e0c904c821c0f2058), (7,0x3fc1fa0ee06f034019e0cd063030416009c04c823810e040), (21,0x1fa0f8078033c19209904381fc0f2058), (38,0x9483e01c008404001e40ec06803081780b00550148090018005), (60,0x7f03e01e00e006b035016e0ae05602a013208703f81e40e206803081600ae03f01800bc052026), (67,0x7c03c01c20cf06482e016e0a804c821c0d0061), (75,0x2f015607c035810007903401840b0057029013c06e027), (86,0x10007f83f41f00f0068033c1920c606082a41440a004c824811c08a044021c1080790308160080034), (117,0x1e00e006b03241820ae054028011c08804001fc0e206803081780b005602a80a404c006), (121,0xd006482a013208703c81c40d2056), (146,0xfe07c038419e0c905b02d013208703f81e40ac034), (178,0x3e01c00a804001fc0f206803081600ae05001c00c0052026), (263,0x7f835c19e0c905b826410e056), (264,0x3f81f00cf06482a013208704001f80f206803081600ac05001c00c004c020), (269,0x1fa0d406603141780b805a8250108034), (271,0x8003f41f40f405e01f00c205d), (285,0xc105f02dc16a0ae050010005c02c), (317,0x7c03c01920b805b02b81500a004c823810e08003f81e40e206802c01580a0029), (327,0x7783ac1bc0d0067831811c04e), (341,0x1e00e006482e015c0a8051028013209604902280fe07903881a00c205802b80fc068028), (413,0x5b82640b403a01b007803801800b8048014006)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab016980b5c1eca01b90221805ec008e00a700f88010c08b2040d03778108401f60ed3019a83324060609b10184828bc147e09ba80bdc1e0c0d6a07f506958128c0ffe092b05ba826f411d20d0303fc819ec0a12005d037780be401b2013f00b3c146409760514809fc02a4078e038d04b280cac02730111064e403660e6207ef03f881094017b081b0181402ae0f0602e3016f826ea008303430020826f2000b0bcf026181324098e07ff07448128c106e0807042281fbc0fe607f103fa81a9c0d2e00050340803b401560823029d83394187a04df0398812cc06060ba90056c405c07e100ab835381a5c01da026f017780ffc0d3200a903bb81e0c004a09c1035080b8c08ae031305698122405a50035800182114000203ad01da80ec4114a069903538036c05e2003503c8802ac17420f850171808c41eaa08890350402ae00020003001a80eb40d4e03b1034c80bc4114a00db013780ed40946083701ff821140fde07ff03518380c08b60825029c83cfc00a60411017f811ec1da60863061280166099204e4801ac0eb40d4e03b1034c80bc4114a00db013780ed40ffe0e8901ff82f3c098e04c9026181a040f06000505d08009405c606a100bd83c82005b0489056940016106e0807042281ffc0d4600050015c1cc416ed0025817882f241741000580ad81a8a0007080701ff821140002002500028208c005a0003029b800ac015a0e5f00fe8326c055e07bb017d80164006a00f30043802ac07760c7f01f78202c106203db01e580f64017a0119035981a3c01b2023d036b404660fde07f503ff80c4c046e0f52806cc00c418620daf039c836c4087d00bd81dd8208c0fde07f303f8811dc091a048500a2819e41a6e00e7018280b140dda06db07a7832bc063100ab8001802b4000a0823029b800b403fa0c9b002c800d4010e08450000800ac055e00f3001280bec0f7603ff03f781ffc0d2e06810350802ac15760feb082a82cba010f080703f781fd40ffe0661018983d4c090a0f95027c8358200b310a5001280004000a002d0001800ac015a01fd015780bec0f760823029b8326c1cbe080701ff821140fde070f03f981fc40fea07ff078380c44079e0cd9070b819ac122a0bef03068189c0c7a065305008016c0d0203b701df82534069a09d3004382e7c028a0eed0508814b40dae00bd027e80a94049e023d06c683974185a0abd034f8059c166a0d6f00e3400d6004a00010002800b40006002b0056807f4055e02fb03dd8208c0a6e0c9b072f8201c07fe08450387804e403da00d901dd831fc07de080b041880f6c0796028d001a818fc0c5206ab030781a0c0cda06d701248093c0482005903ad834dc01ce0305035881ab4065e01910233836b4038e0b0307a681cec0eda0119021f825ac09aa099a802cc428c108a03ff0403800b4000a08230001802b41cbe00250000800ac03fa02af009c814dc193600d901dd831fc1016083101f780f2c051a02fb03dd807b4006a0683036b808fc0482023d012481fcc0c1e07f10314828b40cda063f01ec80f6c0fde070f03fa81ffc173e08eb071681c84157a00210396800cc122a105f018a80694099604d50267834ac027e073506c2801dc17ca005905078288c153d013f833682efc088606ad020c82124040e0b31028c80b2c027d01a583b080bec0f7601ed034181b5c049a0241012480a940c1e06ab031481114087e053104ae8213c043a073500d28361404f206ad003b8060c0eda077106168081c1612005903f483102006b002500028208c000600010016800ac015a01fd0157804e4108a03ff04038397c0a6e0c9b006c80eec18fe080b041880fbc0796028d01ec80f6c03da02fb03dd81c3c0ffe027700ef80a5c054202a501148387404720f7f001a810fc122a105f034540a3603da02fb023b81234028a075b007380c14065e0945049f80a8c049e01df0336807be063206ac80efc02ac129500d980f680bec0d2e068100558252c054602a5006c404e621460025000080014005a00030015802b403fa02af017d81eec10460537064d8397c100e03ff042281fbc0fe607f103fa818e41bee062103048194c0caa0651051680eec04ee0c7f01f78202c106203db01e580f640c9e072d00ef807bc173e08eb00a281b5c054a0249012780904051a0a71009c8135405b60735003b80164140a070304e98284c17c60ef505dc40b6e177e0443032d8106410920207028c80b0c027d013983dd81114087e095d009c821240cb605190103806660332013e80f7c1cb40f760d3700738197c0cb60319008c8081c032201e581248233a03bf0537032980eec18fe083103278208c07de03d901e58195404ee0c9b032881fbc1bee0e5f040380ffc108a070f03f981fc40fea07ff00f7825fc03ca01df00f5841040162004904698197c01f6016f016282e7c11d60145016d83584122a0317012a83b4c0826095d02308117409960d2b068180b8611060394816dc214c099e095d076940b1601ce0305010d40abe10460537064d8397c100e07ef03fa81ffc0d4a0dd903498199407760cd90390831fc07de06b7041880f6c079603d90018802ac0cfa002100288028c045206f7018983d4c090a023787ca813e41c8d0229805581fbc0e1e07f303f881fd40ffe0277064e8027c14e6091501958391c060a04cf043682e7c042f01450298407f6005a000504118000c015a0e5f029b80094100e0845000081fbc0fe607f103fa81ffc075203ab01d981a940ca6005b034b80bec03fa06a1022b80c4c1ea60dc9024283e54170604f9027d8256c12ae0e47015181d14171e04d3016283c04129901fd801280004000a03ab035280bec0f7603a9034b802b400b6065301d9800b410460003072f814dc100e03ff042281fbc0fe207ff04a580a8c054a0e1d006c81a04171e082b061380f5406ee03bd01db80efc17de0ebb07228054e028a095c806cc0bec0f760129073481b5a015b00050001814dc005a082300128201c07fe0845000081fbc0fe607f103fa81ffc0159) (ReplayFast.packedGroup 2 0x7f303f881fd4101e073100ad819240c6609ef030d81b440d6a06910516802a401b60783002380a1c184a02990175806dc036600ff04b280b5c0ede017b83cc834b2008f000305e78131c108a07ff0403820dc101e073100ad81a440f060e89035a8036c015207ef03fa837bc05e2026d0261812fc000200350002834ac099204a301ff81fc40082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d70020806dc11ba0075003d8027c193a073703d1829cc11560d2d03778002401f60a2f002180cdc16e900478178809b400060bcf02648131c0ffe0e89041b8201c108a) (ReplayFast.packedGroup 0 0x9808680444053202e3049082e1405a6))))
def a19 : List (Nat × Nat) := [(1,0xfd07c03c019e0c904c821c0f2058), (2,0x1fc0fd07c03c419e0c905c02d015209904381e40e0034), (4,0x1bb8afa14107f03e01e20ef07403801a00c906302e016c0b505702a4144099044021c10808003f81e40ec06e03001600ae04202080f807003701800bc044005), (18,0x3f818007f03c81b80c205702080f8070030), (21,0x38419e0b004c823811000d), (22,0x7f03e01cc0d806b833c18c0b604b01d80be056), (26,0x3f81fa0f806783241720a904c821c0f2058), (32,0x3c41920b8054821c0d2027), (35,0xfe07e83e019e0c906002a414009904381fc0f207003001600ae041), (44,0x8003c41d80e8068033c16006f), (67,0x1fe0cf06482d815c0a804c821c0ac028), (85,0x2fe0c005702000dc04101f00e005e026), (86,0x4001fc0c105e02e016c0b0057028013a03e), (94,0x3741980ac046822810800c), (108,0xdd06582b011a087), (140,0x7f83781ae0c905b02b8150099047021c0ac029), (156,0x14105b01e40ae03e01c00dc04c019), (159,0x1fa0c005e82e016c0b5052828013209604402000f205702080f806e026), (169,0x3fc1dc0db068033c19a0c605d027011c087), (179,0x3f41f40f4078837017807c), (189,0xddc57d05101ec0b404201e808803c01c), (204,0x14c06601f40d8061028013409400c), (239,0x17807c02000f2068030815c06e029), (242,0x17106602a00d805c028011005000c), (247,0x170078033016c08003881a006c02d), (267,0x2000ff07d03d81dc0cf05d027010e07e), (354,0x1fa0d406282f01700b504e8264108034), (368,0x7a03cc1a60bc05c02d4128034)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5000180ffc108a07ef03ff8102c08220ed3025782d6c099200170612807c4006900638136812b4074e06a0801ac194c074e0654800bc038405e207ef038781ffc04de0af3061280b940156012700f8829dc0cc20f73048a400160006080701ff82114000207ef038781fcc0fe207f503ff820dc09460e89001a8001400c600170411814ec19ca0731003b8333c1162007305ca82a8c127606a7034b81a040d460ba9084880f9404de07bb025880c3c103a04e5048a8130c14ea0f9107c581a8200ef07f3041b821140fe2080703fa833940a760823025180ffc0fde07ff02fb817fc0bb205f102d982dd4137a040d04698219c0ff20ed30195812c40852042104c38164c1762051702218239407e100178001800d4000a006303ff83a24094603ff0422800040fde0615000b81a640d0a06c90354809bc008e07bb004f8067c162202df0173807240e76099f01a1800c413790047825181ffc01da06c4800bc00140c2a0003001a8018c0ffe0e8902518201c07fe0845000081fbc0f220047035381ae40d2a00a9006b801dc0f760777004f82e84021a011100eb80a6403920d4104708005c0df2031307a980d041f110077825181ffc01da06fc8031c128c106e080701ff821140fde07f303f881fd4067a0ab7026383ddc0b4605dd02ed810fc1d8605e1082e4011e000a0791001a81ffc1d1200030251821140002004703bb8018c0d020683005483c6c04620f55002281a3a00c7084501ff8000c0946000500238027c0eee07bb03c881854006a07ff07448201c000207ef010c8038400ee069700f581acc08ae0f55018983d4c1c660341053a8176c206a08e90244819b4039201d700e98093c0202007b003182d4203d70889017382732013f07ff03028311200ef0005010c8011c0eee0791030a800d40ffe0e8900018128c100e03ff04228000404de00a9078d8027c00a6097f00f6807ac1eaa0bd1022d8137406e900478002800d4000604a301ff821140fde07ff0023801dc0d2200ed87018116c0a720c8d020880bfc0bb600ec803bc1ffc1d120003003b808e40d6a06b30412814e419090239803b8001404320615001a81ffc1d120003040380ffc04de009f010e81bd408ae031307a981224046f0341056940876108a045b0412811ec1e7d007780708001404320047001a81ffc1d120003025180ffc108a07ef003b81ad41c06045b029c80024082202ff005b803b612560ed2803bc09b401c20005010c81e440c2a0035000180ffc108a07f303f881fd4015200090324818cc13de061b0368828b4013e01b700d9803b41e360287039d81dbc05d60293003b834b403fb07a3016b403b6000600350002818540432026d004f806e4100e03ff0422806d4087e04c3002381fd4097e0d2b026d81374088600e10054800240f2204a303f781ffc00a6097f00f68010408b2092b0474802ac0dde0d030769819ec05ae041d017c83fea013f00a9007083c84184a004100554002604da061503ff8116c104a00088023c00140c2a07ff074480ffc108a0001034b81a040d46026f00548036c0432045b04128049400130f3f0029806e418490005801a81ffc1d1200030251820dc100e0845000081fbc0fe607f103fa82f3c098e000500048208c0a760da9067280eec187a04df04788011a0013000900008000c006a000505e78130c099204c703ff83a24094603ff04228071401da06c9035c81a540eee00a9006b81e0c1742010d00888075c05320017037c80c4c1c660f8903db8122408ea01c8800bc27b418e60705034a81e0c0d7200d7005481fcc0c3e07f1031b828b40daa064d03f781fd40ffe0921013b80104013e0075003d80284193a0a73000b81cf40f3e0329045583254037a06f28076c0024038a00010001800d4000a0bcf026181324098e07ff07448128c100e03ff042281fbc03fa06850354803b404de019f057980b7c05ce02eb0114808740d86031307a9838cc1f160a7503db811d400ea073b00e4408a60f02077f0474819ba043b06850076807140fde021d00188077c00ea0fd3039d80692043b0685007682f3c0946083703f781fc40ffe09bd047481fe414ea0075039e83e8c104a0ead05db407f6001201c500008000c006a000505e78130c099204bf026381ffc1d1204a3040380ffc108a07ef03f981fc40fea077700fe808741f0e06b3007081e0c08ae031307a9838cc206a0411053a81edc09120475023f8121c039203e700eb8074c174209b9003d802dc017203c7049582dd411d208ab019280c9c058a0d03033682fcc0716102b06c940876000607ff0744800d4179e04c7026480004000a000900fe81ddc038a04c3025182114043a068f022b838cc206a07b70244811d41ec5021d806d802a404de000303ff83a24006a0bcf026381324000200050004807f40eee01c50261812fc0946083701ff821140fde07f503c1827041f0a0f1900868044403ae02e3002081f2c170a02d3016b837341596007b004f80284036201ad00d780adc0fce072903bd81e8c0fc60755053983e2c0d9e02070681834cc066a092b062a82eac03c60c9504b4806541a010207828480e1c055a02b50042407f60eee01c50251820dc0fde07ff002281a0c01c2078304448009405be02e7005b802e4137a0a7507d3801d4034b073d04e64011604da01a700e2802a401b60c250012801140f0607890015c23a40cd1000980008000c006a000505e78131c0ffe0e890251820dc100e084503f781fcc0fe207f5001581bf40d6a06910004803b41046053b067280eec187a04df0023c1cc407e204b3080b80c0a00130003001581bf40ffe0e89035a809bc179e04c703488130c0992080703f781b1405e2000900548036c0dea0457018983d4c206a0a7502448010e015602d28015c20dc100e084503ff800ac02b5000981368000400060035000282f3c099204c703ff83a24094603ff042281fbc0fe607f103fa80bc4008e074f0412819241bde063304f78186c0da206b50348828b4015200db03c1800241381) (ReplayFast.packedGroup 2 0x49f053783b4c184a028702078132404460227014c80bac0522029d0150838540882010304e0826dc1a22074103a581dac0ede0773015d8035c14f209570019824541fb6031501888060c0c52060f03588055c01db015904e24035e0fde07f303f881fd40c720df7031081824003e0115051680504140e01330670401ce01c200010031802ec05e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3029c82094190a006303f880bc408b60845079f81fcc18920af903af8125408d20479017f808741c0600bb00028201c07fe07ef038781fd40ffe00e103c1801cc0936) (ReplayFast.packedGroup 0 0x99c12bc022b04c905ad401ce0002))))
def a20 : List (Nat × Nat) := [(2,0x1fc0fd07c033c1920a904c821c0f2058), (4,0x3f81fa0f807083401920c606002a413207f03c81c40dc06002c015c07c038), (11,0xfe07c03bc1ac0cf064830015c0a804c821c0fe07903701780b004902080e006e02f), (21,0xe805c02d415c0a904400b8058028), (26,0x1720a804c80d8068028), (33,0xfe06002b810007f03b01b80bc04101f00e005e026), (34,0xfe07c03a01800b805a82b815208803f81e40dc06102c015c082037), (35,0x1fa0f1068032418c0c005c02d415209904201c40c0040), (49,0x7f035817209903f81e40ee034), (57,0x1fc0fd07c038419e0c906002e415c09904381fc0f2070030016008202f), (59,0x3f41e20cf06483041700a904c821c0e2041), (79,0xf107403841a00c906302640e2061), (107,0xa603f41e20d0066032c1920a804e026410e06002e014009203a014007803800c), (118,0xfa03e01ec0d405a02b81540a603a00f007002400a), (138,0x4001e20ec074033c0e006f), (153,0x8003f41e20e8072833c0e006f), (210,0xb003800fe079030815c04000f), (245,0x3f81c008003f81e40dc06102b814007c020), (254,0x17e07f02000fe07603700f807602b), (259,0xfd07982d40f807b03901a80b403a01a00cc044012), (270,0x1fa0f8070833c1920c004c82000c005f), (276,0xe806002e016a0a9044010006202f), (283,0xfe07c03781b00d706302d81520a704b021c0ec056)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fd025681bec0d41019f84128116c0ffe0035032a82a8415620183817e8198202b302f1005483e1202670783007080bc40fde0e1502e0804cc016e01f105d0802ec0212029900258263c00660fda8099c17040f0600e1032980ca4062a03130188812b40cc2065500d38353c015201270090c3cf4174100178178800140006080701ff821140fde070f03f981fc40fea07ff000b8131c105a08990537801cc0c920def0319827bc0c3606d1033181c841a3a078d005b828ac18ce06b50137802ec010b095701a483dba00e70807042281fbc0fe207ff022d814e4189202ff05bb8375c0e6204b301814005e05e20005000181fbc0e1e07f503ff801cc002e069106f78198c0f060721005b8021414de00bb035a80c44122a034d05e68255c02120291013682704200e06f503a782aea0177026f00188255a010b0005000b8198c016e07ef03fa837bc0e42069103c1800040d46007301788000c100e03ff042281c3c0ffe0085035a80c44122a034b01a68048402b2026d00dc806d412ae043f00f8812fc08160d2b005d81d3c063a09c1008480144153a0021058c80f0c0cf500bb83ff821140cc603ff0178802dc0d220783038780c44122a034d03f781fd41bde072100ac809b412ae108f03778000c036a080700dc810fc097e07f3030d81fc40c660a2d000081a8c0da209ef0324802ec0266067a80acc1c3c0ffe0311048a80d340cc607ef03fa837bc0e420845037a8115c1c66048900f882cdc028304ff04ab404ce0e1e07ff018882454069607f5069582114100e000304198203c10020c8901e1812cc00ba034d005b81e0c05e203ff000081fbc0fe607f10136806e4036e01b300da8255c088601f1020683b4c01fe086701bf80e6c06d6033106088205c1a5a0851042481dbc0a2a09c1014c82e7202430017004281ad40e1e07ff018882454069a00050331802dc0fde07f506f781c840d220783007080bc400060845009081d3c101a09c1044c8042405c604c9002580b4c03e2026d0097c38cc0de90121800b802140d6a070f03ff80c44122a034d01a5800140cc600b7034880384000206a3003980bc40006080701ff821140fde07f303f881fd400ba00bb033d812cc10660c8902718203c097e04c90400834ac015602d30136809c40dea0457059b8121c0822047f040b83b4c023f08670585402ee0622005d037781c3c0ffe091501a6818cc0fe607f503688192413de0d1d05158198c016e07ef06f781c840f0602f101ff821140042072d067c8042413820773055d80cac0dea03090136828f401f609568042c0014002e0663005b81fbc0fea0def039081a440f0600010351801cc05e20003040380ffc108a070f03f881ffc04de003104ab807c4211e0e3302068102c0dde06f5008f80214037201b5021f8110c097e04c90261834ac014a00d7018882454073e00ff005d819ec106603c304078044e063a0394805dc1c3c0ffe0311048a8198c016e07ef03fa837bc0e420783000081a8c05e20021039682634078e00ba807fc1cc408420ed3043383324072e03c301814035e016e07ef038781fd40ffe0e4705c8829cc122900a583c180384022200a50051c25641381008583f781fd4002e0def03ff80014108a066301ff80bc4016e069103c1809bc0e42003104ab8423c0dde01f102068047c1c6600e1000081a8c00e600030403804f4014608990817820cc0cf60021039682634078e00bb040680212017707f9031981fcc0fea06d10324827bc1a3a0a2b005b81fbc1bde0721035180e7c19f20291051e832cc06120ad08051c0384099200ab0579402160dea06630018802dc0fde07f506f781c84100e084503ff82264205e083303fc819ec0042072d06418028c147a0c9d02004005e00e602f100028000c07fe0845000081fbc0e1e07f303f881fd40ffe0e03022d820940a720c49064283cfc043a02ff024a82be408d2075f000b81a040ca2063b0343818940c16068f034681a240f1a00b70136802140936049f053783b4c050e040f014c80bac05220297014d80a741c2a011303d881bec025e068307238048401b60f21048a803fc05aa031507eb81dac0ede096d03f081fb405710085805b81a0405e208450208804cc1da600db04328219c16160682800bc1fc405e20825022d821141e7e07f300018312415f2075f029c80bfc043a0c850701801cc000a03ff000081fbc0ffe00e1000b8126c093e0a6f07698103c1c2a00850144802ec028204ad061280a1c044602eb006b8142c136d014183c18209408b6070f03ff80c441542091503b980d340a99010380848012a01af0783007080bc4000a07ef038781fd40ffe06290307812b41c8e06b3035880a1c122a0299017580a84062a010304e0826dc03060f3b03b581dbc057600ec805dc0bc40caa066105508263c0ee6029904e040216000a07ef070a803840fe202f104128116c108a0f3f03f98000c18920af903af814e4092a0469017f80874100e03ff0137802a411ce0c25014381324044e0299014880a74088209c1061881d040ed6076f006b4005e01c202f100028000c07fe0845000081fbc0ffe040b020883b4c095e0865043382d6c099200170144802040266026d025682c2c0d410081832982c2c0ca9001780548005a00e702f100028000c100e03ff0422800040fde070f03f981fc40fea07ff005d801cc0d22064906f7818cc0c3606d103518198c01c207830390828b4074e06b50137800c412ae0a6f00f88078c03d2108f02068102c0dde031b0190824541c8e08530769832240cf600210641826340522008100608032419660cff077e809441e090073805d80bc4000a000301ff82114000207ef038781fcc0fe207f503ff8380c08b60825029c83124190a0f3f010e80bfc15f2075f0031801cc0d020651031d818940c16068f034680c34074e078d03418036c17ce0133024d829bc1c8e0287048a80a6405d60297015083f5c01fe02d5079d81fb4070a008503b581dbc14ad013384228102c082201f10769804cc1849) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2990440826640a3101b583c681e240c9d01b384128116c05e203ff042281ffc0d02065103c6802dc0366040b0537805640d06031101d381bec11460291056380a1c0d1e0271017e406ce0f1a05c100f880ca402b2019f818881a0a02670825022d80bc407fe084503ff803840f0601330205829bc02b2028905d0804240532028701388067c04da) (ReplayFast.packedGroup 1 0xdbc20b4182e0b7706eb8126c093e0a6f0398812c4096604ab069980c0c1752081b040c8126408ea01b500ac8037c01a6028906958063c0cda04ad057680a1c0726))))
def a21 : List (Nat × Nat) := [(11,0x1fc0fd07c033c1920c004c821c0fe07903801800b0041), (57,0x3f41e20ee070833c1920b004c821c0e0060), (64,0xfd07a02ec1700a805200d8068028), (66,0x3f81f00ee06783241800b605802bc150099047022010e08003f81e40ec06802c00e006e03001700a4010006), (81,0x140097030015c08003f81b808203e01c00c005e026), (82,0x26e0c005702000fe06e02080e005e026), (93,0xf805402000fe079034016007003701800bc052008), (107,0x4d81cc0cf06482d815c0a804c821c0fe07902080dc052026), (127,0xfd07a03501960c505c02d41640990468228108034), (129,0xa082a00d003801800a404c008), (137,0xf406c82f01700b50590284132034), (143,0xfd07a039418a0bb05c02dc16a034), (144,0x1ac0c003c81d80c205e02c015c08c04101f00e0060016), (151,0xe8070034019209904381800ac048), (153,0xfe07c03c41c20cf064830015009904381fc0f206102c010406802f), (160,0x1f00f706b82dc15008003c81a00b003801800a404c008), (172,0x1f00c003f81e40d006102c010406e030), (193,0xf6070833c1920a804c821c0ac028), (207,0x15c09904b821c06c02e), (217,0xf8078838419e0c906002b815009904381fc0f206102c010406802e), (218,0x5602a0082031), (219,0x2000fe07e83e01e20ee07083601a00cf06483181800af0540288140099047022811008704202000fe07903801840b004101a00b8040006)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31307a9838cc00660e15049c4012e04ce026d017881ddc016e09c100eb830ec021a0109007081e34108a01d3040380ffc0e1e07ff025681a840622091501a580d34019601c900e3806c403460bd100d780b3c088604bf046e801ec0096094503f9818640fe20631051681b3c0c8e03ff042281fd40ffe01f100f4810341a02019100ca81b6c01260a07020980fd4141a09fd04e88279c13aa09e104ec834641a2e09db04ef8275c13ca070104ff8283c0e0a0a0b05138204c00be09848065c18640d9e06310323802dc05e2077704e080434021200e103c681d1c0e7a07b3056580144177606db026482b3419020678805cc0bc4015200b7000b81ddc1382029905ec806cc03ae0c3b017180434021200e103c6800c4108a000300e980014100e03ff038781fd40ffe028b0143830840f96108f07198103401720311048a80d2c069a00cb00d38068c17a201af0323834040c6206cf030c8132404a20acb003d80b5c038e07a303f1808fa01970c3b04228074c100e03ff03f981fc40fea01c9049f826dc05a60747039e81ecc0f7e02c303f081f9c09920051057483aa411320441021f82dc40ef2072b03d181c141066048f08508204c0eba0a2d011c80fd4082a0d0301b281424046202ad00108297c032a0d44805cc0bc40eee09c100eb830ec031600e1031f81aac0d6606b100d38009404a2093f01118299c02ba012300c2402a6006201b3000b81ddc05e20005000180ffc108a000103f781ffc1bee06530069800d40caa07830188802a401b600b904558197c0196027f0136809c40cc20f95022b838cc1576089b024482f6c0f6e0809040680c240392090b08248226403ae094500c68066c0876011f8258810d20197084500028005c036607ff01ff800c401a600a9006d802e40caa070f018882454069600e10000800d40ca6077701788000c100e07f303f881fd401960457071982aec082207b7040682264097e04c90695807ac02d601b100d68110c08aa0b370427813dc17e6011f0681405ae173202d28065c001400020031001a8194c0ffe0655018882114002e01b301ff8034c015200db005c822ac0cbe070f048a80d2c0fde0a7703c1803840fe6060903f881884145a0659031c8000c03a6077701788201c0fea066100d3806dc0992022301128089c1132043f05b8820341066048f01928193c1022075d006082734127e073d03d981edc1166018d032d81034140e03f706708032c1baa01018086826e20183077701788075c054601dd008082b14198a00c100648096411820969064c83b7a01b7078303bb80bc413820ff1014c81edc050e0e3307f1402a600620005032a81c3c0ffe0311048a80d2c0002003501ff8034c0ca607ef06fb806cc002e077701788000c108a07f303f881fd4015200b9014180a041156065f007d8036c08ae0abb044d8104402f2080904068207c104203090485825f411320f0304a2812fc0cb60d2b025880fd41b7604350688805a6160e0bf2806dc1ffc108a03ff03f7837dc0caa031104558197c01f6070f048a80d2c14ee00d303c1803840fe6060903f881884145a0659031c8074c0eee02f1040381fd40cc201a7006d8102c081a01b702648089c1132043f05b8820341066048f01958193c1022075d01848032c1372010d00bb8075c02d6016904e68055c1166073d05038375419c101b780d380b4c03d6012b816f801d60e7a00748065c0f1c0cc201a703ff822ac01c2065503bb80bc4108a08990406820cc0656064f018480304019600c90503804ac0f5a07b302208237c0cb604b101fa81074082a0d03069580e040a2a087f01d2404ae0cc201a7032f818e403d6092d011383384087e0b710093c1d74091d00db80d3821140f6e01e100f38049c039201eb04d1807740992022301138260c087e0b7104608123c0eba0c988054c1ddc05e203ff03ff8270403ae0299005480a2c04da0271033083e5408ae048900bc80722015302f103bb8270403ae0c3b018881e0c0cb20639040380ffc108a07ef03f981ffc01520661022b838cc0822017907f78071c039208ab00d88197c08860455059b80574109e04f70683402a60f9602f103bb8270405c601d703c180384139a00250673804ac0446022503f3830120063084500018074c0366001703bb80bc4000a03ff000081ffc04de00a9006d806dc0f1a0159078c82e8403e201e300f48423c03ae02e30719830ec0062063b034381a340d1e025100d38009405aa04c90088c1f8401430a690115400c605e2077700548036c0f1a0ba100eb830ec07fe07ff0422810341c6602e300c580444021a010901378074c100e070f03f981fc40fea0031005080c44122a034b01d180e7c047a04c9057982374004a0acb003d80b5c170a01af06cd8191c1a02063103678071c0f4607e303f3808fe032a0968811ec00c405e20777061d81e3401b6026f04228074c17a208990220810fc16e201c9049f80b4c136e0833024781d1c0e7a07b303df8088c0fce081303ae8320c15d20ea903bc81cac0f4607050850828b404320a71011c80fd4082a0d0301b281424046204e7056681e9c1a09023985bc81b2c1a5900a1801880bc40eee0c3b03c68036c0152026f040380ffc108a07ef038781fc40fea0aa5006b802840eaa0853042c8130c0efa07eb076982f44087e0b7106408072405a609b7024781d1c0e7a022303d08204c19060ae901b281cac04620acd03d281e9c030a06ce8118c1cac0ce20c22810cc1a6c03db0acd0335406de036e065080e9c131c0373082d044c406de0152026f03bb80bc407fe070f03ff81e0c13820159078c8075c0372017900db80724139a031100d881984122a03a3059b406e60f9600a9017881ddc138201d703c1819640c7200db022c8115c0cbe0661012882734004a012b011180894180901b7840380ffc108a07ff00bc80724139a01b105e881984098603130569406ce002e07770178800140006080701ff82114000207ef038781fc40fea07ff022d820940a72013300d98131c036d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x166803dc123c10260a03068d8278c13d209eb04fb81c1400bf02a907544012e03ba01a701668017c0096043e802fc053c04420a8100c24012e08820b7102478204c14060d1b04f1827a413d609f703828063402ae0ea9009b8294a006700a9005b81e340366001703bb80bc4000a0003040382114000207ef03ff827040212029905ec802e40096) (ReplayFast.packedGroup 1 0x970a11034381e34100e07ef044c820341c1a00c905038283413a20a19002580b6400f60331049b828ac14520b610010c008400a1007b803d8211c109a))))
def a22 : List (Nat × Nat) := [(16,0x12805400e006002d0148098010005), (24,0x3f81fa0f8074033c1920c004c821c0fe0790380160082037), (25,0x3f81fa0f8074033c1920c004c821c0fe079038016008202f), (37,0x17a0afa17e0b084a01fc0fd07a03c41dc0e807003581a00cf06302f81780ae0540288138096049022810e08003f81f00ec07203801980c806102f01600ae05502080fc07a03a01c00b8052026011007802400a), (47,0x1c0c0fe07b03901980c805b), (58,0x9702b80dc05101f00c005e026), (61,0xc460fe07e83d01e20e006f835817807f03e01ec0e4066032017808403a), (80,0x3b80e407003781a80cc064027010805c022), (84,0x3f81fa0f8074033c1920c004c821c0fe0790380160082028), (96,0xb083e01ac0c005b82640fe07903b01a80d006603081600ae055021010407c03601800b404401e00c0048014006), (128,0x97830010007f02080f005e020), (136,0x3b80f607203801bc0cc064027010805c022), (143,0x7e83c41b80d0066832811804c), (147,0x3f81c00df06d03580bc01f), (149,0xbf82b80dc05101f00c005e026), (180,0x7e83e81e80ec06e036816a0a104c824811407c), (181,0x7f038010007f03b01b80c205e02c014007c020), (217,0x1fc0fd07c038419e0c9060026410e07f03c81c00b0041), (219,0x3f81c00ae04001fc0f207603701840ae03e01800bc04c020), (220,0x3f41e20ee074034015e070), (233,0x3f41e20e8068033c15e070), (246,0xb405601c80d406602100d00520250110048014006), (268,0x5a02b00e406a03300d00520250110048014006), (280,0x1580aa03901a80cc06401d00b0056022)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x9700d500728073c05ce01d303478069c0fe6060b03f881894145a063b03fa8285c0095
def a23 : List (Nat × Nat) := [(37,0x6120b083f81fa0f407883b81d00e006b034019e0c605e02a013809604382000fe07c03b01c80e006603201840b005502080fc07a03801700a404c01e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2135 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2135 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2135 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2135 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2135 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2135 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 40, outRef (384+i.val) < 2135 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 424) : outRef (i) < 2135 ∧ newAt (outRef (i)) = (i) := by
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
  · by_cases hp3_5 : i < 320
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hp5_6 : i < 384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 424 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 424 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 424 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 424 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 424 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 424 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 424 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 424 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 424 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 424 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 424 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 424 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 424 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 424 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 424 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 424 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 424 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 424 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 424 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 424 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 424 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 424 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 424 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 424 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 424 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 424 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 424 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 424 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 424 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 424 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 424 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 424 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 424 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 23, newAt (2112+i.val) < 424 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2135) : newAt (i) < 424 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7541
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7541 < 424 := by omega
    have rr := routeEq (i-7541) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7541+(i-7541) by omega]
    change Replay.Sat f (wantedMask (i-7541))
    rw [ne]
    exact good _
