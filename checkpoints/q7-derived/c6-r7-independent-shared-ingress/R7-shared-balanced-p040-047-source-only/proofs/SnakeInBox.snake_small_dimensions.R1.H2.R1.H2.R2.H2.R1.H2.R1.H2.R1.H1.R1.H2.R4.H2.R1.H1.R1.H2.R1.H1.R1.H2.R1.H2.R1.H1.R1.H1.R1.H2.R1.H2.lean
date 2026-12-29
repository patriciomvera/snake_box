import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x6a9259f5adac84661488a2851947f35391fbac126db541a96d4ad63a58358c3f11eea3e87402f817ca2d85f630f181a3b11ca8dd46e08992c62204ab8874438950d5001580b411c47b04591ce114089a388e203553719538b765bf0fa812409455d07b03c81e00ed else 0x82a4244302267133019427d05bd7a6bb35c3ad7d65200501880642ebd5cf4ee643df31a18ce7ba6329f01902e627301ef58cce536eb1e0d6e6f0d3c32e09700dd36e91e096e4dc977029e1d7e70f53a2959b86e52533b941b61ae0d64a4e4b025862e625a52d05c4) else (if page < 3 then 0x3e2c97a4b11f13c7478cf2478d8f647a677b1e89ca1ca272e7338a79cbe2932f439945366cb2ead804d9cb432f62b46c4f5fdaeed66c1d491c49e24b42761384c2260c61e12f096d7eebdb59903e1fd8ff08123fd20241763003ad8c345f62f917b8a88d922a5140 else (if page < 4 then 0xd816bc35cdad0680b451a1ed06682b4d297f50b5f1c9d192f26c938b25aa14ca4937c9a173abaa8fe2e7172eba48fac7e57374f25d347e1734ba58fb2a85526a91a532a4a961b16d80ebdf59e845432ca1a7208639c8a19271dabe3d6498a6e12573e249566d7260 else 0x7b0d01e817b37d9aeccb633b04d7d6bcb5a53cc77ebbe5deaf1078a3c49e2cf11a7a3c6ddb33c6af3bb9e78b4dfac06cd3663b2cd8fec63607af9d78eb45d5939d7604e967373a1760ce6673f3a39cd4e8a73ce8173d39fdcf6defac4b7d6956df3abe6cc363db17))) else (if page < 7 then (if page < 6 then 0xc5f62f528f7334be25eee5f8d746ba35522f6e9b742456dcf6e648cdb9717e76ebac1a94d4c6b43569cf8e7873bc0edff0bc1820b905c7ee3c53e2b915c70036d0bff5ff494640e039c0320035ce803d59e011569ae66ce7671b36d99ec87635b05d69cfb9e84f3e else 0xc236127085848c22b901c7ce3c745638dd12e886c93659c0ae026a3351dac6d626b0df4584cc2761f30d2fbecb1658637efbd7dd657e372fb58db59d2d4d676b4c5a32ec57617c1bdf5ef575f7c0c83defef78ad7c82e412ec49f74fc281d400aaec77aaab188aac) else (if page < 8 then 0x85a673e15b739b9c6726e6f9c5835dbcade1070837e6d60dd9b3cd961fdf8efcf7e4c04e02d011c9ec06202998480cc05730b9837b4e4bf2eaf727b5e4c1ee198cc973c15e08f21793bc79e52f24c2ebcb1e4d91cc2f64632cb91acb23ad7088ecec25610f08f841 else (if page < 9 then 0xd08d04b0eda41d06e93b41fa3f9e94f470cd863d00e1927d1865d1b680346ba02d1a4e9e6b93459a74d1b06182fceb60cb05b831ce94b865972d5966cc33027816c096703021814cde6897449a23d0948aa4571d48e0c71af8b9babe266de335763886c4562239ce else 0xd0f6a0f4f3a87a82d44b267511c99545f271a17a8b64d34e9936d4253a69cb920c91d3ee9fd91fa81649b411922d02e9b323d925c9269f69af4bca5dd2ea9a98fac7ce3ff3d18f7c7de7931f18fdcf3620e8c5464a4952474ab3f7a09e83b481a0ca06d05b0f3410)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xb3c59deced675b39da074b9a5dcd0ea26c6362db1cd8ef32da58ccd6666bc15f1af9e94b4a7a81d4ae606bab5d8aeed75ebb95dfacd5662b2b597cbc65ef487a45d235616b2596acb4e8ef2d1a3ac9e557eaa955baacd55eaef942d0fd5d7437a7aabce882aeda7b else 0x9b0cb9f445a09926e7eb3d9179ced44cb389086cd8411734cfd6ccebd4b328f0875b65c1c9595cca564a18a4b5fc81aaef1d78d54a662f11b46d9c0c96c6ff4544da1ed1368db4bda66d3ad0d685b425a0ad179a7cd466a73599aacd6e9934cda8dcd7ea3b53367a) else (if page < 13 then 0x7fbbfd5fe8ff27f8bf91fbefdd7ee3f6dfaede2551aa31500a7b528a8cd21490939b9c90e467213901c7ce3c71d38e1c58e2870137d1bc8dd26e62af9578ab3a9fb446a7acf9a9cd4d579753159cd4b561eacba86a836a0a9d7a78a5ee9868fd3fed2a4f5748fa3c else (if page < 14 then 0x5802be55c29da4ec27453929c34e0a70137a9b94d4a68933c9954c6d8551648af45722b224e8aa454a2a114e8a550ba28ac1c4fb27b93da58a4f389013c5f624f027793b89d84eab068f12a494381e08f025863be8dfc47c776fae1dc0edc76c3b3ab7c6522af004 else 0x873c3961c70cb864c30a17503781a40ce06102d7d13e85f38f957c53e25f0af807beb891c46e1b70d385dc2ae147093841c16e0a6c13605af8d786bbb5d5ae4d716b7b5b5ad6d66604b019804bf55f82fb57d4be25f0af6d7aebc35deac8163cb18588ac2d614b02))) else (if page < 17 then (if page < 16 then 0x26412ec95835320a93389724aa25407a03ca43c214106482e0d906b83501941ca11407903c21cb0e4871823a0f313a052c26a10c06f833b6e7b63dafd7d2a3f51ea13d08e83f3279934c826372b995c4ad255f2ab90c485a429210905c81e35b1ac8d3c69234319f else 0x6ae464d5a5192a6e25e215090b489a4492234a5ac1538a9694ac8c74f0631b2888f0477e4a124f8edc0c5aaed56692a94149cb6c512b1898c2a374502178dc27783bb1ee4f713c97749f34f2879127a13b49cd29169fa1ada6286242a0da06bc35721c10b4836352) else (if page < 18 then 0xc78e3c322d915c7664ab2538eec8a60fb07b836c1d61cef75807c035edaf0d98ebd55ea2fe9871bd35fbf0cf861bd2e166fe77f1bf65faee8793fc456216f937bbbf45f66f6b7e0b8d5c62f857b7b61db06f537a7bb55cd2e4b723b8cdc56dd76c2b965c6ee18d5d else (if page < 19 then 0x90bcc26a4fbd1f5472620d761355a7ee76c01467e33c9678a9f4fb656b52990ec88643f1cb8e8c73e7631cd9d7d3969c31a3a6dc6867074d5a69c5d6a034eda6ed3467d7455a4dd25e86b3bd9ddcff67f73b7a0bd0567733f790dc856637219956c85e55731593e else 0xbc58b4e650c0ca90c86a85d3472a058b83232ba8d811a1b0678a3c4d7d6ea3208aaac60eea8fa359126daf1ea0dbc810157d2fc8312dd022283e85f333acd4ece5242937186c3de35e8fe4d72a0a8052771c4c6bb360964274857d50c64022106af96bd558839558))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0xcf51f8ea8e3058950c79de578a40e51ca7b006617f0bf03271b28d8b699684172288b40d6286836f7001c70637faa722fa9c76794ca54cdd1c7adbcabd0d20ea9c689d3c5de8588645961623179a62e50fa875395730aa6b16f8b69ed1b494f2b869aee7a481e286 else 0x272811c2b549d724a26d1347b33b93b75b553bb897c4c68f947db196dcb6e1b6ddb56d9f6c5b5e01da2d5bd828b5bf2e1eaa63983f7006d43280800d58651805276159f794c44033fb366593a8460002baea94891bfbd8d8a2e8478eaa9bdde6fec405ab7aa81249) else (if page < 23 then 0xa2fc38047cb281cb93e5e8a696b9432703252d604996491d4435362444d8807ff0a69dbd71b5f7b21a53d2f45daae94476a06890444221d1088824400e387183881c3006127e077221911c8883d11488a403541a70d606901160840408228110087046023410a39d else (if page < 24 then 0x461114cdd82296393378d38c735e4ae3cb857843bd8ca2d4004598f0dcc5c31fa6deb1c191d212bc6acda818bdd63ab1b11bc3f767d2d5c92123a6dc2e7dbd343130197c8bfd4b76cecfcd83d209ae7ba71f548ee80da9092b4df195ab7c9b6e05b39ca97ca42eec else 0xbc434bd4c8faf89aaf357aabfd60fb006a6f53d5e7412ac4f06869aa37c0fd54503e8665f899484b7bea5f1ef90a278df19c4a4d50158d24651c51850c6ceccbdfa243ea2e1c350a2c2966ac64398930f9eac10e251d08dc1fc5915d0bcedf7820fb8180a54450bd))) else (if page < 27 then (if page < 26 then 0x2ba3954d7c7b6625dd2981b4cd418add2a8cd2b695491c12cd29a1550aebd167499ca7d5870bfbbe559913f2b3ebbdb0a1b5ce4b3cfb0c1b2164c2e70798d27702960c1dc2e6b2c6272a8062512d8855592d9a27abb9118d99975a29f9fecdbf45c54eb34e8643a7 else 0x885dd5e8a209e091ad576eb0fab704b3adf8597ae6a8b2ab4d305dd4b41884adc7fc4e4de46db21712041000cd2668b786f28d3c405345584682a368de32250b547e88c1ca403080914fb05022ae0dcd5447de5106e54f8455a57c85b8c8e5a3123892b8959fc577) else (if page < 28 then 0x6dd8a9316575c3a45c2e23d8b1c56c775ef6f7944abdea0550288bb4a5315d6905bfc2fc470d6e869430054f8d49b05c0190175ebb85ae4f2b6a45d4ae808c918491e1d593603772490a7e96ae6b125512cdab3ca9f6de380243c6a213ed279cf1d1c21d64e9ba8f else (if page < 29 then 0x73eb4a064b6dbbe84f3ec8cc2fb6fa7818ec6859645934d0c46d49a5966c946ac157a8a546b1ba73f1a32db573f27eb958152334c54486d92607134c986f1201307f08aa8cf09de099233cd452aa4eec77ad32b34b379f5815a68eb7b8f540d732f177d4bca2b2d8 else 0x8fdb6fda42098047b7081bd103553c4906f49b831ec4107cc35f11804b4a3f9494a455898635f95949a2eccc596686be340c4e656df511c652655515ab808e21dc0352fcc0ba5043b601b00dc7dd851d2e4a376ec03901c16549e34a15979cbd6bc15c89393a96dc)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x466e20444b4c7c1c1d8487c582c411f70e84de4593201cfbf26457fa90ec8f01c7e6d5361d569a49c330985a64d87d830e1f910ca47b489bbedfb6fc279ca1949ba4ca2d207211b86e9a8cce925f01827a15730f9080c9c249c12487f96f8136639a6901bc0d0dde else 0x7b2ccb552c0998f6d00d4c23d434c5c509a8516bab05758d6c039929826d26a235f3817815017fb3f49592a848c668321582b0e95e2b091794649739b02266531c4f7b9a0fd4bf188124aa98c81a5c62a5ea98cba54db48d00ae6f9e45fd9f106ae16b3a656d02b5) else (if page < 33 then 0x7155be2e24335430368c5312789fa2d44640c54492b03985c95b928ac321bc6b2b938a54d3ed7ec263961c0e410539aa61b44874aa4c3287d331dc0b8c688e6c446bd1b357f333173ca8e18c075ea64396ab423767402e629a28529454a1e8810eb891586cc7d50f else (if page < 34 then 0x7339844cb46019c94d50fef4187f703721b8a698620920492e66a0f4be0df13968ceb1a914cd8660507b4fc52835cb4486982d8bbf6da5613cbcc5972cb44986cb62639a57a770f3261a76ef3419335e254db14c518ebf9413899d6bcbffa01d00fb303d6134aebb else 0x33b137a0f139c19b41ee68307c67397fc46667733a82745bee5d30f187cfcacc865a21d4c9659a0684a398b2bfa65ab2dcbcccc37f7b39a8354d051383e81a206002880a81f62e005b047cc430c685a9808d6c692aa5bd00c44614092cb699b036f3f897d4c34607))) else (if page < 37 then (if page < 36 then 0x32cb4394bca6c7be43f4cb66161e9b945f2660021599f43a62130ea9fe46e03712bc149597223263199cd964e98324192a23858f01d1b5cfe92c9056017ccb82f430998ddd512b33fed988168c5f1721f48c740bc862ca4250528f6752145ae623c23eccc014e81e else 0xe83f5239cbba9e946ecb7f3d08e36710b9add46eadf37b97dcbdde57273a7fc9ee3d727783fd59e1ef28789dccae18f233a4dc82e1a7215c98eaf265ae155f6aec59fae215cae8ba9032f8a4ccbd9d02e2da0e52ac51db5d5cc5839d33db1edaa441b728d9bca636) else (if page < 38 then 0xe46ee5781dc72e09ef3b9fdcebe25f4fb895d4ce17f4e7927c52e6c731b76dc76e6af18f891d2de5074cb8b3d52e227117875c39e12f3138dfc5edd66f5f925d04e89f417987d09e85f28b761b7be04f4af791d45e2070cb937d0ae9bf20f86dd40e0d7087a4fc66 else (if page < 39 then 0xdccefa36ffc0fe386e5fa59c16ea8edfb9b3b7ce7a733f999c2ae8b738fa69b8bdc1ee33747be2e5df2b396bb91e7d6e03ad1b85de0f187a49cb8e8ff577a25c17dc573cf9e5d3ae8674db8b7b9ae38f1af84dc5ce20f03370fd38e7af063729c19e3af4d7867d55 else 0x75a77d3b93e7773c39dfb98))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x2604003d22410403c0660520bb17a1f81b80720f70c20651410021df0fe07e12f1961830bc0320781ad61d0c609a09f09101301c03003807c08901d0f119503a2251b506701b29f2880432d317b1f42a024020f1500230591ee133003193010 else 0x6a12d0330f007b0a30530ec1a80a010012a2e903102e09902215203b0ab05f0290370950150a81762b704620b0580e90170420e20cf0c104109e26101120e06f00d01f1131dd0060f802b02103508e3f75b905102009831209b05c07a10e1b6) else (if page < 3 then 0xed06e02f2831660472515a088a4aa1031173213322a159104d11609727b17c04e1640c31bd19f17f06905e2f116d1ac29610157b2d40710340a21802e623f0a715e08a16b0810ae08c24919011109214904815108401908d0ca01600b00e05a else (if page < 4 then 0xb20b90870490fa0820680000050010040c007f0800ea1b40c408f0eb0f20a40e810820602501a2b602c21d0091b728a1ca08508600c12b0da0ba0180aa0360c50880fd01214d00805003f12606c06d04b01407900a04c1050241d600703e07d else 0x6b2120ce0ad1791620281fc26d12e13613021e0f31e60b60a52a500f12c05b0a60cd0831af02a0dc02702d04f056)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x673047a3a368563e1b34b58989a3e898e41c5e9c604e427414d518818fdcec4031bc9a4729c7c301d08b990cd82fa0ccec90f348ae0086204a8dc4131dc4d061141eef5010b9ecf8 else 0x798ad801a3d90990258fc7e3f1f8f8cd371f2aaf996cc8f1fd48f9090e4611f8fc7e3f1f35a8e3e43852000a618fc023f1f3c8e090cf80aa95ec66547df8895d18e3f1f07178b43e) else (if page < 3 then 0x8fc7e3e271bb65fd1f8fc3e3f1f8fbfe3f1f8fa42371f3635e3e664ac261ceb3d2663e76101663f1f22084e04656c7cd11f8fa2c3f1f7712d0a8f8fa4c32d47eb75bc8783be922f2 else (if page < 4 then 0x8f8b1a71f8fbee3e4f1947e3f1f88bb02e7c8fc7d7e7876bc4c0ea8fc7e3f1f8f9763f1f8fc7e3f048fb6a3f1f8fc7e3f1f8fc7e3f1f2e472111f8fa123f1f8f889aaef540c4b6f4 else 0x8fc7e3f1f8fc7e3f1f8fc523f1f01c7e3f1315454fd0b6d9d23f1f8fb363f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f5a2ba3f1f2947d191f8f9063f1f8fc7e3ee98fc7d8a3b5ac7d3c75))) else (if page < 7 then (if page < 6 then 0x52c7e3eab060da351f8f9963f1f8fc7e3f1f8fc7d431f4947e3f1f8faee3ea98fc663f1f8fa523f1f8fc7e3f1f8fc7e3f1f8f9b910078fc7da31f8fc7d151f8fc7e3f1f8fc7c5f1f else 0x8fc7d4f1f8fc7e3e347090026f08fc7e3f1f8347c48a08fc7e3e778fc7e3f1f8fc7e3f1f5347e3f1f8fc7e3f1f8f8a42d1f00c7e3e8d8fc7e3f1f8fc7e3f1f8fc7e3f1f1447e3e98) else (if page < 8 then 0x8fc7e3f178fc7e3e358fc7e3e0b8fc7e3f1f8f8123f1f8fc7e3f1f8fc423f1f8fc7e3f1f16c7ca31f8fc7e3f1f8fb0e3f1f8fc7e3f1f8fc7e3f1f8fb7e3f1f8fc7e3f1f8fc7e3f1f else (if page < 9 then 0x4b47e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7c283c8fc7e3f1f8fc49c71f8fc7e3f1f8fc7e3f1f8fc763f1f0415a3f1f3147e3f1f8fba23f1f8fc7e3f1f else 0x8fc7e3f1f5647e3f1f8fc7e3f1f8fc7e3f1f8fc7e2d1f8fc7e3f1f8fc7e3f1f8fc7cb11f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7d731f8fc7e3f1f8fc7d1d1f8fc7e3f1f8fc7e3e09)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x8fc7e3f1f8fc7e3f1f323963f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e1b1f8fc7d620a0847e3f1f8fc7e3f1f8fa7e3f1f8fc7e3f1f8fc7e3f1f8fb823e0f8fc7e3f1f5e47e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7d451f8fc7e3f1f8fc7ce71f8fa5e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3e9c06c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f) else (if page < 13 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8faca3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7d671f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f9163f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else (if page < 14 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f))) else (if page < 17 then (if page < 16 then 0x8fc7e3f1f8fc7e3f1f2547e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f) else (if page < 18 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else (if page < 19 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fada3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f4ec7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f) else (if page < 23 then 0x8fc7e3f1f8fc7c931f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3eb88fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7d611f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else (if page < 24 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7c471f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f))) else (if page < 27 then (if page < 26 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f) else (if page < 28 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else (if page < 29 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f) else (if page < 33 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else (if page < 34 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fade3f1f8fc7e3f1f8fc7e3f1f))) else (if page < 37 then (if page < 36 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f) else (if page < 38 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else (if page < 39 then 0x8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f else 0x47e3f1f8fc7e3f1f))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xee03f01b80cff01b80cc04f35096cd42533405a01d007803801a80c80493405a01d007803801a80c80293405a01d007003501900900293405a01d007803801a8090029d406a033012f501e80d4067e80d406602599849e640b203900e806c033011004acc0e6035019d980dc06a033e603701a80ce5e129de02f015809e5a1299602b00d803c01800b405400c9602b00d803c01800b404800cad03680b404b2a03500e805c02c01580880152803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a007002901300900112805401a007003001480980112805401a00700300148090011520690148097480c4052025a9014809c04ba4052027012d380dc04e007ce037017809f7017809c00f9c06e029013ee029013801ef014809c00fb80bc052027928456480a403200b00500250110012480a403200d005802501100129406a025002e501a80b404b4a0290128017280d4052025d4052025002da0290128017501680a404be40b203900ccc81640320099902c80840333205900c8056640b201900bd701b807c02fb807c02e0078a02500a801c00c00540240048a02500a803400c00540240049502a80d402b2a05500a80165406a015002d501a805400ba807402a005,0xec00e920e650e4f0e390dd50d710d0d0ca90c7b0c4d0c200c0a0ba60b770b480b1a0b040ad60ac00a5c09f809c909650901089d083907d50771070d06de06b006810653062405f605c9059b056e0541051404fe049a0436040703d903aa037c034f032202f502c702980269023a020b01dd01b0014c00e800b9008a005b002d0000) else (0x1920590248117240b2049023d1818c06602b012008e04200363813c08e007ce04f023801e880c4032015009004502100132813408a005c502a813408b4109bd0426b41097d0425b41094d0010004101f00f007003001050018008002080f807003001050018008002080f007003001060810407e021c105f810407f3e05f010007e03a01b00b803d7e07f01f80dff80fc06e01fbf01f80dc05ffc07e037017fe037017807ff01d80dc05ffc08203f00fff02080fc05f7e04101f80dff810407e0378203f01b807e080fc06e02f8203f01d80def40fa03d01afd01e80d403bf407a035016de81f408203dfa04101e8076f408203d016fd02080f405b7a04101e80d7e810407a0358203d01a8076080f406a02dfa03d01d80d7e810407a03bb903c80e40537207902080e7c8104072019f204101c80a7c80e406a029f204101c80d6e40f203901bf901c80dc053e408203901bf901c80dc06b37097cdc2533605b01d807c03801b80c804d3605b01d8070037019009802d3605b01d807c03801b809802d6e037019805edc06e033013f701b80cc04fb80cc04e017,0xccd0c9e0c6f0c0b0bdc0bae0b4a0b1c0aed0ad70ac10aab0a950a7f0a1b09b70953092408f5089108620834080507d707aa077d074f072106f206c406960668063a060b05dd05af05800552052304f504c60498046a043c040e03e003b103820354032602f802ca029b026d023f021101fb01e50181011d00b9008a005b002d0000)) else (if page < 3 then (0x30817c09e01ffe06102f813f0817c0b604fdd03e817409bf40ba04d00efd02e815409bf40c205d00ee102e813403bf40c205d026fd02e816c09bf40c205d02de102e816c09b020790308167c8164092019d903c81840b3e40c205900cf90308164093e40b205500cf902c8154093e40c205902af902c815c033e40b2057024f903081640afe40b205702ad5c283e40ee05902bd581ac07602f015c0a404600b7903a81640ab740b205500ad3c29b4f0a0d3c26b4f094d3819c06e02f014009e04a02353819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc09e047de05f027811f7813c09600fbe04f025803f7817c09e04bde04f025811ef813c096047a685069a137a684a6980cc03601700a004d0250112980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc036017009a04a0220032980cc03601700a004d0220033340da04d022ed02e81340974a06501a80b404e02581080159605b027812f2c09e04d025eb02781340976c09e04d025f90348164093920590248027240d2059024e481640a2049,0xd520d240cf60cc80c990c6b0c3d0c0f0be10bb30b850b570b290afa0acc0a9d0a6f0a410a1309e509b70989095b092d08ff08e908bb0857082907fb07e507cf07b907a3073f06db0677061305e405b60588055a052c04fe04d004ba04a4048e042a03c6036202fe029a0236020701d901750146011700e900bb008d005e002f0000) else (if page < 4 then (0xb88506e2135b884bee2129b802000e206e03601a00a0030b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030f103881a4063e207103681a7c41de071037db81dc07003781a80cc04e0177781fc0de04ffe06f02780bff81bc0d604fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813fb40da04d016f681f40da02ded03e81b409bf40da04d016ed032813405bf40da065016fd036819409bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bb40d604d016fd03681ac05bf40da06b026f481e40d2029f207103480a7c81a40ca029f20710348197c81a40ce029f2071034819ec214db08506c2137b084a6c00e004001840bc05c0280083840c2059010f081840b2051e103081740b3840ba059010f081840be059c205f02c80870817c0ba059af8496bc0de03f017c0b4056027007b7c0fe05f027ef81fc0be057df02f815c09f7c0ae04f00fff02f815c09ffc0be05b02bef81840be04f,0xc6c0c560c400c2a0c140bb00b4c0ae80a840a2009f109c20993092f090008d208a408750847081807ea07bc078e075f0730070106d306a506770649061a05ec05bd058f05610533050504d704a8047a044c041e03f003c203ac03960380036a030602d702a80279024b021c01ee01c001aa0146011700e800b9008b005d002f0000) else (0x1fe07f03780fffc0fe06f02fff81fc0f605fbe85e6fa171be8586fa14dbe8506fa137be84d6fa129be03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03a01b00b803cfa07502e80f7e81d40da03d8103e817407b0207d03680f7e81ec0ba03dfa07b03a81b6040fa07b01ede81f407e03d81c80d405a01d7d81f40f605bfb03f81f40f7fc0fa07b01dff03e81ec0b7fc0fa07b035ff03e81ec0e7790b8de42c3790abde429f790a6de42837909bde426b79094de01f008003c81d80e806801c7c81e40d2059f206902c80e7e410207902cc081e40d2059f903c81d40b3e40ea05901cf903a81a40b30207903a8167e40f207702cf903b81a40b30207903b8167c81dc0ea059f703c81dc06fe40ee06701bff03c81dc06fe40ee07301bf903a819406bea07d03c81d7e81e40ea035fa07903a8197c81d40e6035fa07903a81cee2161b8853ee214d,0xaf50ac60a970a680a520a3c0a260a1009fa09e409ce09b8095408f0088c082807fa07cc079d076e0740071206e3067f0650062105f305c5059705690553053d0527051104fb04e504cf04b904a3043f041003e203b303840355032702f902ca029b026d023e021001e101b301850157012900fa00cc009e00700042002c00160000)))) else (if page < 7 then (if page < 6 then (0xe9054829c14b720a905382979816c0ae053828810c026e705b829c10f5e0a7043809ea414e087013db82a414e087e705782a414fc80b405602a014a0a20127202d01500a505102100496a0a504280979415a0a5042da82b414a085a9052821404bca0a90528216d41520a5042d682a414a025ad054829410b6a0ad0548297701780a004e825011801cd805c028013209604a02236014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e414209900cdc826412e019a104c825c033720a104c825ee413209704aeb826412e017d705b826412fae09904b821edc132097043cf826412e087d405a027012a09204200535413209500ada826412a015d505a826412baa09904a82175413a09904ada8274132095ce057027811e08a043003b3015809c046822810800cc4052025011808804280120208103c8106040f2071020c0410207d03cc081f40f20418103e81e40e30207f03c8106040fe079038c081fc0fa079bf85f6fe179bf85c6fe161bf853efe14dbf8506fe129bf03f810007f03d01d80dc05ebf03f810007f03d01d80bc03ebf03f810007f03b01b80bc03e,0xd940d650d360ce00cb10c820c530c240bf50b9f0b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a2094c08f608a0084a07f4079e076f0740071106e206b306840655062605f705c805720543051404e504b604870458040203ac0356032602f702c702980269023a020b01dc01c601b0019a0184016e01580142012c00c800640000) else (0x3041720b504cfc82e416e099b905b82a4133820b905b8266e416e0b504cfb02f81700b7059025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0b905b80dfdc1720b7053df82e416e037b905b82cc06fe80b805a82c814809401a7a02f01700b50520250069ea0bd05a80d6f416a0b301af902e81680b30510248065e40ba05b02cc1440920197982dc166033bb05b82cc067e60b505980cfb817c0b005782a814c08ebe05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef05f82bc11fde0af05380befc15e0a7017f782fc15e0a7ef05782ac11f7e0af055823ebc1560a7017f782bc1560a7af055829c11f7e0af055829ef01600ad055029011802cec05e02c015a0aa05200b3b01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802ced056823405b7a0ad04680b7b417a0ad046f682b414a08dbd056829411b5a0ab04680b7b415a0ab046f682f415a0abbd05682ac11b5a0ab0528236bc15a0ab015f582bc15a0abbb05782b4157d00b805802a414c0a40445c02c01520a60520220051d00b005482981480880147402e01600a90530220051d00b805802a41480880147482e4152029e905c82c4153d20a905280a7a41720a9052f482a414e029,0xf1a0eeb0ebc0e8d0e5e0e2f0dd90d830d2d0cfe0ccf0ca00c710c1b0bc50b960b670b110abb0a8c0a5d0a2e09d80982092c08d608800851082207f307c4079507660737070806d906aa065405fe05a8055204fc04cd049e046f0440041103e203b303840355032602f702c80299024301ed0197014100eb00bc008d005e002f0000)) else (if page < 8 then (0x6b833c18e047e706b833c18f920c7043811f9c1920c7043eb832418e087e706b832418f9e0c9063821f5c19e0c9063ea831410a045e506a831410baa0cd0628217941920c5022ea832418a045e506a832418b9a0c906281179419a0c9062ea83341920c580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02c01400408003041780b805802800810106082c40830106082e4083820b90588106020c105c82c6020c105e81070417a0b9020c041820bd05cc041820bf020e082fc17204180830417e0b9c105f82f41737e0b705780fffc17e0bb057ff82fc1760b7ff06082fc07f820bf05780fffc1820bf057e082fc17603fff06082fc177820bf05d82bff01800bd05d02d013803cfc06002f41740ac04e00f3f417a09d01efe82f415a03dbd056827407bfa0bd05a80f6f416a0ad01ede82d415a09dfd06082f407b820bd05680f7f41820bd056e082f415a09dc105e82d415bfa0bd05d82d70417a0bb056e082f41760b5f806002e416c0b405400e3e41720a904ce082e4132039f906082e4133820b90548267e41720b504cdc82d4152099,0xcdb0cac0c7d0c4e0c1f0bf00bc10b920b630b340b050ad60aa70a780a490a1a09eb09bc0965090f08b808610831080107d207a207720743071306e306b406840655062605f705c80599056a053b050c04dd04ae0458040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170011a00eb00bc008d005e002f0000) else (if page < 9 then (0x1fe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833ffc1c20df06df0837c1b60cfe106f836c1aff80e006e836819809c02e7e03741b40d406602700b9fa0dd06a8277741aa0cd04efe83741aa0cde106e833413bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0dd06d8357841ba0db066f083741b60d5d906482640b3ec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adee0d7063825f7c1ae0c704bfb837c1ae0c7f706b834c12fae0d3063825f7c1ae0d304bef835c1a60c7f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054d506282540abea0d50628257d41ba0d504aee835418a095f506e835418baa0d30628257741aa0d304aee83541a60c5f306d83541a7e60d706a834f6c1ae0d5069ff83bc1be0cfde068033c1940c6047013bb81a00cf065031811c04eec06e034019a0ca0620133b01a00cd065031011804cec06e034019a0c404601337419a0c5046f6837419a0c5cd065831411bba0cd0658317ac1b60cb025f403601a00c90630310111b00d006483181880880247403601a00c90630220091d00d806803241880880246f835c19e0c7,0xea50e760e470e180de90dba0d8b0d5c0d2d0cd70c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a4d09f709a1094b08f508c6089708680839080a07db07ac0756070006aa0654062505f605c705980569053a050b04dc04ad047e044f042003ca0374031e02c802720243021401e501b60187013100db0085002f0000) else (0xf107783b41a30107883bc1dbe20ef07683a6020ff07883bff81de0ea073033815c06eff07782bc0dffe0ef06782bfc41de0af037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce06ff1077839c15ffe0f1077839fc41de0eb057c041fa0f1076fe03c01da0ea07203300d9f80ed07503901980ac0367e83b419a0adfd076839415be20ed05681b7c41da0cd036f883b419a0adfd07883b40dbfa0f107682b7f41e20ed066f883b41ca0adf1076839419bfa0f10768397b41d60cd056fe83b41d60adf107683ac15bfa0f107683afe81dc0ec075832815406af807803a41cc0e406401a3e01e00e90730390150068f807483981c80c805401a3a41920a9034fc83a41920a9f10748324153f20f107482a7e41e20e9064f483941920a9f10748394153e20e90728327a41ce0c9054f883a41ce0a9f1074839c1930007083781b80d80680283841bc0dc06c03401400608003841b80d806802800c10107083440c3c20dd0688186020e106f8377f81be0da06b033813c05eff06f835c0bffe0df06b833ffc1be0db06bef836c1ae0cfe106f827c0bffe0e106f817ffc1c20df04ff0837c19e05f,0xd740d450d150ce60cb60c600c310c020bd30ba40b750b460b170ae80ab90a8a0a5b0a2b09d5097f0950092108f208c3089408650836080707d807a9077a074b071c06ed06be0668061205bc05660537050804d904aa047b044c041d03ee03bf03900361030a02b4025d022d01fe01ce01780149011a00eb00bc008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0f707781fffc1ee0ef06fff83ec1de0df8083fc1be0bf8083fc1ee0ef8003f41f40f407603700f90007e83e81e80ec05e01f3f41ba0bd03efe83d417a07d8083f41ba0bd8083f41da0dd8083f41ea0bdfd07d83d417bf80fb07903a81b40ba03d7f83ec1d607bff07d83cc0f7fe0fb079836ffc1fa0fb06dff83f41f60ebff07e83ec1e70007c83d81e80e806c02e3e41d20b903cc041f20b903cc041f20e903cfc83dc172079f907b83a40f30107c83dc0f3fc0f807b83c81cc0d603b7f03e01ee0f207302d80edf00f707903981ac0b603b7f03e01ee0e606b02d80edee0e706b82dffc1ee0d705bff83dc1ce0d7ff07b83cc1affe0f907b835ff01f00f50790390168074fd07a83540ebfa0f506a82d7e41ea0d505afe83e41ea0d5f5079835416bfa0f50798356000f107703b01d00d00584001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e10107883a40e30107883a41630107883b41a3e20ed07481c7c41da0e9068c041e20ed074c041e20ef038c041e20ef068f883bc1d20718083c41de0e9,0xee70e900e390de20d8b0d350d060cd70ca80c780c480bf10b9a0b6b0b3c0b0c0adc0aac0a7d0a2709f809c9099a096b093c090d08b608870857082707f807c90799074306ed06970641061205e305b405850556050004d104a204730444041503e6038f033802e2028b023401dd01ad017d014d011e00ef00bf008f005f00300000) else (0x75c0add502a74c1a5cf06773c09dcd06672c195cb025724191c902471c18dc7023714189c5022704181c10206fc17dbf01f6f4179bd01e6e4071b705b6dc06db505a6cc165af0576bc05dad0166ac155ab0156a4151a705369c04da50526940499900c65c12d9700b6541299500a4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e03681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83541a80d306903301960ca4041fc0fc07c03c01c00808083f81f80f807803001010107f03f01f00e00600202020fc07c03c01c00c00404041e20e1040c041e20e1060c041f20e1060c041fa0e1060c041fa0f1060c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9070c041fe0f9078c041fe0fd060c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e,0x1363134d13371321130b12f512df12c912b3129d12871271125b1245122f1219120311ed11d711c111ab1195117f11691153113d1127111110fb10e510cf10b910a3108d10771061104b1035101f10090ff30dfb0c030a0b0813061b042303cc0375031e02c7029702670237020701d701a701770147011700e700b7008700570000)) else (if page < 13 then (0x7c83841820790308107dc1c20c103b8184083e20e106081c40c2041ef07083040de061020f6838418206d03081078419a0c10308134083ee0c906081dc092041f106483040e2049020f7832418206f0248107b41920c10368124083c20c5060818408a041f906082d40f204101afc83c415207903880a7e41920a903c8124053f20c105481e4082029c906082a4092041014e582cc15204b01980a7c415a0a903880b4053f20c105281e4082025c90608294092041012fc837c13207902f8067e418209903c8104033ee0c104c81dc082019f106082640e204100cf7830413206f0208067b41820990368104033d20c104c81a4082019df06082640be04100cee830413205d0208067241820990248104033f20bf04c81e407e019c105a826408203500ce082cc13204101980670415209902080a4033f20a704c81e404e019c1052826408202500ceb830412a057020805724182095024810402bf20a904a81e4052015804201008203fe0feff81fbfa0fcfd83ebf607afc83e3ee076fa83d3ea074f881c3de0eef781bbda0ecf681b3d20e8f481a3c20e0f08183be05eee8373ba05cec8363ae0d6,0xd470cfe0cb50c6c0c230bda0b910b480aff0ab60a6d0a2409db09920949090008b7086e082507dc0793074a070106b8066f062605dd0594054b050204b90470042703de0395034c030302ba02710228021101fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 14 then (0x1900ac02400b3001580400165a02b006802cfe05401f8051f80a803e00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051800a802000a2d81500360145a02a0068028ae05400b8051580a801600a3f014607cfc03e008f800c0023d602b008f3809c023c8051812320090023c0020008ed806c023b401a008eb805c023a805180a2a0050023fc04981f3f00f8013e0030004f580ac013d404981533809c013c8049812320090013c0049810300080013b601b004ed0068013ae017004ea0050013fc04581f3f00f800bf004581c380116060e0030002f580ac00bd404581533809c00bcc045813320116048c8024002f00116040b601b002ed006800bae017002ea005000bff07e83c40fe07d038fd83c419607b038812fe41be0c903c817c093fe0f106081fc0e2041,0x9f909ca099b096c093d090e08df08b008810852082307f407c5079607670738070906da06b80696067406520630060e05ec05ca05a8058605640542052004fe04dc04ba0498047604540432041003ee03cc03aa0388036603440322030002de02bc029a027802560234021201f001ce01ac018a01680146012400db009200490000) else (0xfe06401f8091f80c803e0123c01900700246b03200ac048d406401500919c0c802701233019004c0247e01f0087c0060021eb01580879c04e021e40120087fc0c003f0103f018007c0207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c00240103f816c07e01b7e02d80f8036f005b01c006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b5b010c06d800b602000dbf816807e01a7e02d00f8034f005a01c0069c00b403000d35816805601a6a02d00a8034ce05a0138069980b402600d32016804801a5a010c069800b402000d2d816803601a7f02b80fc02efc05701f005de00ae03800bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c0176402b809002eae02180bb0015c0400175b02b806c02eb405700d005dfc0ac03f00b3f015807c0167802b00e002ce00560180059ac0ac02b00b3501580540166602b009802c,0xb580b290afa0acb0a9c0a6d0a3e0a0f09ed09cb09a9098709650936090708d808a9087a084b081c07ed07be078f07600731070206d306a406750646061705f505c6059705680539050a04db04ac047d044e041f03fd03ce039f03700341031202e302b402850256022701f801d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 17 then (if page < 16 then (0x28803f1007c200ff004f80363c01f3c05e00f9e01f007de01f007cf007801ef007801e3401b3405a00d9a01d006da01d006cd0068016d0068017a00d002d2009002d2009003c7013801e7007801ee00f003c7004801e7004801ee009003c501280162805400b0e00785002c3002c600598016c00bc08ddf7e8bcf698b27fc0fc03f01f3f81e007e0387e03c00f8070fe07001f80c1f80e003e0183c01c00700307f03580fc056fc06b01f00ade00d6038015b801ac06002b7f03500fc054fc06a01f00a9e00d40380153801a806002a6b03500ac054fe06701f809df80ce03e013bc019c0700277003380c004ed6067015809da80ce02a013bf819807e0267e03300f804cf006601c0099c00cc0300133581980560266a03300a804c,0x8de08ca08b708a408930882086d084c082b080b07ea07ca07b50794077307530732071206f306d306b30692067206530632061205f305d205b1059c058705730560054e053d0525050d04f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1dc0e6033f606b025ef03580af781ac097ec0da06bde067013e9033811f2811404bd40ca025da065012e90328097681a40cbe6073eb035f3819f940cbec0b604bf605f02ddf02d812f881840a3c40a204dc2051026f1028813f0814409f4409e04da6043f603b019fe03b019f102080c7880c40530406202982031016e202d014f101880be080c405f880bc0532808f0810404304042019c202100ec101080770808403f0404201fdb02ddd80ee7c03f3a01db601da6013cc0275009e88146c406342021a2031a2021c404344013880261004d1006e200d8401ba009,0x6dd06bc069b067a06590638061705f605d505b4059305720551053c0527051204fd04dc04bb049a047904580437041603f503d403c0039f037f035e033d031c02fb02db02ba02990279026602450224020301e201c101a0018b01760161014c01380124011100ff00ea00d500c000ac009800850071005e004b0037002400110000)) else (if page < 18 then (0x1e20b1054e082c4153e20b1056e082c415b620ad054f882c415f820b1057d882bc153620af056f08284133820a104cd082741334209f04cef82fc13fba09d046ee827412b7a09d04ace825411bb40ba04f027012408adb05ded822eec117b6093bb04fcf822e7c127b609dbb04ece822e7c13ba6093b3049cb824e54127a00b00500238118088d1058e88286c4143a208da1046e8823e8411f1e08dcf057823f3c11e087af047821f3415a08dad04e82373411a085ad04682172c1175608bc904c82271c14e087c704b821e9c12e087c7047821e5c11e087c505282171411a085a3043c9821e2c10fec0e6033,0x761073f071d06fb06d906b7069506730651062f060d05eb05c905a7058505630541051f04fd04b4049f048a04750460044b04360421040c03f703e203cd03b803a3038e03790330031b030602f102dc02c702b2029d0288026602440222020001de01bc019a01850170014e012c010a00e800c600a400820060004b003600210000) else (if page < 19 then (0x9402a00d003801a80c0052005bf03f810007f03b01b80c204f01f7f83d81b60d806b835412c05680030417c0bb05802b41400409602b00d803c01a80c005a0290067603841aa0d0066832411804cdd06c03541a00c90630254110048f106482e01600a905182236016e0a004c8250110018f106482a414c0a404400a3fc1fa0de06d835c1aa0ca02d7203501980c804201100480140060025c01e008003f81c40d004f0185c01e008003e81c40d004d0187e82c015a0aa05202300590007883b01a00b003c81a4053700b00518220051ee0f3059fd83dc1e7d60cb055f783ac157da0eb055f3831c14fee0e7053f7839c14fde0e7063f4839c14fd20e7063fb83a41cfde0e9073f6839414bea0ed072f4839414bd20e5062fa83a41cbda0e9072f9828fcc1d7e60e7f3072f383977c1b60cbdf06d834fec1ba0dbdf06e836fc41c20d1f10688327841a20c9f10688337841a20cdd10668327c41a20cfe1068833f4419e0c9d10678337ec1760abbb05982afec17e0bbbf05d82aefc1760b3bd05d82aef41760b3bf05e82efc41820b1,0xc7c0c180ba70b440ae00a6f0a0c099c094608f0089a083707bb075706f3069d063905fd05db05b90597057505530531050f04ed04cb04a9048704650443042103ff03dd03bb039903770362034d03380323030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0xda06082fc16e09c049022ad015007403400f007003501800a40480140046b0218108056ae043021005de008604201c33810c084027700218108060ff06c035c1a40c604b015b5016809c04a82100290007e83e81e80f106a83340f99e0c905302581100870036a0218108054cc04302100997105701b807c030017809801d6808604200d3f01800b401e80770016807d01e8077f41f00f407803b01c00dc06002f010007cd006682b41520a004702232418e08702b013bf41f20f107603a01a00b00384001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e6072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c194026812f341920b0056828011c088c004302100815808604200b3a01b00d006482e01600a9044021c090028ff06d030417e09c049022ba01700b505682a4110028fb06f82fc1380920455c419806c02e014009a0440067703781a00c6057023809c02eff06082f01700b00500103501920b804c825811007902c8100031a00b0050022c111d00d5068032418c0880245301980a803601700a004401400323c10e04e0175c01e00c804001b80d005002400c38419209904b0250110018fe07802000fe07603881b80d005e02800f8061fc0ce04001fc0ec06e02f014009e04601f003a640f305b81c80740360198088025fe0ee06082c015e0a604700ba820ac03600f006002d0120033e41c20b804c8258110018a6033019006c02e01400900440066a83241700b504c8258110018f907882e01520a604400a3c01c008103c8106a010c0840145b0218108036e106482e01320960440063601aa0c105a828013208800c7f02d810007f03b017809e03801b80bc052016a0828c10007902ccd816c07602080e006e02f013005bc41920a30147d02f81780bb05902aba01be0d806b83401920970440123601ae0b705a826412808800c7e83d01b60d806b8354128054ff07883b01d00d005801c2500a803400e00600290120037f41e20ee0740340160070,0x172016ca1633160415d515a61577154814f214a9144513ef13c01391132d12fe12c2128611fc11a6116a11070f020eac0e7d0e4e0dc40d6e0d180ccf0c6b0c080bb20b350af90aa30a320a030992093c08a5080e079d073a06d60680060f05ac0556051a04eb04bc04660403036c032f02be028f024601d60173011000ba00560000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x1fe0fd06d835c1aa0caa0030010007d02080e005a0208003c41d80cf05802bc0e17105401a00700300148090011d00d806483181880489402a00d003801b80bc052008a083f010007d03a01b00b803cda06082fc15e09c049022bf810007f03b01c40bc04f02080f80780380107883841bc0d80608183741aa06102ed101aa0c9032015009004502100130015008002080f007003701800bc0520240044d41800ac054020008203c01c00bc05a02901200232418c0af053025810e006ec07083541a00cd0460214099d80dc06a834019a08c0428133541780b805a82c8148034ec05d82c015a0a404600b24c0c0033010006c02e013801a680b403e81e407803501480900297007801fc0e206c0340140061f80f007203301780b0056829011806c0166c03541700a004c822010a018e407002d01580a5042018006b6808403a01100780380120050018009fc0fa07b033019008402200f007002400ae406a03301900b404201d008803c01c009002bc41dc0e807083041600709602b00d803c01680a8049da0ea072033017a0b504e81b2000ff07983b81b60d703f7683a017c0b005782b41520a604380b8051fe0f907883b81a00b005481c2800c0040010407c03c01c7f838417c0a004f826410e01eda06082f416a09e049022afc0f1077837c15e08003f81d80bc03ea9052828810c08401a8097fc1e20ec074034016007903480a6e00f0060828c0fa06803080c30414607d03881b6f20fc04001f40e806c02e00f2f20b603b00f8070037013005a9c0ce03881780a004f02300be5e0b603b00f8070037013005be41d00d50668324110048fd06d030417a09e049022ae00f003881b00d005002780c005f0007083781a00c905002640c10007083601aa0d0062828012a060b8051828013209603c81840b3e20a302080fc06f0007e83c41a00ad03c81a4053e20c905c02a4147f20c905c02c01520a3fd06e81840bbae0c905b82a414009900c5000f206102080f8078029be03f010007d03a017009a041016fb03781b60d806b835418c056fa06f03701b60d206566030417a0bb04e02341140840064a40a00300100038018008,0x1889184017dc1785172116d81674161015ba152314da14ab143a13a312fe12a8124511e2118c113610d210610ffd0f730f100ead0e310da80d120cbc0c650c020bab0b210abe0a670a0409ae093008da086a080607ca07660702069e063a05e4058e051d04b9044803e503a90345030902c00291023b01e40173011000c700570000) else (0xb24569049004ab4022810800a0025680450218014006e060ea07303900d406603264c31182d806d798b7a0a20115d02d382880456f0b4e09e00f5a62be8270039930c460ba01d6222fc82d0069b1c1b405ad3c67506401233b8320091c08dda0e00306ef0700183b583f00f9bb8d8fb18d3fa78cef928c47888bf77e0ba3690afb5a010c0840030012e20ac05401b00d003c01680a404c024d405a027012a08402a80d682050018008001c00c0045f01f808003e81d00c204d01e00b6f80fc04001f40e8061026810405b0007f83c41d80cf05801c2fc0fe04001fc0fa07603701980c806102f017408402200f00480154006002000fe04101c00bc04145021008802400a0030013c41920b8054829805179060020008203c01c00c00413f021008802400a0030012000ff07e83d01d80bb05681f2580ac036013408203501800b40493405a02a414a0a204302100e803c01c00d40297c0bb05802bc15a0a604700ba800c004001040700350168083901680a80528288108035014ca419806c02e014009a0440067e030010007d03c81b00b804101a80c0041fa0f405c02d415a0a904a00d2e00f003f81f40e206c02800bee20e004001840bc05c0280082500a803400e006a02d0148023f01d80c005a02c015a0a404e023007802c8003fc1e20e806802bc0e17b03901a80cc064021008b701820ad0500274129fb03f81f7f016808003e81d00d805c01e00e006a02400a5801c008003f81ec0de06102e0140041d80dc066832818804ce605b02a014e0a204300dc0537107e02000fa07403601700797007802000e206c03401400834006001f408203e01c00c0041dc0be05e02c015e0ad055029005c02cff07e83c41dc0e805802b40e1dc0de067832818c04e,0x141013de139f1360130712d512a31271123f120d11db11a911841152112d10fb10d610b110991081106910511039102110090fca0f4c0ef60e9f0e2e0dbd0d660c8d0c290bd20b890b250ace0a6a09f9096108fe089a083707d3074906e60682061e05ba053004d9048204390416037f030102b8025501f1018d012900ac00490000)) else (if page < 23 then (0xe106d83601ae0d506802800c1f00f007203601a00c906202a01100680244a015006801c00dc060029003f602f01600ad0520214059f40e406a03301900b404201e80d404401e009002bf016807903a804efc0fe04001fc0fa07603701ac07dae0c905c028013208804380635c1920af054826410f7007802000fe071034014005fae0c6053027c1100870037a03701b60d806b8354128054b882100880350148050018008002cd816c07f03b00e006e02f014805b8016a0a503000a404bf80f007203301780b005682900d804d006ec035c1820b704c8220031b00d5066832418c0880247703041760b005782b411c02ea0030010004101e00dc060020b404d02100e804401e0090034014006dc05e02b414009d04a0072980cc03601700a004d02200b7f010c08403e7f021810807ea704200a004f520a7042009e6412e08400bc0418208103ccc8224091fa0ed036dbc0e406a0330190084022a381c80d406603201080454503901a80cc064021008a5607203501980c80420114940e406a03301900840228a81c80d406603201080454b02d00e803c01c009002a8a05a01d00780380120054940b403a00f007002400a8a816807401e00e004801525021008802400a0030012e20e603b01b80d0067023009a7810805e02200f804802000f805802800e006002000b3704f017807c02000f805801d7904f017807c02000f805801d4104f017807c02000f805801d7904e017007802000e80500197102800c004000e0060022c2050018008001c00c00458410c046013005801c008003d3c10c046013005801c008003de410c046013005801c008003d0410c046013005801c008003dc41080440120050018008002cd41080440120050018008002ca41080440120050018008002d841080440120050018008002d3c1080440120050018008002d341080440120050018008002de41080440120050018008002dfc1080440120050018008002d041080440120050018008002d7c049022802400a,0x16e0167d15f3158f15391496145a13e91386133d12d91283122011af113e10f5106b10150fbf0f5c0ef80e7c0e260dc20d930d640d350d060cd70ca70c850c630c0c0bb50b5e0b070ab00a590a0209ab095408fd08a608420791072d06c90665060105aa055304ef048b042703c3035f02fb0297023301cf016b010700a3003f0000) else (if page < 24 then (0x4b015807102680f006002d0125702a00fe06e03400dc06002f014806401d2805401a006e02f01480669c0ce03701780a004f013801efc0fe04001fc0e205e02b80dc05ff00f004001e40e807103601a00ae05001c00c36016e0a9050026410e018bf03f810007f03b01c40bc037017ff03b81800b605802bc14c09e04701fc06e02ea603300e205c028013408802da703380dc050027811803e017d706a834c17409e04e02481152c05601f40d8030016809003b28056829410a06801c00c0052008c405682a412808c0440216c902481140840090028009f80d606601c40da056be03f010007f03e81d00cc06402e010806a033012808803c01c009002ad815007f03b01a007003701780a402c008bc05802b414808c03e81b409bb301b80d6fc0fe06f82000fe07602780dc05f4e06701fc0bc050027811805ff80ce06601c40da04ee106f833c17409c049022bb01780b0056822c059c20df03f817f2011e04e02400bafc0fe07782000fe07602f00dc05f7e07f02000fe07602f013c06e02fb805802b41520a604400a004b4c06601f40ea06c028013408803d0065c01e007f03c81c40d004f0187602fc1780bb05802b414802ca703380fe050027812808c00eee070835c19e0c9047013af00f804001fc0fa07903400dc06b7007802000fa071034014005b7807c02e410007903b01a00aa035e106c03541a00c105f82e415e0870306b030417205601a0063041720ae01a00b8031820b901b00d0031f00f007483901920c6057825810e068f405f82f01760b805a8250069fc0df06d035811e08702f5f02f41600af056829811c08d0177703581a00ca06302380ac04efc07802040fe079bc03e010007903a01a00ae038da06082f81700b5058028013c0920450102d414a08604200a404b4406a82140c805402401140852c06402b00d804d02400f006a030014e402dc14e048014809ef00f805c81fc0fa07903b01a006bf80f807203701b00d506202d012807402a5e01f00b904001f40f207603400d6f00f804001fc0f207403400dc06b8807203501980c805402401140840220025e01f008003c81d80e806800cde01f008003e81e40ec06801a80a6680b403e81e407803501680a40297c07e037410007d03a01c409a03c,0x19bf195b18d1187a181617a5170e16b8164715b0154c14e81485142113b0135a130112b811d2114810e510c210510fed0fa40f4e0f050ed60e9a0e290db80d550cd70c730c100bac0b560ae50a810a100993094a090108c5084807e5078f071f06bc0680061c0592054904e50467041e03ad032302b2024101b7015300e200710000) else (0x3fc1fa0fb04f027012408acc02600c7141680a8052828806a0298003b41820be05802b414008d0206602e011007902c8130093fe0f106082c015e0ad04681c008002e80030417c0b005782b414c0a0047023408002e8003c41dc0b005782b414c08d03800bbb81da0b005782b414c08e04680ba000f1077034017c0bd05802bc15a08e03800ba000f107583401600af05681c2000f107703ac1a00b005681c3fc1e20e806082c015e0ad038010005dd00d806a83401920880240116000fd07d03b01aa0bc03e6a82b4152099044021408be20b80548290110069018f402c015a0a90530220050025b404201d008803c01c00d4048014006002000bfe0f107603a01820b005781c2a010806802200e00600290120050018008002db02180ec04601f00e006e02600b00380100078003fc1820bc0578280081f40f607a03cc1a40b2a704200dc04f0007f83681820bc05802801380920450103e41c20d806803041520a004902280c00408003841b00d006082e01600a004902280c0040ff070836019e0c10500183d81c80d4066032012c08403a01100780380120057f03c00fe07d03b01c40d005e02780f80617007801fc0f207102780c0053e20c905c02a41480880147f03f01f60df05d02ac0fe07dee06d834019e0c6047013bb01b60d0066831011804c9402a00d003501800a404c0089402a00d003701a80bc052008ddc0c805d012007401cee06402f81600aa047012005d0007c83841b80d004c8182000da06082f015e0a004e0248114040d0058029c14008c043d6804500a40140098003841b00d506682800c12c07e83201820bd0388134090035014c001e20ee07603a00e17007883bc10007103601a001b69c1b40c805d0278091e00ac04001f40e2068028010405a0240067f83c41d00cf06081c3a41900a90348123c015c0a803f81e40e205001b80bc0532e05701b807c03001780a400f2805401a006a030014806400be00b604001fc0ec071034014007003701780a402dc20d8068030410c08403881b40c002dbf03f80fe07d03b01b80bc03e8003041780bb05802ac1400409402a00d003701800a4032007d706482dc15e088043d68045002800c004bc05a02c015a0aa054028812a08c01a80b00532c06402f41520a504281c409a048,0x1a0219ac198a193418c3186d17f0175816da166a15d2156e150a148d142a13d3137d132712c4122d11ca1133109c10450ffc0fcd0f420eb80e200dca0d270c9d0c390be30b800b2a0ad40a700a0c09c0095d09060888083f080007a9072b06e1067d063105a7055e052204a5044103dd033902bc025801f401900147010800710000)))) else (if page < 27 then (if page < 26 then (0x5040bc037017808003e016bf03f810007f03e81cc0bc03e01bf083741aa0c9062826412c08800c5801c008003081700a004f010007fb817c0a30176783241820af0500230111820b1043021005df00d805c024811408604201c40d36007002000fe06102e013c0417c07e02000fa074030813406a02d8003c41d00cf05802bc0e14c07883b415a05c0268110063e00c002080c7fc1c20cf06302bc09d680ad054829410807402200f007003500a0030010005f00648300082031fc07c03c01c20dc06c035c1a00c005002000c1f80f807803841b80d806803001400800307f83cc1dc0de06b82f80fc07bff07e83d81dc0de05f01fbd81bc0d806b835418c0ba04e026412408a02b5a82b41520a604c8220051d60cb05802bc14c08e0177803b817c0b0054821c0e002eff06f02bc14009f04b023a000ff07d03d81bc0af03f7c82c01520a60520220051fa0bb05802bc15a0a404600b3681740a104c8248115fe0b005782a814c08e01750018008002080ec07003701ad0018008002080f007603801be4a2d2828813a03a011007bfc1e20b705802bc14c08e0175d82e016a0ab05202500690007f83d81dc0be055827813809204501fb8419209904a02200ae03700bcd816c07601f00e006e00f003f0835c132094044021c031ae0cf05b82a4110087cd064831410c054a703380dc06b02f013c09a0469302980cc036017009c00dd80bc05a82c015a08501678833c17c0af05300bbf41e20ee06802c00f2069014ca01e20e906480e00600290130022c98320091e20d8064831015208802470307801c3441880a404a0216700c205c02800f006001d00a0038018008cc05e829411a08a9702b80d603e01800bc04c00ea001f40c204101f00f0070030e106482e013209604a0223741a80b404a8248108014a003000fe07102080e006e03001050018007d02080dc06002f0100067fc1e20e106c033c1400608003c41d60d005801e40d2029a003000f206102080f80700308003fc1c20d806802e813c09204682280c15a02500a805282280d003801b80c005200a,0x17b7176016ef167f160e15df1589154d14dd1479140813b1134d131e12d5122411e8115110c71064100e0f770f210ecb0e680e120dbb0d650d020cb90c630bff0b9b0b420adf0a8909fe099b093708e10898085c07f807a1074b0702069f062e060905b3058e055204c8048c042803c4036e031802a7023601e0017c0118008d0000) else (0xf106c032418c0a90440123c41a00cd056828011c0888003841ae0cf06482800c10805002200bc05a024010005001c008002ca015007903400d4060029002f883ac1780b005782b414802ced4703f707383541920c604b022010e048fd06a82b414009d042fe83601aa0d206202500a9ae0d505c0280132094044021e6c0b603f81d807603801b80d402de00e004081f40f3f00f003e81e40ec071034014006a02d014fc83c41dc0ec06802c00e14c06601f40d605c0278134063fe0f106002dc10e04001880bbd01b80d706a8310128054ff07582f81600af056823805d6208604200b80590007f83d81c20de06082f80fc07b03081068c0c0059fc078033014603da0030010007d02080f806e035b605401fc0f206801c00dc05e02900b00228010105e82000fa04101c00c0041fc08003f81d80dc05e02080f80780380180083f81e00c004001fc0ec07103701a00bc04101f00e0061fc0c004001fc0ec06e02f014408203e01c00c2e20fc04001f40e806c02e010406bfa0da05e82b413c0920455c028c063fc0c004001fc0ec06e02f010407c0380180082800f106002e41520a304c8200061fe0b0051823805d6007002000fe07d030813c09a020d806a82d41520a004c80637c1ae0cf05d027012408af906c03401920c60548123b01780ad0550290059460409401a007003501680a404c0089a02d00fa07401c00d405a02900a4a015003801a80b40520260045e415006801c00d4060029002ca41fc08003f81e80ec06e02f6601b00b8050026811006002000700300115005002680e006a03001680a404c02000700233810c06e02f014009e04601300580100078003f41e20e806682c00e12c05601f40d803501680a40193405a01dc0e803801b80d404e02400a7e03e01e00c1051826409a03c01af083740fa05d9481840a0030016807401c0089b02d807603801b80d405e02600b6b835419e0c904c821810804c0244a015007903400dc05e0290047a036c1b00d506202500a9ae0d5067833419209902474035c19e0c904c81235c132097043021006d7007802c014608e04001b009e030a082780bc04f01f008003e016,0x188c183617e0178916ff169b1638162015b01567151114ae143d14011377132112bd125a120411a1116510da10b8107c10180f8e0f1d0e860dd50d3e0ccd0c770c550bbe0b4d0b110aa00a4a09f4099e0955094008dc086b080707a3073f06b5061e0594053d04d9045b03eb03bc035802e70277021301bd0167011e00d500640000)) else (if page < 28 then (0x5d02d81680b304380dc06b80080027812408203801b80bc04000c0047e83c81e20ed073028ba01b00d506983401920c604a82237715f414405a02100e804401e00e74035c1aa0cd064828812408a043f403601ae0d506482881420920450123fc1e40f10778390145fe0fb07303901b60a2da067033019608a0278137f81f00f006081a00c00500240103f81f00f006081a00c00560280120081bb8b260a2021008bf81f00f005801a00c005002401033b19340859d0c96042ea06d033019608a0257903681a80d3049014bc81d40e6072028a8812408a0430212f80fc04001fc0fa07403580f005bd00d6068028810e05602a01380912805401a007002f014801fa01ae0d506802d014408502400d3a01c00d706a83401440870300123a01ac0d5068022010e0560270122b015006c03400f007002d0148090018008f607703a01ce0c605364d06b015b5c1aa0c105c02d4132088043df81fc08003f81f40d605e01f00bf5c1aa0c105c02d41320960446803041600a204c824811c08c0456a833416a0a9051022810b69c1500a202d00e805002200f6a83341480940440216000f1074034016007d03680b6f80fc04001f40f407402e00b65c0ad05581b807c030017809801db60d7068033c18c08e027012fb81ae0d0067832811c04ea204982280b403a00f0073a015009902a0130090028f6066032016809e04d025810806602200f007002400aa703380c205b028013c09a0460077802000e206e036014009e0300178080018008b803c010007103701b00d17e07f02000fe06e02f015c0820379402a00d004101b80a400ffe0f1070835c132060e106a82d415209900c7f03f010007f03e81e80ec07403701b00bc05cbe83f810007f03d01d80dc05eff06f833c17409c049022bf81c80de064027810804401200500180090c084005c001c20d506682640c1fe0f906082f81600990205f01f80c105e82000fa07403601730417a07d01eeee2be836814409e04e024811405a01100780380120055bc2be836c03c01cc9457d05d028807402200f0073d20f1,0x17af175916cf1686161615a3153314b6146d142413ce135e12e112a21232120d11e8119f1156111a10de106d0ffd0fa60f360ec60e560dcc0d830d5e0cfb0c8a0c270bb70b610afb0ab20a4e09ea0979091608c0086a0814076406f3065c06050594053d04f404ab041403b0035a02d102af0265020f019e016f00bb007c00160000) else (if page < 29 then (0x2000ff07e83b81bc0c104e02140fc07903b80dfc0158041018ca01500a503400e006a0300148023f41aa0c104e826410bfe0d7060827c13208e8003f41f40ec07003681980bc04e01f00b90007f83f41dc0ea072035c15e09e04e02140fddc0be05782b414c08e0177f836817e0b704e0216e015a0a9053022010a0288003fc1fa0f607703781800b6057027810a07e01b80bf5c1aa0a004c825810a018fd079835c1aa0c404c82500a90007f83f41dc0d705f027813809204501fb5c1aa0a004f826410a018ff077833c15c08003881a00a003e017809801de00ae04001c40d005002780f805e0268003fc1f40f107783901bc0d705f02880fd0007f83f41dc0d706082f817a09e04281fb5c1700a004c8250110018a8028013407003501680a404c0200070022580ac036013407803501680a7fc1dc0e906082d81600af054028811c08601b80b8053fa0ec06a834019a0850264001fe0fa07703780fc07903b80dffc1fa0d706a83281820bd04c8214031fa0d505e028013a099042f08324160099045822218108013ff06602c015208e04381bc09804101f80de8208402681240480140040016500d605602a00d005601c00d4011fa0f507503981aa0a2f2077039019e0cd06302a412c088043813ae00f004001c40d005002780bff810e08403f00135c1920a004c825010e018f806c03001680a8050026412808801c0063fc1fa0fb07883a41520a29403f815007e03c81a0082035002f883241820b80548298092041ac05401b00d004101c00d405a0290060023401700b005102801320880430210031d20b605702a014e0a204200a3901680a80528288108035002cd016807903980f007003701a8093601400990498220031a809904b821c0ac054e605b02b81500a70510210051d40ce066032c11404f026e602f415808d0450213b01600ad052022c0590007f83e81dc0d705f01fb00158080036013408203801a80b4052020bc82a0108079034011006a02900a002000baa0d005c02c0140099046022010e018d0058028012e08c044021f00158080036010407003501680a404000ccc0438130009fe0de06b832416e099043815b00150080034010407003501680a4040008ff07e83c81e20e806802c01440709a02d008203b01c00dc06a02400a7e83cc1b80d806b8354128054,0x1a7219da19ab193a18f118a8181d1785172f16e6169015de15881525149a144413ad133012a5121a11c4113a10d610250fcf0f5e0ee10e8b0e420e200d960d320cc10c780bee0b8a0b4e0af80a6e0a1809a7094408ba083d07da0777070606bd0674061105bb0572052904d2044803bd034002ea0260023101ce014400d400630000) else (0x7f83c41d80e806802c00fa06d026ca01980a804381a009803801ac001fe0f107603401900b002401040632906a83401920b8050026410e08402400d4048018006002000b2906a832418a0840120050018008002fc030017a0b905b02a0070035cc056003400bae0d006483101320870247302d815c0a80538288108029e806a833419209902472033019009e04d025810807402200f007002400af106482a4148099046021c090028e806a83401980c905802b01400990438210090018e806b83401920990438123c015808003e81c40d005001e00b404800ca0030010004101e00e0013d00e605802b81520a404402140500079403801500680300104070035002ca416807d03a00e006a02d0148053e81ec0f4079836c1aa0b2ff07883bc16c0a7051021804d0007f83f41e20eb07401c3b81760b0057829811c02e8003fc1fa0ec06e03681aa0ad050027813208c04281f3f41d80c105802b41480850167083541700990428063fc1fa0ee06b833c17c0b703f4d816c07602080ec07003701a805ae00ff07803bc10007103401400610007083241820b8058026412408803001030010804000278038018c0a904b023811008404001a00c0050027810406f2807802a010807003401040700358003fc1c20d706802640c141056829410a06801c00c0052008fd06f835c1aa0c4050026410a05400c4b015806c026810406a02d014f882c405c02ca703fc1e20ef05401780a0046014003a5c0ae037010406e02f007001f3010804c0027f83c41c00c105302380c002ea804200a00090007083501a00c904c8258124088042018006a01800a4001fe0fd07603701820ad050027812809204501f0039a808402a0013801440840300013c018008003881a00a004d02080e006a02d0107b03781b00d706a833c17409c04c8248114056023fc03c01d20e4064029c0d17905a01d007803801a8090029fa0ec07403941aa0a9042ff02100fc004f004201c0009d80bc05682a410a02ce805a82c015209904280a3bc16c0ab053821404dfe0fd07d03c41dc0ed06b833c14407e8003fc1f40ee06b81f808203f01bea83101480990460217001000500268104070035016808001c008c005701e40dc061027810407003701800bc00fac0b605401e40ee028ff07e83ec1da0d50500278132085,0x1a5b19eb19871909183d17bf175c172d16d71674162b158815181474141e1394133d12c0124f11de1188112510ce10780fc60f630f1a0eb70e460dd50d4a0d1b0c5d0bec0b950b240aa70a430a1409960932090308a0087107bf070d06de06a2060b0567051104ad0457042803f903b0035a03110294022301da015000b900700000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0xc005a02000e804101d80e006e0350124001fa0e106d83601ae0d00505c02c01520a404400dc04e007c906082e01520a404401e40e2069ff06b82f815e0a004f82677615f414404201d00880394104f0178082037010007c02c00ec005b020008203b01c00dc06a02600b7f83f41c20de06e03601a00a0cc06002000e205c028013408804101c00d405a020c9857d07e82c015e0ad052028813c09c04600e805802200f00737a04101afe83b01b40ad054827810a02cb8830010004101e00e0060020b8830010004101c00d405a020e005701c40de060027fe83c41900c1052023009002c9603581980ac036015807803501800a6000ff07e83d81ae0be05d027813808503f7703180fc07003781a80cc056027012008e042ff07e83041760b00500103fc1e20e807082bc0e1b00d406803301920c60440210091c80d40660314109e00e005702000e206c030014009e04101b80c004dc00c0054829c108080038818009e04101e00e006e030ff07702dc15e0ad053023805dd00d506803241700a004c821c090018e806a8340192097044021c09129042015409a035012002000bce0d806803241520880438123941b00d506803241520880247083241820a904c82481100860420186000ff07e83c41a00c80580120082031b8835015008403c81a00a804101aea02d013809504200d6000fd07d03b01b807903a80d7a01600a904c825c12a08804380a30016808003a010407003501680a4040014e0607203501980c9c0c1c807203501980c90c084011c30210087700b005482981100350128017e01e00d806a833c1920a804b022010e0680246c02e0132093044006360144099047822010c08400c6c706d01840be04fce05b016809c04101f80780380060027402dc1600a904c822010e0288003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc065832802ae806a832411e08804381229c0ce03901b80cc06402f014009e04d02300e8038005be05802bc14c08e03881bc09f7007f83c01dc0c1058024810c08404001a00a004fb882a00f206801a80c0052005e806a833c19208804381237715f414405a02b8108074037011007002f2906a826412a0840220090018008002fb03a01ae0d5064828013208702b0120031d20c905401e40d3e00a804201e40d2004e8064826410805402601200092806a02a01080790340150082035,0x1c241ba71b431ae01a701a1a19c1195018d3187017cc16fe16db1678161415b015671504148613fb1364130e12c512551219117510c410610fe40f810f1d0eba0e570dda0d5c0ceb0ca20c3e0bce0b440b050ab90a970a750a12097b093208cf0890081307b005b8056204b0044d03a8034402ee026101e30159011d00d400710000) else (0x6082fc16c07f01ffb03601ae0d2064825810e056d5068032418c0a804401e40d20299483541a00c9050026411e0870420120048018006002000b0007e83e81d80d505e01840ba04dee06b034018c08e03f81840bfe20e906482d01500a5051021006a029e106803301920c706082c0158099043821003000cd806082dc13208804380635c1920a604c823810faa0c105802bc14c09c047021c0fe07203781980c805a02a014c09e04201700880257e09a03f816808003f81d80bc03b01c00dc06a02400a6683241820ad05002381114e0a3033818c06e03301780ac050027812008400e0037f033810007f03b01780a004f02300dc05ffc0f0064831c17c0b0057821c0fe0710177f03e01cc0de06c035c1920b604c821c0fe07902b6802e01680b00538280132088043821006a018ad20a20490218109d80c505802b41540a8051023006a02c014f7033817c0b0053021c09c02eda05d82b013c09c04380b000929042013409202400a002000b920c50600114080006ef07503981be0ce05701fe000e106c034014005f02b813e9c10e036014809e9c0ce03681780a004f026811808a00efe067030010007f03b01c40bc050027811808203e01c00c3f819c08003f81d80bc050027811808202fee05f02bc1520a604380bb601a80d0066032418c0a90440210091fc0ee06002fc16c0b0057829813c08e02080dc05ddc0be05782a414c08e0177f03b81be0c005b02bc1520a604701fc06e02ed806803241520a7050026410e04800c5f81fc0df06b032418e0ae04382000fe07602b00dff817c0b0055029811c07e0177b03781ae0c904c821c0adfc0e006c035419c0c9053025811008703f01e40ee06102b7402e015e0a905102481140870145f81fc0ef04001fc0ae04f02080dfc018008003f81c40d005002080e005e020e006b8324152099043818005dae0d006482e415209904b023810e048c005701e40e2061027810407c03801800bc04dae0d006482a413208703c81c40d3e00e006b83401920c005702a412c08804202000fc068030014008203801b8083c019808003881a00b8050026811005be20d8068032418808803c81a40530007f83c41d80d005781c2800c004001fc08203b01c00d4061fe0fd078834015e07903480a75015005402080c6520c004001040780380180082fc0fe04001fc0f206e02f010406f7409e04e024811405bd7064830416e09904a4001fa0d806b83541880c105e02bc14009c04a02481140540206c035c16e0a904c8250110018b405401d00d004101c00d406002d01480500114007f830017e08003881840820389602b01520a504281c409a03c01800b7c0100071034014009a030016808001c008,0x1eb71e7b1e181da81ce91c781c151b981af41a9e1a55194918971841178f1705167b15d7154015011477141413b1134d130412ae124a120e119010d210480ff20f750ed10e7b0de40d670cc20c5f0c090b4b0adb0a6a09e0097d0900086907f906fa067d060d05b6054504e204a6044203d10388033f0273021001790108008a0000)) else (if page < 33 then (0x7f037c1b40ce04c825c10e036f106802bc14008c044021f3015809c046821f8015c0a803881a00c004f02080e006e008d805a826412c0880208086c983681760b40510278138034a8034014009e03801b80c005e02901000300110007f03841be0da06c034019c09904b821c0fc04ffe06f836819c09904b821c0bdd80bc056829014202cf005402000e2068027810406e02f0148023c018007903881a00c204f02080dc06002fc005701e40dc061027810407003701800bc04dfe0e106d034015e0ad053027811c08804380bbfc1760af056829811c02ed605b02c415a056014809ffc1ac0bb058029811c071037815809fac0b10578158059f00f006c03401920c6057825811008703401236016a0a004c8258110018ff07082dc13e099043db01d80a004f02080e006e03001780a404001600600235c1920b7054826410e018d605b02d00f207701a7403941aa0d00648318133ac0ae02b010407e037c460ba05b00e806dba0cc056023410e00cd8060028013208804381e4080039014f883601a00c906302200f2069014fa02f016a0b20520264069dc07203801bc0d4066032013808402e0117e83c41d00d006782bc0e1d00e0068032413208703001580917106602a00d805c028011005000cd006482a013208703c81c40d2056d506482e016a0a004c825b00150079034018408203701800bc052008c005701e40dc06102080dc06002f014803bb817c0bb05782b411c02ef005a02a00f206901a70832416a09904b00633c17c0af056829811c06f0177b03841ae0cf064826410e056ff070033c19209904381e40ee06001bde41fc0a804202000f2071034017807003701780a6e00ff07803781a00cf0630238100071034014006002fddc57d05101fc0be05a02b810807402200e6c03401920c605482200f2071034f70380152087030010407e037fe06b02d80f2077f606a03301900b404201d00cc04401e00e0048015fc0d603c81dc06f7007802000e206802680b7c01b00d0064831815008803c81a77715f414405a0210104074022010e703300c2051e006703300c0051ff078838419e0c904c8183c41b00d406803301920c60440210091aa0cd0648318132048fd07d03c41aa0c105681f3a01aa0d006482c01580a004c821c10804800c7883bc0fe06f,0x1a2f19cc1976193a18b0185a17f4175d16b81655160c158214f8146113ca1374131e12a1126511ce1178112f107e10280fdf0f890f400f010eb80e3b0dcb0d750ceb0c950c250bb40b440aee0a6409da0984093b08f2088f082c07af070a065805cb055b04f804bc041903dd0386031602a30274023801e20165011c00c6002f0000) else (if page < 34 then (0x5f81fc0ef03f81e40ae04f02080dfc41b00d606a832418209904b02100f2068030815809004101b8063c01d00d806b030413208804201e40d205600c6c035814009904b02200ac03400c7003581a80790300166c98358138056ff07803801ac0ce064831c17c0b005782a014009c04b024811c08404001e40d006102b00d4060020f0064830413209204302100f20690307803381820b605a02c0150092043021010007903881a00a0041f006601c001a005f807b83c01d20e406a832418c0a804b022010e0680244b815c08604201c409e04101b80a6e00f807803601a80d006483181600a004b023011008704001a00a805002478038015009704302000e2068030813c09a04101b80a400fe00e0054025c10c08003881a00c205c027810406e029003ff03c01ac07903881a00c2056027810406fa20c90380183241820b704c82100f205902aff03c01c00df060826410007603881a00c005002080c005e019c906082dc1320790308167801920c503001500994006001e40c204101b80be500a803400e0060023f405e02d415209904280d3fc17c0b605802bc1540a8051023810c0840176002d80f206102080e006e03201800bc02c007a003000fa07902080e005a020d606703300ac051a603300d605c027813405bae0cf0648310132048fd078834016007f03781a6c983681680a204f027012408a01a708324170099049f083241700b0051026410c084c9063821810804f023ff03c41c20df067830016c0af05301fc06e02efd07882d41600ad04280b3f41d80b505802b410a02c9b02d812e07f03c810406e029003f0832417009904a0063b817c0af055029805d7e07f01fc0f2071030813c082037ff078830016e08702000bb5c1920a604c823410fd00d5068032416a0a004c821c090018d706482d41400990438063f41b40bd05a82841320920457803801820b704c822010e0790348183841920b8054826410e07903881a4031f60f207303901560a2d5064830416a09900c6c03401920b805802a411008703c81c40d3e00a804001c40d004f01c00dc05e02900478035816c0ae05402000e206802b013c083580a803601a007803801680a4018008002e082e413203401478030417209903c81a4069d00e106483041700990438184083ae0d006603241820b504c821c083b00d706a03401980c906082e0132087020c001fe0fa07b03c81e20e406f02880fdfc0bf02080fff818c0a804c822010e04101f80a38419209904b01e4082039,0x1c6b1bfa1b221a8b1a1b19d219a0186017e3171816dc162b15ba14c71409134b12c11292122f1164110e10c5106e10240fce0f370ea00e3c0e000da90d600d0a0c970c5b0bf80baf0b180ac20a6c09fb09b2096908f808a2085907dc0786072306a6062905e00597050d048303f9036f033302dd026d01fd017300f500c600560000) else (0x3601ae0d405b82801380990440218108018f006b83381920b405702a011e08704001fc0f207103401980bc0560240108070030017004bf81e00ce05b02b810007f03c81c00bc05002378035c1a00c904c821c0f206902cff03c01c20df06b83241800b705a02a013208704202000f2076034014008c04101c0023f81e00ce05702000fc06802f011b9c1b00d7069031816e09602b7f03c019c0cc05b02b810007f03b01c00bc046fe078037c1ac0c005b02a414c08704001e40d005e02b0140082030d806b028013c099044021810805401a0063c015008003f81c40d005001c00c005e029003ec03581aa0b505002781320880430210031b00d6050027813209704a02481100860420062b015007d034013408203801680a4018008002db02a00ec06801f00e006e02f0148058011fe0f1070029811c06002080fc06fb00c904c821c0f206002a0104072018d8050026411008703c815008203900c780300100071034013c08203801b80c005e020fe0780350100076034015c0a804f02080dc061fe0f007003001520a204382000d006002d014008203f01c00dc06a030ddc57d07c03c019c0c005b028810007903881a00b2057027810808203801b80d406002f0117c83541a00c905482801320870240062e20c005b02000ec07502080f807003701a805af20c005b0210100076022010407c03801b80d4060016006001738198071028ff03c01c20df04001fc0ec0710340140082030017ff03c01d20ce05f02a414c08703800babe83f81c00ce060028810007903b01c40c0057028013408203801b80d4061e00c004001f40e206e028013408203e01b80d4061fe0e807003541a00c90548298140099043818009002e0140063f819c0c003f81e40ec07102b814009e04602080e006e030fe06f835819c0c005f82d80bc041ad00fe07803801920b004c821c10007603881a00c00570278104061e00e005401e40d2060fe07802a00fc079034f8030015008003881a009a04101c00d405a029f006a83401980c905c02a014009904381c00d004801c00d4060018002ea83401920b80540280132087034012007003501800a403000c002db028813c09c049022810803600257028813c09c04380b803c01c0025701c80d406603200b80440120030013e41c00d806a83401920a8050026410e079034018009004101c00d4030005b605401d80d004101c00dc05e02900b0022520e006c03541a00c905c0280132087030012006a02400c002000be00a804001c40d004d01c00c005a029002ec0358140099044021c0f205602080e4031ac0d5064826410e07102b0144091ac0d506483181320560260123581aa0c9054826412c08802b00d0031aa0c905a82a413209604400636016e0b504c825011008700c7f83f41e20ec06802bc0e14107f02000fe07a03b017807dac0d5064826410e07902b0104072018fe07803601ac0d506803241800b504c825810e07903401840ac04802080e0031b00d006482d01500a5051022010804801a80a400bfa0f306d83601aa09402a4a41fe0f006002c015e0a604702000e2068030813c08203801859207803801500920450210100071034018409e04d02080e006a02900a0048015e00c004001f40e2068028013408203801a80c0041b00d606a83401920b8054028013208703c81a00ac04d02400d4060018e906c030016c0a8050026412c08803c80e0031e00d806b03541920c706002a014009904381e40d006102b010406a018,0x277e26f425ce253724c723ae233e22db2244216c20e2204b1fc11f2a1e931e091d991d1c1c9f1c081b711a8c196318e6184e1782175316af1632153d149913ce131012a011c5117c1133109c0fb70edf0e6f0dff0d820c900c060b2d0aa30a1909a9094608c90866080307ad074906cc05cd052904d3040703050261017c00e50000)))) else (if page < 37 then (if page < 36 then (0x1b00c906082d81680a8051026410c08404001e40c205600c5c01e00d1064830412408604202000d00500185e01f007d03c81d80e206801a80a7c01c00c105f82d810007603881a00c0057028013c06e029d806a832418008804381c40a20480206c035419e0cd064822010e048f907483601ae0d5064831413208703c8158031b00d706a83241800b6054028013208703c815809003800c6c035c1aa0c906002a413208704001e40c2056024010003000cb405401e4072037a104c8180081920b804c825810c08402a00d0031980ae05600b801bb00d706803381600ae050026412808c0440214031500860340118082037014805801c007c005401fc0f206802080e006e029010001f001000500268104070035016808002e00e003f803000fe07903881a009e04101c00dc0600209b030016c08003b01a80cc064030817409a04202080e006e0350130088038016009002a6c0c005b02000ec06a03301900b404202080e006e0350130088038016009002b0016c07f03c81040700370180098040016b883e01800b404001e40e806802080f007003701a8053e01e008003f81e40e8071034013c06e0350187802a0100071034014009e03801800bc052007f006b832418008e04302100f20680308104070037017ec02e0144099045022010c08400c7f03c01be0cc06002d81680a9047021c10007903401780820340186b83241800a9050026410e08403c81840b204101c6c033c1920a9050026412c0870240063601ae0c906202a41400990438120031e20e706c035c1920880246002d80f2076030810407003701780a402d4409e04e02181080060026b83541920b705a8264031e20c005182000f205901c00d4060020fd07503981c80dc06c035c1aa0a204a015252084026811006a02900a002000b5c09e04e021c10802e0026c035c1aa0c906282dc14e0a004c821c0ac018f006a033815c0a804202000d005401c00c0040008f006c035c1a00c906002dc15009904382100f206803081580a804802080e0031e00d806b83541a00c905b82a013208703c81a00ac04800c6b83241800a804c821c0f20690308164071e00d405401e40d2054a003000fe07902080e006e0300104001fe0fa078835c17c0af03f70035c1920c005b82a013208704001fc0d006002080e00400180040016e00ff078035c1a00cf0630238100071034014006002ff007003601ae0d506703241800a204c8210100068030014008c04402080e00420180044b81e00c005702000fe07103401040700370178098041e00d806b83401920a7050026410e0790340120031e00a804001c40d004f01c00c005e029010002000be00d7067032413208402a0144091e00ce0660147c01a80ce02a0147c019c0860420147f81e00ce05b028810c08403f81e40d005e02080c37715f414404f026812c08404101d00880439c0cc05a01440696c0a804b81fc0f206802080e006e030014801fc019c07f03c81c40d005e027811806000eff070835c1920b704c821c0ad2907f033010807e0220090028008002f803501800ae04001fc0d00540280104070020,0x2351229321fb218a20cc204f1fec1f551e971dcc1d901d611cf11cb51c111b941b0a1a7319dc18c217c21738168615ef155814a71437135f12bb123e11c1116b10e1108b10350fb80f2e0ebd0e670dd00d2c0c2d0b6f0ae50a9c0a2b09c708e208300717066505c1051d04ad047e04420406036202d5029902020178011500970000) else (0x3e41c20c906082c01320920300103f01e00a803e01e40d3e00ce05b014406d7905c02c01520a4044021808c03700b0038010007fe07803380fc051bc82780fe04f01b808003e00e003de413c07f02f00dc04001f00b003a000ff06703041780b0050023c10a040ff07883801a00c105302800e006002000c4053f007f03e81e40e8071034010407003701a8082000fc07c03c41be0d005802bc0fe07d03c81d00e006802f017009a04101b80d7fc1c20d70680304132060f607a03a81cc0e406902ec1560a2fc078037410007d03a01c40d004d02080d7f01e008003e81d00e206802e0134078030fc07802000fa07403881b00d005c02680f0061680a803e81d00d003801a80b40520140047e033010007d03a01700a004d02200d405bf80f007483841b80d806b83401800a004001e40c1f80f003e81e40e206802e014006a02dfc07603001680ad054829013808c04281f406a02cfc07801f40f2071034017009a035016fe03c01c20dc06c035c1a00c706002a41320880400180031ae0c905b82d414009904a7e03c01c20d806b83401800a003e81e40e206002c814009a04101e00e0060020fc066030010007d03a017009a04402080e005bbb8afa140060028810005a021010407803801b8088043e00cc05a0144069f80f006e83301800b405802b414808c04001f40f205c02080d406002c0107803301580510167e03c019807c028fe03c01c80cc05802b414808c04001f40e807103401700a004d02080b3f018008003e81e40e805c026810407002d0107e03b01800b405802b414809c04601f408202cf806002000fe07903a01a008203c01c00dfe01880c005c82d815a0a804c825c11008501c7e033815c07c007fe033010007d03a01700a004d022010405b7c07e03c01c80cc05802b414808c04001f40e806c02e0104059f80f007203301600ad05202300fa06c02080f4059d80bb05782b414808c0167e03c010007d03a01c40d005c028010405bf80ec06002d01600ad052027011804101a80b3f018008003e81d00d805c02080f8078038fc07c03c41d80e807003401800b004001c3f01980c003e81e40e807102e014009a04402080d40617d07c030016808003c81d00d004101e00dc06a014fc06603000fa07903a01b00b805002681100820350187e035016807903a8166f80fc04001f40e807102e010405b70078033815c0ac04001f40e206802800c3f01f00f007003381800b605a02b80f207403881a00c005002080d4029fe0fb07303901760a2ff06d035c15e0ad0558280138099042fe03b01ba0c005a02c015a0a4046010406a02cc005b02000fe07d03c810407003701a809802dfa0c904c81e40b3820bf05b00fff81820bf05b00ff581aa0a804c825412408a04201e40d0056026811006a030014d92054024811408403c81a009a04401a80c0052014009002bf815c08003f81d80bc04f01b80c005e029f006b03541920c105b02c415009904382000d0056028012006be00d706a83401920c1054026410e07902c8158090018,0x2282221221c9218d20e820ac203b1fca1f4c1eb51e1e1d1e1cc81c581bce1b441aad1a23199918f5187817d4175716991643154414ad13f913bd12cb128f1253116e10d710400fb60f1f0ee30e590d8d0ce90c930c090b720ae80a5e09ad09080857080e079d0712062d05e4056704d0043903fd03ce039202c70206017c00b10000)) else (if page < 38 then (0xec06c03541880b905a82bc15a0a4050826412408a02a00b30015008003e81e40d004101c00d4052020002d0416c07602080e006e02f013005b601800a004c822010807901c80a7601ae0d506803241800a8050026410808003c81840ac05402400a0031800a803f81e40d004101c00dc06002901300800117e07f02000fe07d03b01d40bc05d01f5f82f00fe07c02000fe07d03c81d80d005e01f00f40716007f83801be0d704001840b80500107f037c0c205fa0838010006102f01700a0020fe07b835c0f2077c005b02a012408604202000fa07903400e006a02901064826410a07902cf883b01820b905782b414808f04601c0059aa08503901a80cc06402a012008a0420117c03c01c008003f81f40f207103401840b805002780dc06b6007002000c205e02e014006350086034013c08c03801b80c0052016003f482d01580a80528288053f80f006e833016c08003e81d00d004101b00d7f01e00dd06603041720a804c82000fa07903401040517907002000fe06102e013c041ba0d806b835419a0c405d02781280920450152f414107f83f01f00bb04001f80fa07903a01a80d005c02d00e006e02ddb06c035c1aa0cd06202500a9500a504280d404b880b50548264118088042fe03e01e20e807003401980c005802b410007d03c81d00b805002681100820350107e03c41da0c005682000fa07903a017009a04402080d4041f80c004001f40f207103081340820350180083f018008003e81e40d8061026810406a0300107f03f01980c105c82d815009903e81e40e806802e00b4050019bc83c010007d03881a009a030f005700c4053fc0fc06603041720a804c81f40f207402e014008802d0145e410c04f023009802c008003fe03c01980ac05401f40f206802e014007003501680a4011fc0f8078033816c0b405602a00fa07903400b3f81f00f006703301820680300120081f00f507803a41b00d006483101500880340123841ae0d0060026410207d03c81800812907802000fa0710340134061f80f807803841b00d606a83401800b405001e40d006002b0107f01e00e106e83581aa0b403e81e40e206802b0107f01e00cc06002000fa07403401700a004402080e005b50086034011807003701800a402c00e003cd816c07f03b01c80d40640210104070037014809c02c00a00300130016807d03c81040700350180090040014e106e03601ae0d5068031c1880a004a01800a9680a803e81d00d004101c00d4060029012005001100070835c1a00c906382801320970307e03c01ba0cc06002d015807d03c81a00b804101c00c0041f80f0066030016807d03c81c00b804101800b4041f80f006001f40f2071034017008203501800b7f01e00dd06b033016807d03c81c40d0056020ec03541a40c404a01f40f207502cfe03c01ba0cc05a02b00fa07903401040592906002000fa04101c00b4041f80f007483841b80d8068030014008003c8183a41b00c005a02a014009904a02200f203800c6c02d41520a004c822010a018fe07803300fc051ce05401c40a2028,0x22dc221e2187211620a61fc11f1d1e9f1ded1d6f1d401cdc1ca01bef1bb31b291a9f19e1197d18f3189d1806175516f1165a1574151114d5147f137312b5121e118710bc105810290f6b0f070e490db20d350c9e0c210bbd0af20a4e099d0913083a07b00719067505f70539049503fe036702f7026d0209017200db0078003c0000) else (if page < 39 then (0x16c0ac05401f40d004d02080e006c029002ff03e01980c004001fc0fa07903b01a00b8057027813408804101c00bc019fc0f807b03c41d20e106c03541980c9062830016c0b5054028814009904b821c10808003e81e40ec068030015c0820380148013f81e20e607203801aa0c9062830016c0b5054029814409e04a024811c08a04202000fa07603401800ae05402080e006802900b7203300ff07e03e01e20e607203601ac0d5066032418a0c005b02d41500a2050026412e08704202000fa07903b01a00c005402080e0068029f105882a00fa068026810407002e0148017981c80dc06c03541980ba05a82bc1560a204f027012808d0438153c41aa0c906002a013208003e81e40d005902b0104070018fe070837c1b40ce04c825c10e07ffc07883601ac0d506803301800a0047022010e08404001f40f206002c815809004402080e0030004f106a83241800a804c82000fa079034016408203801adb016807403601100780380120030013c41920c005a02a013208003e81e40d005902080e3581a80b403c8164069a80b403c81640ae034d606a01e40b2019d606a01e40b2049dd06a02d012a08401ac041e20e106f83681ac0ce04f015bf81e20cc06002bc15008003f81f40ec07503901a00c805e026810808203e01c00b805202200600169812806602a00d806802e014009a03801800a4018008002d3019806c02e014009a0250060017241680a604b022010e04e01a001afc14007f030010007f03e81d80c805e021010407c038018009c0440120057f033818008003f81d80dc05e028013c08c04101f00e0061fc0f407883841b00d606a83341920af050026410e07f030015009002efe066032418e0b404382000ec05701f00d005f680a803a01a007803801a80c0052014002df01f808003f81f40e805b02680f3581380870420158009f40f607a03cc1a40bb05be602a00d806802e014009a03801800a404000e0040017e019c0ae05402000fa07903b01a00bc050027813408c04202080e807003701780a40440120060028011e20c906002a013208003e81e40d005902080e00510007f03841b00d0067032414009904b821c0c0057027df81fc0f107783a41c20c9050026410007f03b01800ae037017c001e20ee06802c00fa06d026ff83d01e20ef072037c1a40bb05a828be41e20e106c03541920a004a82200c0048f106c03241800b405402801320940438120070018c005a01f40f204101c00d4012005f106483001500a104c82000fa0790340164082038f1064830015009904302000fa0790340164082038f106b83241800a804c81e40b3f80f106c035c14008103c8180083ae0d006482a013208703c81a40b3f80c9063025810e07c017009f5c1a00c904c821c0b2045002f003501680a8051025410807d03c81a00c004101c00a6500fe05a02a010807e03c81a00600299403f81f00e6070832418c0b605702a013209603f01e40d005601480672418c0af04b021c04f4007f03001680ae04001f40820380180083801680a805102100fa07903401800820380148052d015007d03c81a008203801a80c00520140040017601ae0d206482dc12c08703b8166500e005a02a01440840340180082038d706a83401920c005b02a014009904381e40b203800c7f03601ae0d506803241800a8050026410e08003e81e40d006002080e0050018002f083601aa0d006483181800b905b02d01500a004c825812a07903000e0031e20e806b83541920c0050026410c07903481800b2029f1064830015009903c81840b3980c004001f40b805002681100820380168083c41a00ad050027411c088,0x294128b727c5262a248f22cc2242216a20ac203c1efc1e4b1dce1d2a1ce11c981c5c1c201bd71b661a26196718f61886179316d515f0155914cf145e141513bf130e11c1111d106b0f9f0f3b0ebe0e340d900d200c7c0bd80b750b050a950a3209cf091e08a007ba077106e60642059e052e04b003ff02f30201015000ed00560000) else (0xfe066030010007f03e81d80ea06c02f017009a04402080f807a0380180032f20cc06001f40d805c026811008203e01c00c0019fc0fc07203681980c0054028813c09c049022810007f03e81e40d806802f017009a04402080f007002f014805800bfc0f806002000fe07d03c81d80da06802f015c08203e01c7f03e010007f03d01e40ec074034017807c038a083f81f008003f81f40f207603681a00bc05701f00e3f81f00f107483841ba0d5066032418c0c506002d816a0a8051028013c099047021c10007d03c81d80d006002b810407003601a00bc052005,0x6d405e2053d03c9030b027401c20000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2503 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (7530+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7530 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7530 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7530 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7530 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7530 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7530 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7530 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7530 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7530 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7530 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7530 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7530 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7530 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7530 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7530 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7530 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7530 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7530 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7530 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7530 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7530 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7530 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7530 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7530 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7530 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7530 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7530 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7530 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7530 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7530 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7530 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7530 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7530 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7530 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7530 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7530 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7530 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 7530 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 7530 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 7, refAt (2496+i.val) < 7530 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2503) : refAt (i) < 7530 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7530, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2503) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7530, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2503
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcad003dc051402390065874b83bb407ce0b73027e80e340bca03e50421822141106092302e1818a4112e00af063d816f4010e007b045d8400c00ca069903b581ae40daa071b057e82bfc1bce07bb00a78400409c20af900db809241b2e026680a7c31bc0a35006584918400c112e08bb02e9802bc1ed205cb030483a5c152a062d02d8816e40ba20eed02f4816dc0b8207c704428220c0c3a06210311817b40c5e05d703008178c109e014f08428177c03c2100101df813dc236a06ab038a81b240d1609350432823440a7e096901b88019406bd007b847a823ec1d6a11e7003d82e0a03c3061902dc83bb40bea061b02fc8220c0bda092306c08225c11761003028d8073c065a0321025f8184c0b9205c702d34053e015e0e97042181f1c12460897051d803b405120071003a834ac181a0283041b820741d6a100100f08220411761003057b844b2010f00af03e380dac018e0d5100768053c05120071003a834ac181a0cfd041b82074010e0eb508008052c1fae034d042681a2c1b2501e381f981f1c0196134b0057828ec01da02890038801d4181a028306e1820dc103a01e3044081a640ed6096885b9c210c1d5e073103ed802bc0042129f052b8200c162104fd839b84d140f0600af001084cbc0fc204fc8533c355425ca0455044b83a8c0f46078503ed8055c0fc202d5082c80adc0e72050780578008409fb0b11052b40d4602f20897049181154260a132900508046402060f070202808c40806097701fd817a4112605b7044780fcc112a08830112818740c4605ed010f818041aaa060b02e184b94241e0629030181bc40de60eab03768055c02a2102d02dc80b54133205fd0377836ac0ba206e3015b810bc0856038d077680f9c07ca084f07b4802bc0b620607024c8126c0bf605e5071381634031205bd031681be41f8a0a950370823d420fa100305338174c077e0351057b80c8403da051a81dfc23d40b96060902fa817e40b82062103178175c1b0205e308008138409fa0507030b818540c360b4101df8177c06a603190191817140b9205a782d3838740be50b41851d80a2414690af7847a83f1406a2034d019080efc1f8e051a8533c0dac018e0e71051d8255605120fac80bcc225c12460455098284ca401420119008183c1c080a02310201825dc07f2088f01f982254110a088301128087c1aaa12e5090782054116a08e70474823b41d4610f703d181bcc0f2207db077680f9c07ca01570421806c4035a01b303c284034244e07e100e78270c0566111903a7805e40b3e07af028b8031c030a056f8800834fa02f3078500e781a7c0d7e0b01036c82b8422c200e3009382b24022e011d03f981fc402f2017700b6804340e420cc506c382a6c09d6095506f780d341bb6056f0212c1094140909c383c281f84108607db03b781a7c0d7e06d9039c802bc154e00210070805dc02da00ed0093809c415920077008e8099c0fe20da884bbc4c14265200a106aa8248c25ca0455044b8267413f609f304218055c02a208ed0711827a4195e0dd904f38233c137a116d08b4823ec015e0e3504e780adc170607e7003dc073400f609768050c4b9408aa0897004f802840de206f304ce8054411da115c808cc4ca4260a0923097281154112e132b099684cf410861367008c843dc26be1361081680af41692089304468101c080a10090255835f41386014d00a883a940e96070303ed8007c225200b3002381c7401ce107d051d8104c018e049902c681e82138710f7042181e640e9a070500a4802cc247607a902c68126408260465083e84d140e3e07db000f8299a02331367099e8210c265a132b03e384ca4260a0923097281154112e02b3008c8059410660013000c8055c02ba07a3036b81db40d7a069d012c81d3406ee101b03d4844a4018e11a708eb81c7c01ce00ef0093808ec051202f7083e8011c0fd209c3016b827ac0706078f05c38083c0416020709a681e0c21920ac9057b81f2c26b20bcb00978126c1a2a011e857bc031c1b260b7309504270e0e3e08f5045281ea40e9a07a304918225c112602bb02028124c09de1001028081e3c1f22018d050e40dde0f46088504418248c112e0c8902c681e3c143a04990613811d40906046103c18432411b6134503f0841cc0e3e08a5083e813ac077a1031082440966057a01e781bb80b5a0233136b09b380acc267a132d09958221411061329098283554124612e5090781154112e05b904b780b54059e0b49044982244111a02bb01c184dc4029a015100aa817b4214e0407080381294093e03e709bb814e426f2137b057b804640e8e071109bf84dd420fa130100f38236408ae1373024c8140406a101e7815d822341122088504418248c11b60ed302778140420fe0a1c808cc1f6c0f8607c103df81ef40576088d04488248c112e01e7024c8126c0a0205110289822ec0fd20493039381c64018e0bcb008c8270c14760261012c84e121387023b014484bcc17390119806384e1c1086138b05ce8082c040e0c3b008b804641022084f08eb834fc006e087908204124e1f7e034c80f3c1f6c0f8607c103df81ef40576088d04488224c1086088504418248c1a2a0461022b8236c1386049308258031c179613870248842e40e3207e109c582e7404160207061d8045c0232081104278215c23ae0d3f001b821e41682100100f3430ee1086012701458048c1875104b8446822440f16072709ba83b4c09de107103cb4270e10860923044b828740a020511045d83b4c0fd20727038c8031c1386084f00c284e1c2716011705ce8049c051601230105830ee26a20048857bc1ef4110a088303df82c040fb607c303e080f9c094a084304918225c2252075503a38032c26fe13810980812640936050105e581fbc1876017700b682bbc15e20af503dc82b5415ee0de3056c82b6c15d208d908258029c049a1115888a828ea187707db089481d1c0fc2075509be84e2416470c3b03a441fbe105607ef05918038a271300cb09c381f841086138909c584e341739) (ReplayFast.packedGroup 2 0x1e382de800940b7501e181b580da406de0353062880c5418790145839f8032c2695008783ed8141a00cb0eed01f382dcc09fa058d044b8224c1332038d01f28210c07f2088f01f980fec112a088504418248c1d2e0bcb00f1801940d9606ad039681a340e66118b038782bf411ea107d057f8400c0fd20de7057b81eec200204e1057c8042c036e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8703998462c0e7e0145038780624152a08f5083e8400c15ee100102708376c10ce01e102e98078c04ce00a7005b83c5c051a0c0d014280336019a0a4a8133c1764077d) (ReplayFast.packedGroup 0 0x32c181c0932049b02fd816340c5a04fd05b9801940f7a07bf03e081f0c0fc2))))
def a0 : List (Nat × Nat) := [(50,0x7f03f01f40f007603ac1d40e407183881b40d4066032c19407e03e01e80f107403981c80e106e03601ac0d5069034019c0cc064831c18a0c005c82dc1680a8053028814009c04c8238114088043821010007d03c81d80e807003301900c0048023011008203801800a4030014), (61,0xa783300d8050026812808800c), (67,0x2d010807d03c81100820350148050018005), (80,0xd606482a01320790300164082039), (102,0x3f81f40f6066032010808203f011007002400a), (140,0x7883241800a804c82000fa0790340164082038), (162,0x7f03301920c705a021c10007602b810406802f), (167,0x7883b81d00d005802bc15a0a604702340e002e), (188,0x3c41920c0054028413208003e81e40b2041), (241,0x694052005), (243,0x6c02dc16a0a004c8258128088), (300,0x6c02dc16a0a004c8250110087), (424,0x3c41920c0054026410007d03c8164082028), (443,0x7f83c41b00d606a83241500a004c821c108068030015807003701800a4040008), (530,0x3e81e60de06e036c1aa0ca), (585,0x7f03b81800b605802bc14c09e047010406e02e), (638,0x3581980c005a027010e08403e81e40ac04402080e0052014), (695,0xfe07883bc18008003f81d80bc04101f00e0060020), (1015,0x30013c08002f010407c03801800bc03e016), (1194,0x14107f03bc10007f02b813c082037), (1211,0x7c03c41920c506002a013208603e81e40b2041), (1249,0xfc07003301800b404001f40f207403601980c8060028013c08804101c00a4040005), (1331,0x3801ac0d5066032414009904b01f40f206002c8110082029), (1403,0x3f81e20ee074034019c0c005b82bc15a0a6047023410007f03b01780a004f0230104070030), (1425,0x77036c1a00c605b023809c036), (1440,0xf1077837c1800af04001fc0ec05e02080f8078038), (1465,0x66030016808403e81e409804402080e0052014), (1565,0xa683f81800a804001fc0fa07603401900bc04202080f80700290110048014008), (2186,0x3f818008003f81e80ec05e02080f8078038)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f1081c81bbc1de20ee507f680fdc057e11ad08f980f9417520e288004c4b94241e0629022a8225c1246130503058355426520601000481d9423d60761037381d7c13a20691035983b0c208e015700a68054402aa062102fe81d7400d2003f01168088c052e02a1031181d9c143a049906138402c0906092702428345408c205f503ac81d6c11b60ded03028213c0be6008508168429c057a0893044882234094a074100338101a010b060903ad817e405420631014b81d9c0c56029d030d818740bda05b9044b81b9c208e05d700f181f6c12460d8102e18178c0c0605d1039584cc4004200050217810a40b6205e702018101c0bf60895044980fec111e05c102db8440c0bd210ab01dd820e40fe605df06bb827f4027e0079005d802fc04b60255009b801cc0b9206fd02ed8184c0c4a04ed01ac823ec0c32051902e7822ec064205c701aa817340b510069800484ca40ebe015103ae81b9c25ca0ec303ed827440f8e015500ab8225c08aa130508f58411c0ec2120f03b28355412460225078384114036201ad00d983e741e1e0f1907768429c112a03fb01fc83f4407ca075b03ac81cac2662084f03f08443c00420005021782c4416160499024d801c41a56058d00c4802a413be00bf037e81d9c17a608fb0389822ec1aea014f06ed8400410ce0f16801fc1b9c1d8607db044b8274423d6104703b08248c007e102d085380af416920893044882234057604a503a08101c200e006703b382f6c0e2608f505f7813bc0a02133b03ad4019e0eb207e103e383f440dce07db035981a440ec211eb04918225c2016058d03ad828740932084f04938345408c2042702168236c266a0067037e820fc003e01cd05548011a00cf058d03ac81b9c11f61337008b8048c14ea10650389400fe0dce0ec303ed827440f8e089708f58411c0ec206b103678248c0e56133101068443c00420005099982e74046a0237011f8384c1aee0a9f00258295c00e603e7040b81ff410260839037e802a4017e0403020381c4c094a049f044980fec07e60d75088181d6c1bb60d5f00428219c06b6076700338061400d20137043a8296200131329098283554124612e5090781154112e00a10004808b4043a0223011580a940536029f03da81eb40dee0b51035381b6c0d820adf036181dc40d4a07a704768287409320d7300ab8054402aa0483049381eec0f3e0de706138118415fe0789046d830a4007e102d015e82d2411260891044681d4c080e11290213810b40e4a08f5076980f942669003f835381a940d8206c3036d81dc415be0d7303dd8379c15fe0afd03f081bdc1852084303d6823b420160b5104918225c0e7a13310010800141aee1133021783e1c1ff2038d020381c2c112a03fb047d8043c11750009898284ca401420d55049184b94241e0455044b800240f5a06f705a881a9c0db606c1056f81b0c0ee206a503d3823b41ae6015700a68054402aa07bb03cf8379c15fe0afd0614800fc205a10a7015e82d2411260891044680aec1e0e07530803844a40f12072503f0841f402320a1d024c8249c2092106503da842e426dd0119847a816340a020492808ac163420c60c82801fc483c001206a7035281bdc0d8206c30982835540db60771056f835cc0f760de7057f830a425ca0afd099481e9c02a2079f00aa8055c16a207c7042181eb411da00a1049181154112e073d09988443c004200050999800fc08060405078783bb41e9203e701f2810bc112a03fb01fc81e540f12038d024c8126c109e07e102c68062416220b03058582c3c0f6a0d77002783e6417a6022500d681c9400e20073047a802ac016200850801835d419560ddb00348219c1359003f844b81eb411da0b51099884ccc0d4e06a5036081b0c0db60771056f835cc0f760de7057f82bf40e7a0005037b8008418520843049183c1c1aee013f002d800fc0f1207e10587844cc1ff203e701c68101c112a03fb01f981e54109e0115047a823ec0a221237038582acc1f9a0fc8808ac1e54109e013f007381cf415be0d7303dd81b040d8606a7035282c040f5a08ed03b881b6c1176010f03da806141f320bd3003281c940ff607f100708038c13c2108506fb80d3402121001009e4043e0f2a0adf06b981eec0d8206c3035381a94160207ad047681dc40db6058d082b83f34190608270032848dc0fe60cbc8032c213c027e0a0108c6804ea007f013f007381a9c0d4a06c1036181b6c0ee20adf06b981eec1bce0aff057e81bdc00420c2905808210c0f5a08ed05a88248c112e03df05ae8363c08ba03fb01f98223c0b1a0511028481e541afa07b5045d81c2c1f3207e90703838b4161e07fb040884044022a0bbb00878106200131305099480284124612e5022a8225c023201030118808941e0e04030202825dc1126088f00bc80d44007e1361016a8416400ca0f5101f48002402a20ea5039a81e04000a036b83f08021a00130737000484c041e710065849180f8c1afa000900a883a940e6a0703000281f7c010d0009839b81e640e0a00af079c800241706001d046e83ccc20fa0809053281c7a007f13050994802840232035100d98210c02f2089704918115402060f070202808c40806097701f98224c043e12e5077680f9c14ce0065081680acc20ee001500098006402ae025906e681e0c2192074d01b484d140fc21055038f83d540f5211d708d3800fc1605036984628232c08c2049909ad8126a06bf0bcb024840cb6108600af0070803a403c208fb0980822ec268a07e90133c0084160501e183c181c14039a0f5c8032c4c142652089704918115401420119008183c1c080a02310201825dc1126017901a883bb407ce0a6700d9806b40362088f01128087c1aaa12e5090780194002a083300ab81cdc09fa0f33098081c1200cb05d1044b8248c080603e702f280f941dda0843020280fec0bd2089302db80fe4111e03f3044a8220c0c3a062302f6818040c1605c303148180c0b7202d504cc80abc056e04350217810ac0866038d02d8817f400c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9e908de8266c056609f700d98027c19c2089708628101c13ea03f508ee82d3c1a760a8d0662822641bb208c30792810dc070612ae8034c27dc0366009f014f8338413c600af097e8441c01c209e70073807fc13260caf00f782ed4237e01c104e781f64082a0e7b09094019e11da08b7045684b9408aa06f304ce81bd40d8e016100a98056402be) (ReplayFast.packedGroup 0 0x21613f2))))
def a1 : List (Nat × Nat) := [(4,0x3c41920c005402640f2059), (31,0x3c41b00d506483001500a204c821010007d03c81d80d006002b8120080018), (50,0x6ee2be84a419c0a202f013c09a04602101040740300110038018008), (51,0x7803241500a104c81e40b2028), (52,0xfc07803401920c005a02c015009e04e023010c08403e81e40b20540280104052020), (66,0x3c01d20d806b83401920c406002d41600a804c823810c08403c815009004101700a4040018), (138,0x3fc1e20e106c034015e0ad053027812408e04682280c002e), (140,0x10107883a41c20c005b02bc14c09e047010406e02e), (240,0x2580d606602b00fa05601e00d4060029), (307,0x141042011006a02900a0030010005), (406,0xf106b03401980c0050023811008704202000fa05602201040700350148080028008), (431,0x7f03841be0da06b033813c07f), (436,0x3c41c20d806b03541a00ce05002740c0056), (437,0x2d010807d03c813408804101a80a4028005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b309288266c03f60caf01f380f9413ce01bd04b28215c249e01ff0100807e4016600b906468322c008e09cf05a7827e417320479047782d8406db049b068a8045a03f7083304f98248413ee0ce1044b84314080e129d04fa8465c1a2a045d02308279c037a096500ff8080403f201fb00718011c06da07e109aa40db610660c090646843a4019211bf07bb82d3a06b709f30490827dc112e12f9014f83384015e022d097e8038424b60f0301acc07fc12c9035184f982484112e12f9014f833841c460fdb01a88337c0932049b02a48162c08fa047704cc82d3c0582118e81a8c27dc053e0d15022e8279c037a0965042b8080403f2022d04f1846f413360d9f056780be60fb602f783f084d5a045b029f0106804be13ee045d09328279a021f0897022a84b9400ce0069097c80a7c00120ce109078058402a6015900af820d4021e07c70150808b4103208af0459822e412420915048d80bdc0f4a06d703b681af40d3a078f05ef81e0c03de016f00ff80804040a00e100d08029c016e017f00bd82d5c149a011b03ed804bc268102f7841a8225c25f2029f067080fdc16e20e370852847c41fda037d015780adc180e11b301b680be414ee0fb3025b824fc127202f7039d81cc40e66016f04b280604154102f7814f80834015e12fd079980384153a0e9500ff8486a0543029f075281e6425fa10a5039a408b6021e083500af8054c02c20897022a84b9400ce0069097c80a7c00120ce10907808b40f4a085901508101c200e03e705ef81e0c03de016f08838080403f20f9f039b8045c0e0a10590159809640fd208010446822ec20c200488150c225c11261101087c408b6021e015f00ac8054c02c20897022a84b9400ce0069097c80024235e130c8087c019c08aa089700b08388c106a015f00ac8054c25ca0069097c80a7c00120ce10907827dc13f609e9042c808b4218a010f04fa822bc11720921048d8279c02de09650883807fc040a01fb04f18038419de11bd06a982d3c13360dd907c2841a421d208990867408b613ee085904f4820d419c20caf01f38279c02de01bd04b28441c03fe020100fc8278c01c2011708de8354c0fc2099b07ed8367c159d010f89728056413d2015304fd8057c02c20067000481154112e10c502018101c13ea010f082c80acc08860e59021b8152c255d010f800484b9413ee085900ac827a400ce0455044b805841c460835003484be4053e0ce104f1802bc25ce00e104b7803b403fe0993015b82e0c1c760dd904e7827e411de09bc8034c019c053e000909728483c08aa089704ce81bd400d20103011883c1c021e113b0490833742026103902018224c02ae0151016a810bc0ddd010f811784b94133a015308d581bc200d312e504ce83aac00ce029f000483384241e0455044b801a40de6092101168055c02a20155037780a6c1a2a045d008780f9c080e0893082c81b8c041a0254814dc248419ba1289024c815241e910255837a8117424ca06ea8116c01a40de609210972826741d560067014f8002419c20455044b81bc407ee02bf0840808b402ca015b05b8838dc214a06ef0984846142615022d83798248425ca0eab04ce84c840012120f022a83bc41dca125b068a8043c07be04650377805741c6e10a50003827ba021f06f50375806f412ca07e1042b840ea00d30009037a84b94133a0067014f8338408aa089700b08054c02b2015f041a821640de2115d037784bdc214a091b03718441c0dd500678004822dc11da006700348043c22f2113b00d98054c0f49010f8034822141106088700048019c013e08ed0473822dc116208ad040a80a7c19c212e5022a8043c0f560ea303ed84bf40e72022d00b28055402b6010103d181e6c1fda11bd015981d3c189e00490073807e421960c8d0071807bc12ca070703d78030c019201c103c28435c082a0ec70390840c425a1022d8087823b4053e000900338027c102a0069044384b941d4612fd039c81afc110a06d903b782b841bce0aff034f81eac110608b5045883384241e0455044b808b402ae014d00a881e6c0566111903a78095421ae03df01f2806f412ca112500ff807e40e0e00e10640848c204ab08ed044b81ce40f3602b3088c81d3c0d7e0885044381b640ede0ae106f382bfc0fb607ab0441822dc116a08ad040a8100c080e0895044980fcc1346079101c184664227a107905be83314127e093b06858331c121e09070821408b6001200670476801a4110e12e5008783a8c0fb6088504418027c116e08ad040a80a7c19c2045503d183fb4057e0ef107728252c127a04b702a183ff41f66092b0663808740f36015d011681ebc2346074f062784bd2045b07db03d58027c053e048d03c88466410a60721017b80ef4009200e700fc8432c1d8e10310383408760f460ee50778824f41fda094b025b80fdc0f5600bf0803818ec0f0a12ab00244043e00d2088504418221c00120067004f822dc115a0815014f8338425ca120f022a8058402a6015900af8043c1d4a079d03cc81f6c10b20fed015f83bc41dca11af04a5824f40e960eef025b840d4189e0543002483ff41f6600e700fc824ac190a10cb0646807c4198e00c9038181e8409ea10308087c23a4116e08ad040a80a7c19c200bf03d284d14010a0859008780f7c02f303e705ef81e0c03de016f009ec1f841389010f8456822dc017e07db06708225c0566111903a6840d40e3e06bd0442823a421ea0aff034e81e941106009f045a8100c080e0895044982764222209a3088580e0c1902004705be8007c127212ff0382402fe1fda0ef1077280f94129611f3025b40216013e029f09a284bf40e6d006980048019c013e08ed04748239c116e08b50458822b4102a12e5090781154112e09f304fb8058402a6015900af82164036609fb04f4801a4237a099b08e7802fc010a0402805fc27dc036609f3042c83cac1b220e4707968027c053e0ce101ef80f9c13ce016f00de8259403fe02010102807e4190a01170090806841b3e00c500608216c16ad) (ReplayFast.packedGroup 2 0x40480fdc4b94021e09f304908002413ee0d55044b8115400ce0069097c80a7c19c2120f00fd827ec02ae014d00a8805541c460dd90467826f422da022d066e84a240932049b05118162c13ce0b4f042b844dc22960d5880fdc4b94021e09f304908002413ee0d55044b8115400ce0069097c80a7c19c2120f01a8805941066001900ae80d6c13c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f701ad8464410a6036f823b8107206b709f7014f848b4139e08ef04fc8305c22b60b4f04fa811e40839035184f982484112e09e3079c8396405aa0e3502a5815242532) (ReplayFast.packedGroup 0 0x37189168356206b7))))
def a2 : List (Nat × Nat) := [(51,0xc906002a014209903e81e40b2041), (52,0xc906002a013207d03c8164082028), (66,0x1ac0c005a02a013808704201f40f206802b0104052020), (95,0x3c01b00d706a83401920a804c823810e0790340158090018), (135,0x1920c005402640fa07903401840b2041), (151,0xfc07803841ba0d5043021010007d03a01a0082035), (158,0xb883300d805c0280134088005), (188,0x7e03c01ac0d5066032418a08003e81c40d006102b0140060005), (253,0x3541920c0054026410c07d03c81a00b2041), (270,0xf007003601aa0d006482a013208e04382000fa07903401800ac04801c00c0052008), (278,0x7e03c01c20dd06a821810807d03c81a0082035), (298,0xfc07803841ba0d505402000fa074034010406a028), (333,0x7e03c01c20dc06c03541920c0050026410e08003c8180090018), (336,0x1a80c906002a014009904382100fa07903401580a804101c00a4040018), (379,0x29812806602a00d806802e014009a03801800a4010005), (380,0x14c094033015006c03401700a004d01c00c0052005), (424,0xd806b83501920c005a02a014009c04c82181080790300120070018), (428,0xa083c010007d03881a009a030), (429,0x7e03c01c20d7068032818c0c005882a011c08604201f40f2074034017008203801b80c0052020), (438,0x2980e106f03601a00cc05001f40d8060028013408800c), (439,0x70835c1a00cf065031811c04e), (440,0x1f80f0058821810808003e81d00e206802e014008202e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x891044680aec059e075308948101c11b60383039280f94096e08ef083182514092503f9835381a940dee06c1036181b740db60771056f835cc0f760de7057f830a415fa07b1093e82d44112e073d01fc844cc12fe0021021780b140a9601f907fc8101c22060f2700f8822540f2a0bbf071d8077c0f6a0f4b0392410761c6e042f0778404f60012006700348483c0f6202a3093e84b9416a206dd022a81e9c027a079f00ae8056402b60e37085281eb4057b04590283404f625ca120f003382d440f4e02bf01fb8002400d207b10151849f408aa0897009e8058402ca07ad049083b941de2125b01f28109c1ffa0d7102a1812da027b0067090781e9c00120069035381a940dee06c1036181b740db60771056f835cc0f760de7057f830a425ca0afd03d880a8c013e127d05a88338408aa0e37085280adc0e7a097f0010807e4027a015f07e981eb40f12092106fa80a8608ba125a809ec1e9c07ee07b1093e8225c200e11f10921846b4180e01ef00f882454021f072500ee82f4200d3120f093e84b9416a204550456822dc11da07ad00b08054c02b2015f03d3802fc0f3d0067800484b94241e0455044b80a7c00ce0069097c8043c02060f0700d9827dc027a07a500ab8054c02a2113b086f846a403f70897020180a6c214e042f01fc404f6001212e504fb84c94235610de8087c225c08aa12e50033801a425f2029f00048483c021e01fb009e80a8402ae014d00a8805541d4a079d03cd81f6c12420507020e84164057a0b490449822340e96112907a98101c0e3a0413045d823bc0b4f070302a0c02cc0903001f020fc1f7c037e0dca820ec0fe4081b135d039a40a86027a01fb00878225c08aa12e50033801a425f2029f0004833840542016504198006402ba136103ce81e6c07ee0921020280f840a8e0d7b075e81e34236207a10603847740e9503e1844b8248407ee040707a980f84080a02bf082d812dc23620947081440a86027a01fb044b8115425ca0067003484be4081a00ff00ad84d7c1d4a02a1071b842941006073500028021a081b12e50033801a4112e0455097c8043c1aaa01fb009e808741242029f000483384241e0507068a81504214a105903d281e64057a08930446805240e9a0f5302038104c081a08bb02d381e3c1742041d020f812040f52101b0063816a603b60d4882d3c1e9410a610950916841720a830921022c80fe20a0f0921044b833742512049902028152411260998822cc24840f8e088504418225c11c209ef09ae8206c0d1a0735039b8001c07ee119b060283d4c16d60aff022c8430207f30897016780b541c6a089302a58101204c307a5039d84d741c6d021d83d1838dc214a131e809ec07ec110a0883008783554112e045509728019c00d212f9014f8002419c2120f010e8055c029a015100aa809841242029b068a8117408ae0461020c804f4100e080d04088215c229a0853075780fcc114e0f0f097e8101c0e6203e502178416404b202cf05a4822440576074701c18236c225204b7038c825141da60ce5047781e2c248a11a700598007c037e09a8809ec3384112e12f9020c822141106029f01fc84164214e02b3012c82d2411260891044680aec059e0407046d80e0c07ce03e5025b825140a0e054100de804f20a8307db03a3844a40e320ed3047781c041de6053f805981446003e0ee28283c2214110608db0705844c4037a096507cf808041faa011703f482004117611290477846d207f30897097c80fe4080a0407021784a1a07f30897097c80a7c19c2089301fc80b5405a202b702178100c0a9604b70430824fc090a07db028380d46037a035104b24141e0fb60b73039881f2c041a129a8242c1f1c1c1601bd04b282fd4040201f905ba8083421a6072d034682af4165a0a6907cf8045c00560982820cc221411060897074a81e1c0fb607e1020c84164214e02b3012c82d2411260891044680aec059e075102038236c0706112901f2812dc0e4609450769823bc22ca0708820cc1f6c053e0897039d80834015e113504bf80084046a09fd05c680adc0a960f47016a40986110a0883044b84be4053e0ce1057081eac0db206bf034f81dbc1d460b0103ed80eec057a089303a78401c0f0a085700de825940fc201ff0100807e4261e0047015980b3c07060bf503e58045c02da0261092580382077702d5082c80adc2629021d80fd8043c1aaa0897022a84b9400ce0069097c80a7c00120ce10907808740f4607a5049080eec02ca0833000c80574224203f1066e84a240932049b01108195c0b160dd504dd815040a9207a908ee8310c112a089303a68190c06e503f183d28117408c203bd03c184d1407d307cb01dfc29e412c903bb8087808740f46092100fd801a400ce029f00048338425ca120f022a80eec01fe010101de8337409320549085880abc056e02b309a2802140e6e0803004340ef60f4a0d15022e811840f060bdf09a2804f6027a096481ddc1e940f460897097c80a6c22420d15022e811840f060bdf09a2825940fb6035183f08080403f21356810ec07ec021e0d55044b8115425ca0067003484be4053e000906708483c07ee0351000a8059410660019080380874115e0921086f83fb4262a078504b280acc04b201f903a780dc6189e0048810ec0fdc200e02bf044b84be41dca0ef1049e8087424b6042f0213835ac1ffa054b0875408760f560ea3010e81e1412ca07e103fa80d6e10ae0b1e81a8c07ec057e03f7008783554112e045509728019c00d212f9014f80024241e0b71071b84294056e1315049084c34235a037d007e80404020a0cdf02148114413e2131108bb407ee021e0d55044b8115425ca0067003484be4053e00090907827cc13ee092100fd827a402ba015100a48056c1c460f2304fd83764113608c704de845fc13360351082c80dc41a2a035b040481fec1022122d04e7823bc13f20c17084b800c401860b4f04fa839841b5d037184908496c1316049a81adc248413ee029f067080d6c07e209f508c88456c06e1) (ReplayFast.packedGroup 3 0x1fb84e880afc07ee0897022a81b9c00d212f9000481d8c03660845090781d94053a0ec303ed802fc0eb2096500fc835dc0092072b098c8429405660259009ec1c4c17f60740805fc0fdc0eca0763014e81acc0d220d2f048d837d416ba015f015081d8200d300670373800240ec601b309728274408aa08ad045b847ac02c2015300ac8057c0ebe00bf03ae4019e001212e5090781154112e0ce1003381bdc0dba0b51035381b6c0d820adf036181dc40d4a127d03d88027c1ae602a303dd8379c15fe0afd0614801a4027a015700a68054c02a2015503d681e7c1242029b00fd8117408ae0461092181e240fc21125038580fe420b202b3012c82d241126))
def a3 : List (Nat × Nat) := [(51,0x3241800a804c81e40b2041), (52,0x3241800a805082640f2059), (95,0x1f80f006c035c1aa0cd064830014008804381e40b2040), (135,0x7e03381980ae03e01c40de06d), (158,0x12806002d815c0a80340100052019), (253,0x1ae0d5064830015009904201e40b2040), (270,0x1c00d406482a01440a004c821c10807d03c81a00c005602080e0052018), (304,0x7803741a80c905a028013208704201c00ac018), (336,0x1f80f007483841b00d706a834019a0c005002000f2060), (350,0xfc07803841b00d406483001680a2050026412a08704202000f20680300158090018), (424,0x3c01980a804001f40e206802e014009a03801800a4010005), (429,0xb881c409a0300100038018008), (440,0x2500a805382100d003801b80c0052008), (477,0x1c00d806a82a01440a004c825811008403e81e40d006002080e0052018), (478,0x3f01e00e106e83581aa08704202000fa06802b0140088030), (479,0x7802a010007d03881a009a03801800a4048008), (496,0x7c03c01c20d806b83501920a804c821c10808003401580a804801c00c0040008), (500,0xf005402000fa071034013408a03801800a4010005), (504,0x1f80f007083741ac0d5054021c10808003e81a00ac05001c00c0052008), (518,0x1ba0d405a0254108054), (524,0x7803681b00d506803301920a8050027013208704201f40f207603801a009004101c00c0052018), (526,0x1ba0d706a83401920a004c821c090018), (527,0x5602a00fa07103400f007002d0148090010005), (556,0x1e00e106e83601a80c905a028814009904a821c1080790340158090018), (576,0x2b015007d03881a007803801680a4010005), (578,0xfc07c03c01aa0cc06482d01500a404382000fa07903881a00c805c02b81500a004801c00c0052004), (643,0x3f01e00e106e03601920c0050026410e08003c8180090018), (648,0x7802b010007d03881a00a003c01680a4018005), (671,0x7802b010007d03881a00a004101680a4018005), (672,0x2b015007d03881a008203801680a4010005), (723,0x6a02b015007d03881a00a804101c00a4010005), (724,0x1fc0f0077830010007f03b01c40d005e02080f8070030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8970259812c4082e073701c08268c1126100700bc8101a086f09c504b24105e0f4a085904768267c19c208b7045a822c4115a081504428220c112e020d00578441c01c2078300ff808ec07be0b5d00f7807c404660895044980fcc13b201c100eb83ec41872105f066340eb602be0153047680044133e0ce1045b822b4102a0069000481154112e03f7015f845e41de20b6f0829834cc200e0fa701698268c08560ffd0228827c425d212ed08e58083401360233011d84c5a002308ed0034822141106088700048483c08aa04af00fd80bfc053e001100b08059402ae0df303d140bfe110a0883044381eb402a6015f06f981e9a03f708ed045b805dc0f3610f700ad83b9202ef015300ac8057c1dca07988008c0024095e08ed045a801a4112e01fb00088027c012a0f1d03a74004611da0069044384b9403f60ea30004812bc116e081504428220c241e0455044b80044020e0155008281e8c07ee02bf05b78414c1bea104f039081d3c0f0a083b006181f8401c60dfd03c88446c04760887075181ce4041a00af017f80e2c0cca0176817fc08cc24760187881381eba02ef0739044b830fc05a60a4f016f80adc1c8500118257823b4116e088504418221c112e0c9f06bf837cc1e1e0eed07a080f9c112607a3080681e44223608ed044383a8c0f0a07e1044b835fc112608950257822dc116a0815039c80834015e02ff01d6808ec173a001100d9806c4035a122700e78270a002308ed039c808340f0a0885035f8220c0d3e0b0103b781b6415c204af0473822dc116a08b1040a8221c112e0f1d077481d3c149e02df096383dfc02ee016d06fb80314030e0011068040eb611da08b7045a8205401c20a3b053e8210c10760847038383c740e42122703a780324147d02ff81c58268405a606330043407ee001204af0034822141106088709728483c08aa089700a98057c193e0d7f06f983c3c1dda03e7044a8224c222610c903c1805bc2236081503c184c0c0e0a08ed0474822dc116a0737010684b1c071609a10169818cc09f90069800484b94241e045505a880a7c00d201fb0670827dc05fe001b00b0805941066015700ae8355413e609fb04f482484054209e7042b8493c016609cf047b842f4015e037b81c08278a05430921015083bb205ff12e500fd827dc00d2120f05a880a7c00120455044b8388c05fe09e900ac805440292015b06aa827cc13f60dd9049083924141a08f1047b8266c13f209cf004a8030c016601bf09148345419ba1253069940bfe00d20455044b8388c03f60ce109728483c16a2029f0004834dc13c6020d004d80bfc1aaa09f306ec824841c9208f1047b827e4139e03010081808c409660eed02018337413ce03e7068a84932060309f3004d827dc16a2029f0116833740932049b01108162c169e114b00ec8032c17960d46817fc4b94241e0b51022a8002400d20d3704f1802bc013601fb04fb83384053e089700af820d410b200e100ff8264c1e4602db025983bb4258609e6816dc27dc12ca0bb504f38273c123609da80fdc01a425ca120f05a880a7c00120455044b8248c095e08ff04de807ec1bb208bd045f8388c05ae0015000d805840026015700ae80dec0702038b04f9827ec13d2099b04f183674041a00af05a78031c2476121106a884c1c169600ed055880c3a03f7000904c98263c14260843069e401a625ca120f05a880a7c00120455044b822dc11da09f300b08054c02b2015f04fd827a400d20ce104fb82164044e01fb0112812cc03660403077680f9c13ce016f09128493413c6035104e74089e01460095004d8341423d101fb8972823b413e6006904fb8216419c2015904f48225c116e0009022a8057c1e82015304fd80584116a08b1045682054241e0b51014f80b6c195e0eed05ae8342403f602270251812c40612030104fa846f4056609a302ce8266c0892044302258473c23ba043704fc82d3c0a460ccd0662834ec213902db84fb82d4413ce096500de8441c03fe09e3053e80384139e00b9016d8294a044f12e50476827cc00d209f7042c8338402b209e9044b822dc0012045500af83d0402a609fb00b0822d4115a0815090782d44053e0caf077682d741a1204a304fa807ec070211bd01598268c1e4a095f04cd8110c1bb211cf08ee810ec086e128f044c827e4169e0a6b029183314245a0ddb017f8273c09860e1880fdc4b9411da09f300af8056413d20eed0657801a413ee085906708058411d208b7045a822c4102a120f05a880a7c00120455044b8278c015e11070070807fc13260bb500f78273c0382041709158226c060611cc8034c4b9411da09f300ac827a402a609fb00af80584241e0b51014f8002408aa0897064f812bc195e03e706838279c201e016f00348027c044e123501d6401a625ca120f05a8823b413e60159044b8057c08aa0009064f832bc13ce016f00a9827ec095e0d070807827a407ce11c306bf822dc1e820161045a82054053e130304e7801a403f60381015980b6c1e4a097104d1837cc08860e19021c812fc07f3052306ed407ee08aa120f09728002411da09f300b08057c02a609fb00ac827a4112e0c9f065782d44053e09e702578341c201e081500b780f9c260603ad04218278c237601fa81d6c273c095e089704c7807ec06a3038104e4407ee139e0b510476827cc13ce016f02578341c201e0897064f80f9c11d208b7045a82054053e09e30106802bc258e12c501c583c941be608d501d682f3200d312e5090782d4411da09f300ac8225c02be045500048327c195e09e700b7827a402a609fb00b0823a4053e046f02178234c11ae0f8906ec8266c1326098f050b8019e10860c848004c4b94241e0455044b8002400ce07650373827441d86076303ed80a74108a01b3003484be403f6015700a98054402aa076103ae847dc05360d15022e80d440eb101fb80348019c0dce000903b1806cc241e0765014e84b9413a20d2f022a81d7c03f6075d00ae8056402b60e37085280af40ec101fb89728019c03f5) (ReplayFast.packedGroup 2 0xab9011940eb611da001100bc81eac133e0ce1045b822b4102a006900048225c07ee02bf08bc8414c200e0fa703a781e1413460095042b8441c0e710179847680044133e0ce10474822dc102a0069000484b94241e0455044b8054c02be03ad03d284d1402f20eed04dd81e0c17be089300b782a9c2239017983d282164222608ed04cf83384116e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11d0098c04c403e5043b83d58267c19c208970259812c4082e073901c08268c11261007020381e1407ce085703f0806f412ca0bf500ff80804178200e0820bc0834015e) (ReplayFast.packedGroup 0 0x225c2b240893))))
def a4 : List (Nat × Nat) := [(4,0x1920c005402640f2059), (8,0x7883241800a104c81e40b2041), (51,0xa003000f206102080f8070029), (52,0x32418009904301e40b2041), (152,0x2e00f004001c40d8050027812c06000f), (187,0xe806a034019209904381e40c2059), (188,0x3541920c005082640fa0790308164082018), (195,0x1c00cf064826410e07e03c81dc0c0037), (253,0x7403501920a104c821c0f2059), (275,0x1ae0c904c821810807902a0104072018), (336,0x3f01e00e106c035c1aa0cd064830014009904001e40c0048), (365,0x2e00f006482a414008e044021810808003e81a00a0030), (383,0x3f01d00e006c03541920a104381f00f2059), (384,0xfc07803601aa0d0060028010c08403c81a00c005902080d406002f), (424,0x3a016a0ad0548264110028), (445,0x1720a904c8218108034), (470,0x6b83541920c005082640fa07902c8120082018), (508,0x3d41d40e6072035416a0a2), (523,0x7c030010007d03c81d80d004101c00d4060020), (539,0xf006602000fa07103601a00b8050026811006000c), (541,0x1e00e907003601aa0d0064830015209904381f40f2076030015c09004101c0080030005), (548,0x2e014c0780330100071036014009e04d02200c001e00c), (549,0xb805302820f006602000e206c028013c09a0440180080018008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43b03874195e09660461022b811741a2a115307dc834dc053e0bf306708225c041a00af020b84b5c046608110415848ec04760245051d803240186068b020380f9c085e12a5016780b54251a030704468199419a2072303d9813cc0cad068b825982fcc25ae00c300648225c112603f3044780b44060e08bb083d8195c0ccb126500f8839140f15065788a481c8c08770a39083240a9600d2000900088454c08aa0fb9044b8483c030e04fd05f9834dc0c66063b00a884574029a029f06708221411060887097281afc0d3e0ea303a781ce40f560b01021d826ec08060f0f07768224c07ce10d708ca81e44228e0a6701528450a087707390057808340f56074f014f833840966043b011980b341022023b012283b1c0c87101d051d418ee1a6e029f06708225c0f46073703d2824840a0e020d08908345408ba129103c1812cc18ca12248319c0a7c030e0ce10008801a40012120f022a8054c106a074d039b81e94015e0b5900ff818cc1236078305ef84b020c6707a5042c80834053e0ce1044b8167409660403077680f9c0f06062b80b7848920b3b07a500f782ed417be070505ae8152e111e09da827ec115400120011069b80a7c00d20bf300c38338425ca120f044b80fdc057e0b71071b82dbc238a100708e38028c085e119508e480a6c0f56074f039c81e140f2207210152c030c03ba114480c3c004400d2000909728483c08aa08970491812bc11fe0187000a8006c02c20165000c8055c193e0d7f077281e8c112a089301f98223c26c207a701b4822ec1dda03e703f4841ec02f2026d81c0840da02f31345039b813f402f1018784918004400d20009090781154112e0187013684c9c054a029f03d381eb402a20155024c81e7c193e0d7f02a1c10bc09870893016a409b60022006900048483c04da04c303cf8056c086904c38907801a400120011022a82fcc04da075300c381eb4095e0923044b8130c01fa0155008081e9c07ee0e3705b7836740812042f039281ed40936021505e5811dc1fc607948261c483c00d2000900088115417e6026d03a980254030e07ad047f812bc124612e5044b8327c1afe0fb9077283c3c1dda0f1908018224c07f607a703ca81e24117602d500a68213c085e0499024d81634031207b5089f83f8c018e059d0392409b6030e006900048004408aa0bf309078225c04da043500838056c26be079b03a582dc4214a0d9d01c58487c0e6a07a100578457424750435847f812bc124612e5022a8225c1afe0ee504498223c05aa1059045d823741e7213648136c01a400120011022a82fcc1a6e026d004a8026e013607288136c115400120011069b8061c00d20bf3047f812bc124612e509078225c0986026d007f8041c02aa0101008281e8c0e9a07370106802bc0a96089304488150c0812080f01ef81e0c086a038b091d81ea40b1a0499068a84884244a051482a5c34dc0e6e00af010681e8c11fe02d5016880adc07161223091d81ea40b1a04990613834540f06026305c081456039e051482a1c34dc0e6e00af010682fcc0e9a07a3047f812bc12460897044982244111a02bb0204822ec07be043501c5848ec0f5207e903d18248c110a08830805816340f1e03690641837f420f61063038f410d621620abb015780adc09f9026d82618115400120011069b8061c00d20bf3047f812bc124612e509078225c193e0d7f07dc83c3c1dda0f49078c8454c200603e7044980fec117602d503f480adc085e043502a5805340a860499024d8163404da0729039f81ccc2316014505e58031c0e1e113f02cec178c1f7604f109a7409b60fd208ff025781f1c112e020d005781674008a00710076809b402820a3b084280eb40bc60ee1094f82c440ff608110415820bc1e060e97006582f2c268e0fc3078f8189609e2013682f1c210c107605d3818781736063603528022c011418b9059d805780834171a023b013c808dc14760071003a820dc05be081d0424825b41086008705b98105c1d2e082b0417848ec268e136882a1c002411fe04af0008801a4110e12e5044b83a8c0e720a6702a1405e6041a00af00bc4152e11fe08bb03f484c040e6e136d027e8150e041a00af0997805e2098704550004800441a6e0187003482fcc095e0923044b80fdc057e0b71071b83b9416de040901c5810ac01fa010700aa804041ffa045104f884ba4059a047d023b80bfc015e0b8d011d8128e147603ad81d68030c0196075481d6c1c9c018e0710817fc1ca40e1e073f07f181cca059b074f039c81ebc0593020d0057848ea030f0009047f812bc12460011003484b94241e0455044b8054c02b2015f00b3820d402ee115d064f835fc1f7210a7077283bb41e32100301f38224c0e6e07a70980822ec05aa020d005784d140fd202b7099780cb402f30ce301874004600d20009097281154112e08150456822d4116e08ed000883384133e0179000d8058402ca001300ab80574059a02c903d581e8c21320fed077882dbc169602f3086b81d3c10ae11d707d0405e611da001104cf822dc115a0815003480024241e0455044b8061c02f207b103d680bfc10b2015300af812cc0f4e03f7015f83bc416de105307d381c940ea602d3004a810ac1f5601fb84f881ed2030f08ed00088267c19c208ad040a801a4001212e500fd812cc096203ad03d581e6c21ee014907f682dbc20a60b4b039081d3c0186009508ad8038c0f2200eb011d84674030e023281d6c002400d201fb0259823b40022099f0670822dc115a081500a9805640f32079d01fb82dbc20a60859038e81d2c21aa009508ad807fc2302078d08d081e8202f308ed00088267c116e081500348002425ca0455044b805e40f5603ad00838055402b6010103d18457c057e0b6f082981c840e9e0fab07d040eb611da0069044384b9402f20ea3000883384116e0815000481154112e03ad03d18053402a2115f021d83c3c1dda09bb0201846540f22089301f38446c089707ab03c2806f40fc2099f039c802bc265e00e10093807fc0895) (ReplayFast.packedGroup 3 0x77015108ae80534053e02a50283800ec137601d582a18100a00770461022b811741a2a1153044b83d0c1f720d37014f8338409660657039d849240e6201bd04b282fd40402020b0103800ec080e03e702178045c059e02d503f480c1c1c1d003b814f82fcc0e520ce1039d812cc0e62096500ff819940406020100de822140d5a0883034682c042492072d03658221c112e089301fd80fcc111e02d1039980c1c117607e9083d8046c08760109008581fec1056082f057482bbc14920adb05798075415b20ad3009b82cac1bc60aeb00c2800ec15da073f03878234420c906658053833020877073b014f82a1c234e115b0064803140e7e))
def a5 : List (Nat × Nat) := [(8,0x3241800a104c81e40b2041), (29,0x7e03c01b00d506803241800a9050026411008703e81e40c005902b8120082018), (34,0x7402c015a0a905302200d2025), (77,0x16c0b403c8104072036), (188,0x1d00d606603001680b005682a414c09c044021c10807d03c815808804101c0050018008), (195,0x3c41920c004c81e40b2041), (234,0xe806e83601aa0d0064831c140099044021c090018), (253,0xfc06c035c1a40c604b01f80f8056), (310,0x3541920b50548280132096), (356,0x3e018008003f81f40f206802080e006e035), (358,0xfe07c03801800b605a02000fa0790340180082038), (383,0x3f819c0b605a02b810007602f014008c034), (470,0xfe05b02b808203f), (538,0x3c41a80c9054828013208703c8164090018), (549,0x7803801980c005a01f40f2060028013c08804101c00c0040005), (593,0x14007f030016c0ae0400104078038), (609,0x6c031c14009904a022010e018), (638,0x35c1aa0c906002640fa07902c8120082018), (650,0x10007883a01a00b003e81c00da04d), (677,0x68033418e0ad0548280110087), (718,0x5c01f80f006c03581aa0d006482a414008804382000fa06802b0140090030), (742,0xbe05802bc15a0a6052823811a02e), (745,0x7402f81600af05682a414c08e046822005c028), (753,0x7402f81600af05682a414c08e0468220082031), (786,0x29c0f1077833815e05e028013c08c00e), (789,0x1f80cc06001f40f207403881840a004d022010406a030), (793,0xd606a83241800b605a02640fa0790308164090041), (797,0x1f80f006c03581aa0c906002a414009904381f40f206002b0120082018), (801,0xa003b81c00c0054821c10006002080f0070037), (818,0xa0030010007d02080ec070037)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49b02c68166c03120767029c83f8c0e260fbb0278813841bb600d9014680a4c026e0b9d03fc80114160900d9860680a1401b2024f01a983144062a0dfe8083c00ec001204af002c81d8423d612e504e88483c0eca0455044b80fdc255a0b6f06ce83b940812071303b380594020e0d9b05f982dc41c6e072b03a080e2c085e020d010a82e2c09360293023b801a617aa075a802cc4b94007609d100a98057c1dca075e801dc0024241e0455003480044030e003b000d8058402ca083300ab8057400b207b103d681e9c0f3e02a3049080fdc057e0b6f077880a8422f20ee503928490c24b60fab0213807ea00b3003b00ae8055c0032083300b2805840036018706708004400d2000909728483c08aa0897014f813f400b2136103ce81e6c07ee0b6f08bc83b941f820d33038e812a40a0e05a103d0835ec232e0faa8283c2dbc0e3a02bf01fb81e6c0f3a0ce1044b83af408f20e0907d981d2c0a62056d08ad838f40f1904fd84438206412420915048d8437c1d4607a303c881e140fc20b6f00de81c84060f01dd06d2403c6163e01f2802cc0a7c0076015704198059402c2001b00c38338400220069000484b94241e0455044b8016401e2030701188089409660fa3080f8337408060eed08908224c1a2a042f01f381e0c17be1221016b80e040e6d0307814f83384112e0307027e80e040566103706b58224c22420407020280f9c077a1288827ec1cdc07ee02bf05b783bc405420ee503878492424b60fab0213827c40e7d0307814f83384112e00af0070807fc060e112102ce40c1e053e0ce101fb80afc1de20ee506998496c082e042707fe8075613e212e88078c0164053e003b00ab820cc02ca0161000d8061c19c20011003480024241e0455044b81e94057e0ef10150845e41dca125b068a810bc1ad6038107d380c1c0606073b094b84a5411561246802cc0a7c0076015d00ab820cc02ca0161000d8061c19c2001100348002408aa089703d581e8c16de0ef108bc81c8421ae0965042b807fc220e0c8b039c81d3c05660258801dc061c00220069090781154007607b10151801640f5a0921007881e7c02a2015b03d38141c214a05428078c483c0076005903d682484030e07b101518338400220069000481154112e00f1008380554020207a701fb80afc16e20e3705b780e2c0e4a0cdd021483ff408a209f109748452c0f6900f18907800ec00b207ad04908061c0f6202a30008801a400120455044b8141c01e204b300ea8407a01e3003b0907801a40022005903d68248408aa018703d880a8c0a0e041d03d38053408ba124302308115c0012115307dc834dc0e7a0adf06b981eec110a06c1044181a9416020bf303a981dc40db600a306708221c25ca089700788471c05aa02d103ca810bc22aa0403020381c94060e03fb0447822ec20f6047f08a081ed208ff10650130c120c199d00f1844181a940d820885044381b6c0ee20adf06b981eec1bce0aff057e811740f1207e10490810740f4e1243022b8118c22a60fb9069b81cf40f6202a305f981d4c19c2089705a48224c111a02bb02038101407ce042f07cf80b3c0e16030701038453c173a115100f8803c40f6a0b6d00ed82fbc0e4900f1807881ec403e201dd03ca811fc2045020780638030c0f6a00f1883281c9200b3003b0034800440146000909728483c02a611c903d3400ee030e001100348002425ca120f022a8225c053e003b01038016402b6135f03cd82dc41c6e10a5049080e2c0e6a135d066e401660076020700348004401460187067080024241e0455002c820641242091b086f81e6c21ee078500a484294238a017500de803c4244207388051c1154112e00a308ae82dc402a21122802cc00ec040e029f0034800240022045505f98061c19c212e509078225c04c2014d00a881e740f360ea503a58141c1a2a04fd01c084164213e0b49044982234080e0fc104ed8104c0e0608bb0059806fc0fbe08f1038e8030c147600e90077807fc00b20089002ec01741b4504fd83ce83384112e073509ae80b541126088d07e08407c13b6129303814098600760207014f801a400120011022a82fcc030e12e509078225c09fa0507068a80984214a105903cc81d340f4a0893044680524080e0fc104ed8104c0e0a08bb0059806fc11e2104d091440986007604fd022a8483c030e029f00088081c00d20507068a83384001212e5044b809840a86073709ae80b541126088d07e08407c13b6129303824150e110e12e5022a838dc22f20458827ec081c00d2000900088115417e60187044384b94241e0ea303d181e6c0f5603f7015f838dc214a0b6f08bc80524000e0d3308e381ce42432043b842981e42040f001100348002425ca0455044b8054c02b2115d08e481e620077029f00c3833840022006904438002425ca120f022a8225c1a6e003b007e803fc020e015f00aa8056c0202010508ae8081c12420915048d83a8c0f46079108cf8112a040f0d37014f82fcc19c208970103813f407ee02bf05b8838dc16de043b01c581c3c0e760cdd021483ff408a209f109748452c0e7d04fd869b80a7c17e60ce1044b84aa4077a038b04d3830bc0936089102c581a0c22dd043b8057808341a6e029f05f98225c07ee02bf05b8838dc071602b7066e81174085212d704f8848ec2446078b05c081eca040f029f06708225c0e9e073903d181eac041a00af01fb82dc41c6e0b6f01c580adc0e4202cd090c84754091a08a70811400ee08aa00090008834dc053e006905f98061c19c2088504418221c25ca120f044b813f40c66063b00a68054422ba003b040c822e412420915048d8437c15c206d9035f81a7c0ede0ea303a781ce40f220785058080834015e0f4d00de8451c0406020700d980c3c00520f7f021d81f24244202a50225410ee015e020d014f82a4c253e02a580b684042040f01bd00578221c12ca01ff013b8354404c6016d08ab4080e096604b105fa400ee112e0455003480044241e000900c3813f417e60d370319800ec0c75) (ReplayFast.packedGroup 2 0x9022a8058402a6015f03af847bc1de207e1004cc0f7c0eb100598972800ec13a207c707618483c0eca0d2f000481154112e04af047f8016423d60761008381d7c02ae014d00aa8366c17e60fb908a983d2420060c9f06bf83d0c1e820f0f077683c640e560741004c83f44112603fb03ad81d64041a02d5042781f84056e042f0219810ac0932))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x455044b80fdc16de11790990802fc0e260759041e8215c12ca07e100de80804022e0463066f80e2c1a66016505b840366241e003b03b2801640ec6029d097283b0c13a2) (ReplayFast.packedGroup 0 0x5fc1d8c053a12e50761827440012))))
def a6 : List (Nat × Nat) := [(29,0x1920c004c81e40b2041), (44,0x7883541a00c906002640f2059), (46,0x17007802000e206c03400bc056027), (52,0x5f81fc0df067030010007f03b010006e02f), (76,0x1aa0c90628300098040), (81,0xc9050026410e07902c8104072018), (95,0x3f01e00e106b83541a00c9060028013207d03c81800b2040), (108,0x6a83401920c004c81e40c2059), (120,0x3c010007103701b00a00300100038018008), (234,0xf706c035c1a40c604b01e40ee056), (257,0xf0074832415208003c81d00e206c02b8140070030), (259,0x1f80e106d034015a0a604f023811008703e010407e037), (304,0x3fc1c20af050027c12c08e), (338,0x1bb8afa0a203e817409a04202080e8044021), (387,0x3c0100071036014009e0300178080018008), (541,0xe006701c40c0051), (575,0xff07083681a00af0568298140096047022010e02e), (638,0x1e00d106482a413208704202000fa06002b00c0040008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17501b2815b60566079a82a1c07ec1246099f048d800ec001208eb09728483c02c2015300ac8150c0f3e079d03cc846a40f0208470852825941e76073482a1c00ec001208eb00b08028c02a601fb04918267c1236091504428220c110e12e509078426c0a8606f7036d81b0415be07710352849f40f6207a7039e81e240f2a0d73071b81eec056e0de708844150e02c20009084d8054c03f6092304cf8246c241e0543037881e940f060bdf039b8210c0366016f04b2808341a89054380b0800242136003b04758028c106a015f00ac8054c03f6092304cf8246c122a08af040c84b94241e0455044b80fdc057e0b71071b83fb4056e0543010f83c1c1e0a108f053b802bc07ce042b0228827c425da113902b6806cc21da008682b6c1bd40dda108305374150e056e02bf041a8267c0f8e054305d5842440e7606cb035681cb40d1a073103998313c1086016f04b2806f40402020500fc833bc0092004d039f820040fb609f1008b82af4085600f58438803d20a87020d00578150c10861349074a814b41c150543837a81bac108e052d80b78498a03f7003b0004823ac241e0455044b807ec11fa0385010e81eb4053e052d03228055c02ba063d03d181e6c139a03f7015f82dbc1de20d6b0325812bc0e4210d7021581eac1076085707fe8114413e20653086d414b6241e01fb010e81eb4053e000901c2800ec11d60455044b8028c16e202cf016881e8c21ee02b304498054402aa115307a481ce41afe04070259808340f5610d705ce813ce108e12bc810ec0024070a08fd001d823ac25ca120f022a8225c02c2015300ac8057c02ce00a305b880b3c05a20fb903d381e64055e02b701598224c1c221345039b835fc080e100703f480834015e07a501f381e0c17be107b0043805bc17860a9280fdc00ec001208eb09728483c08aa089700fd81eb40de6029f010e8055c02a2015503cd8426c0e72020d0279814b41e0e0ffb020183bb4112603e70533414b60e7206f3004f8221c1d46130f08958141e046a0b9c8279c07ec043a015103cd8055c0de6009f090781eb4007608870004823ac25ca0455044b80afc264a03ba810ec07ec0de6009f090781eb4007608870004823ac25ca0455044b81e8c057e1325010e8005402ba131503cd810f606fe0dc0810ec1e8c057e06f3004f8221c112e03bb010e407ee0076000909728483c08aa016100a98057c02ce10d902548426c03f6043d037881e9c0f4a07370421821642072020d00578480c09e6100703c182f7c02de12608279c1bc41086109b039b81d340f4a08350442823ac112e089301f98223c13b202d5016884384212a02af01e2843ca0953015900a98058400760009047584b94241e079f075281e640dde0e37085284c940e6a0f01005780084000a0079052b410f600120901001d823ac02c200a3086c8059c02be015304428220c110e12e5090781154112e109b00fd81bc40f4e074d039b80af41e0e0f9d07fd83bb41e320ee701f38224c1b7e1301016a81fa4086b1345015b8021a057b07a7084d81cdc015e020d03788210c11d60897087e8224c111a100704dd8101c0f0604ab01f38215402de1105091a81c142602134504bf8008401ce0235003c801dc1416007f05c6407ee02c20009084d800ec11d600a300b38057c02a6088504418221c25ca120f022a8225c07ee02bf05b8838dc264a0ef1080380adc07ce042b07fe8114413e212e90976807ec0dee06db036082b7c0ee206a5039e81e2410860d7303dd8379c15fe0afd061480a86236e097e80fdc0e1c106a00d905d5842440e62073f042a805bc018e01a100d380a3c048612f1050540366171a0235012183bf4017f085500b78068200770009047584b94241e0455044b82d44053e00bf040c822bc11720923049082454123609f704f9827d413ce084700b08054c02b2003b00b7806f41c4609fb04f480e14044e109b01678278c056e020d005782a4c04c602770681847f414660f78805fc002425ca00bf06aa827cc01b20107847e80e14217900d9822a84b94017e09f30004823ac1aaa01fb024c8483c16a2099d0083827dc036600d904fd8055c02a209e9084d80a6a01b312e504ce8041c13ee01b3004f8210c08aa00bf04f98002411d60d5500fd81264241e0b51093480364169e0013000c8057413d20187014dc08b413c501078972802fc13e60d550004823ac241e0455044b82404137a0dd907118055c02ba09fb04f4849a4020d01fb81ea80f4c2179018784ce823ac06fe02b30928842f413360d4f06794041e10660b4f004f8210c13e60b51014f823ac120205990536842f409320c27032480de406fe064704f38266c13c600c7010a80834015e0d4b00728193c04e200dd899b8098a01b309f3093482d3c11d60897071182d7c1bb20e4901ea82404143a0d7b0878811f4231d00bf89728483c16a2029f0004823ac08aa089700b08054c02b2015f0711827ec13d2109b04f180834015e003b047e80e141e8209bd0715825c414320a11049b8350413ee0d170296833c4145a09e70517832bc16ba027702218098c00b30a6b021e400ee25ca120f05a8805840012015904f48426c13c600af00a9827ec044e10d904cd823ac08aa08970711820d4053e099d08ff8210c132600e5006e8285c018e00c3067b827dc169e09f9027982164036608f308774002625ca120f022a8225c0012003b069781d9413a2005903ae8057402b2015100ad847ac0ec2075f021a82484255a1179065984294057900598972800ec1d8609d1090781d9400120455002c8248c1242091b03b08359c0eb2016100a98057c0fc211ef03af4016625ca003b04e88483c0eca0009022a8225c00b20763014e8036423d60761005f81d7c02ae015506cd82fcc1f7211f7014d8454c0e560741068a8117408ae009303ac806f4020e04b3080f8100c11260cfa8083c1d94041a076108f581d8c053a0bf5092c8205c107a06fd06f281c4c114a1065015d811fa017f003b006c81d8423d6120f03b280164017d) (ReplayFast.packedGroup 2 0x16100a98056401460b71016780b440f4e079903d281e0c17be02af015b822442136016f09a281cdc041a00af079482a4a02eb01fb04918267c123608b904598206400760887000484b94241e0543086f81eb41d4606f3089d81e14108e07db03f08027c12ca01bd08928080403f20707098783b74008e039501bf82d8c0f960a5301978045c1282))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7390106802bc17ea007103318196c1995058b844b80fdc057e0fed07608150e05e6074e81cac002402ea038500fd8248c133e091b045c800ec11d612e5090781154112e) (ReplayFast.packedGroup 0 0x166e059e02d1084d80adc1122))))
def a7 : List (Nat × Nat) := [(4,0xc906002640f2059), (29,0x19209904301e40b2041), (44,0x7a03601aa0d206201840ba054), (95,0xb0038010007d030817809a020), (108,0x7c03801980b9054021c10007d03c81d80d006102f00e006a020), (110,0x17c08003f01e20ee06802c010007d03a017009a03c), (122,0xa203100a8048022810804a004), (131,0x7083241820a9051026410c084), (186,0x3801920a804c81e40b2041), (195,0xe106b83541920c105a82a014409904302100fe07903400e002c008), (253,0x3801a00c904c81e40b2041), (270,0x68032415209903c81840b2041), (333,0x7e03c01c20dd06a82d010c08403e81e40d0041), (336,0x5402100d004d02200e006a0300148050010005), (350,0x1f80f106c03581aa0d00648304150099043821010007903401840ac04802080e006e018), (458,0x38019209903c81840b2041), (538,0x6b035416809c04c825410e08403e81e40ac04402080d405200c), (542,0x35c1aa0c105a826412c088), (596,0xd4068032415009903c81840b2041), (633,0xbc83c010007d03881a009a041), (643,0x9483e010007903a01a00ae038), (662,0x3f01e008003e81d00e20680308134078030), (673,0x1c00a9053821c0c0036), (694,0x1c00b504c82540c0054), (709,0x3c01c00d706482a413208e0438210100068030014009e041), (717,0x4d01e00e006c03541920c105c02c01520a004c822010e08003e81e40e206c03401800ae05002080e0060018)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd02178080403f20bf5020182df40416093f017c812120643029f010682e1424ca0235077e40a360012109b044b8115400760fef001280af403f600a1014f805d4124208eb09728483c0de207a503a681cdc1086020d0031812640936059102cb80f4c078e07a9080b847ec1332126d011a80914111a0809014680f541c82096504e9831da051b06f1042181e94053e109b039b808340e9a07a908e981e3c112e099904468031c179610170490823ac2242120308a583f741aca071f04d8840ac0e090063895381e92004b02bd00fd8028402ea0921001d8002411d612e5022a824040b320a6d024c8249c08c20025000a8191400320157037884d14008e073701bf80acc110a088304758225c206e0893015d8101c11b60a37021682e9c07b900478421819042625002580ba81154124202bd0004823ac0b32049902308345414da092706138240403f600a1014f800ec110a0883044384b94241e089707f78426c06ee014d00a88055400c606e3036581ab40e5a068d039481cc401be038701e280f2c090e042f0218810a40806040702528127c07f603f3044781ccc23160dbf07e681fa420f60025002380c840a76053904ad82574090608db08608209c131a0aff018a80d52008f118b039981b8c10860731039481cb40d96029f0281812a411b60483039f80bfc200200c707d6831ac135e0287014580a341bb607f9002380124022e0cad0433800dc0f96087105c4412a60e66068d039681ab40d9606e3014f8209c11a21075024882bfc09d603558614812a20643107b01f98462c111e03fb044a81cc40e520599014f82484110a0883044380c8411b6048300a2839c405fd032183f481ccc0d1a072d035681b2c0dc60901014f8209c11a21075024882bfc1852121702bf81a040a32032101aa812a6267e070e8012c1ccc0dc60843039480a7c110a088300e784cdc039a04a900128236c0906073f08008031c1f5a138304d780a4c0ff60b9d0176c097c01c90025834681ab40dc6088504418221c11a21075026d82bfc1a620afd001280bb2090f03c5044b83fbc0e52068d035681b8c1242088504418221c11d602d5065b82244111a02bb06df8236c2182107b057f830a422520aaf05d64037e1242089704cc80b3c112609728031c426c112e0fef0490823ac0b32049902308345414da0927061382404053e07c704428220c110e020d0057815c413660999015b810bc08620429099980f2c171a04f702018101c04f20293011a808dc094a049f01f98223c04ca0efd0038801d41b7e084b05048073c266e0837040e81fa420f604a900318210c15560021019a8255c09b608db04128120c090e131d09a383f3c146a00df059084da4037a126a8031c3aac0dca0e27003180cd412ae04db06ed8236c18a20483061e838c20ae3020d084d8225c1fde0927048080a7c110a08830443823ac1126088d015d826ec080e0dbf046d812ac094a049f02178109c085a107b01c8808cc059e0235027b83bf4039e133700e6812a409b60d31063d8389c1d5504db84ab8499a09530573029c40dde2136089707f78249c1202029f04428220c11d606f103c184d140e9a07370421800840fb60d770106802bc04d60235002d8017c00f2134905c08098c03c20077015b8073c266e0063016780b54070e03c501e582e3405761017003f8020c11b6037707cd813b40ae2098d03fd836cc0e3d01fb815e805d41242003b0004823ac08aa0897015f807ec07be0645032a8055c1dca0ef101f2812dc128e0ffd02158109c1ad6043581e98126207bf02bd0004805d412421269001d80afc07ee08eb022a8225c1fde0cb305b880e1c07a60499020e810bc08520155020483ff40ce60947029e824c4096d01fb815e805d41242003b0004823ac08aa0599024c807ec02ae0155020e407ee00760883044280af402ea0921022a8002411d60b7f0536811ec0b32049902308236c184e108b068a811f41af60901015f8420424d203f7014f8483c112e03df03228004c0caa0019032883b941de211c30252810bc084e0d6b07c683ff4078a03cb0329814f4126a095b04ae8263403f6051903268136c09ee0315084881ca42252070e80fdc1f1c0c9e01fa81efc00ec0012017504908422c1a2a0599048080afc07ee029f04758483c08aa089707f7832cc16e2041d0217810a4070e03c501e5803f402020671020483ff4094a049f0339814f4126a095b04ae8263407be051903368136c09ee0315017f40f7e0f8e066f00fd40af602ea0921001d8221411060887000484b94241e089700b08054c02be04a9084d80af40dee06db036082b7c0ee206a503d381cf410860d7301fb832cc264a0ef103dd8401c056e066b06f38481c0f1102bd80ba824840952000900b08426c02be0153001d8221411060887097281154112e02bd078384c94211a0405020183c640de2073701e88224c0cd60dbf04d981fa411ba0434815ec05d4124204a90004805842136003b04758028c0cfe019d00cd8065c21b2016700af8054c25ca120f022a80af4240206f103d281cdc1086020d0057849640e0a03df03c182f7c24c103df84908225c07be0eed033a8117411460b7d01cac24e4082902bd849080e54057a074c81cac19ec0b320901084d819fc124208850441823ac112e03f7015f832cc16e20ee507788107423861007015780f14079604a50215812741ffa09f10238811ec08ee067d029e8236c126a095b04ae82634072a0519033b8136c062a04f7084881ca40e66073f03878210c240904f78106802bc14560b8c81cac1f1c0cf201fb827b80cf414c50175801d8002425ca120f00fd82064115e08b90491824541236099f00ba80e5421be07ad03c881e14037a05a102c58166c21ed05a1842380e14133e088504418221c112e04b30850806cc1f5e074f018682d341e9d059b890780e540f5a01fb086f8246c0f0a01bd0423824540f22000900ba80e141246099f045c822bc1032003b047584b9408aa089704b2807f40b1607a300ab8028c0b35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15100aa8082c0932049b02c88165c07aa03d301e3826641c2202cf07a48224c1122088d046e8101c200e03e5083d812dc128a02f9039d849240e7e084708a580c861ce2070e817cc0a7c041a0233011a809141d7e0efd0423825920417109b014f8248411d60897068a8115c08c2045d006f80e1c07a212d50421810640642124903988121c12ca) (ReplayFast.packedGroup 1 0x51b08eb0320808341f0e0047038284d14104602af05aa4082e004a02bd00fd80284053e01750490800ec001208eb09728483c08aa0897084d80a34029a))))
def a8 : List (Nat × Nat) := [(18,0x1e20d506482a013207d03c81a00b2041), (35,0x1820a804c81f40f206802080e006a02900c8050010005), (49,0x7e03c01c20dd06b035416807d03c81a00ac041), (111,0x3841ba0d806a83241700a004c821c090018), (186,0x1c00c904c81e40b2041), (253,0x1ae0d506482a013207d03c81a00b2041), (261,0x1aa0c905402640fa0790340164082018), (326,0xdc06b03541820bc054026410e08403e81e40d005602080e006a0300148064028008), (350,0x32415009903c81840b2041), (374,0x28008003e81d40da04101f00e0060020), (380,0xf8078033015008704201f40f20760340104070035), (400,0x7702f81680ad053023806802e), (458,0x7483941b80d0066831011804c), (495,0x3c01ae0d506482a01320790340164082018), (538,0xe106e03601a00c105c82800c0041), (621,0xf607a03bc1cc0e406902ec1560a2), (635,0x7e03e017208003e81e40ec06c0340170082035)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x653031f801fc06ea101a8179c1914112e08fd01c2818f4139a04af03d2844840c96088504418221c1126089104468101c06220dbf01f3818e40fd20b1309a282284183a07048162c0a7c0c8a0897047e82484070a063d04e6812bc0c9608eb01fb80afc16de12690778835ac1b8a10070217810ac09360ffd023b8194c232a02c5039d81cfc0e1e084708a540b16053e063d032a820cc070a08fd0106802bc0466023b011b808e400e20639018882d2c05e603ad007280224108e07508105c05d412420003010e80024070a003b04758483c08aa089705f98266416e20893044882234004a020b03d881d4c0f4e02a304238427c029a0155006f8401c0932049b092181644078e07b500c58031c229609b1015e81c92041700090475805d4124208970001823f400760385070881fa408aa02cf015b80abc1332089105b88426c0146021d097280b141e9204b3010540b1611fa00ff00aa804140cc21345039b80c44041a00af032c8316a0417029f044b80e141332089304488009411d60921047e838440fd202cf015b80abc111a0b71084d82fcc22a600df02038401c0932049b01f3841ec0b2203c7080d802840416073b039481cfc2492084700c58031c229609b1038780af603b60fbc8105c0a7c041a00af0119808dc048a0071016f80c4410860087074a825941c1500a1814f81d340e6e07a503c181ea4041a04f305c5400961c5e0d7e8001c05d41242003b04428220c110e0009047584b94241e0897015e8000c0db606c1056f81dc40d4a0d7303dd8379c15fe0afd001281e7c02ba015103d380afc19660b7108528001c07a60ea9039e400960076088309078000c0d4a06f7036082214110e06db03b882b7c1ae607bb06f382bfc185212e5057e8210c02ea0921000480094002a064500ab81e9c07ee132509908401c0f12108b03f081cf400420b0f060940096241e0003037b80af402ea0921001d8002408aa089700128040c1e0e0ffb02018224c0141002589078000c0dee003b044184b940d4a06c104428221c0db60771056f835cc0f760de7057f82bf40012109b039e800841852009f042180af402ea0921047581154112e097f001281ec407be02a303d38053402aa020b024c80f5407a60e1103f483be2041707b1044181a940d820885044381b6c0ee20adf06b981eec1bce0aff057e81bdc1086109b039e825fc03f20021044b83fbc0ea60c290490823ac08ae0461022e8037c0f12124301c380f1407a207e10892807c41ff2070b010580b14085e0f27020381e54112a106b016bc3c540e490025801d8220c25ca120f000181a940d820885044381b6c0ee20adf06b981eec1bce0aff057e81bdc013e084300048426c0e7a097f003c80a1c00420897022a83fbc0ea60c29058080af402ea09210475824040b320a6d024c8309c124e046103c481f84004a07a700a68055422660ff901e2836fc2092020b015b80b14085e0e0302038225407f603f303ca83f3400ca123703f9811fc1ce210ff03da4082e0ea60883035281bdc0d820885044381b6c0ee20adf06b981eec1bce0aff06148225c05aa0cb7044880aec225208db055781c92004b092104758225c2642041d0659818d4161d0003815e805d41242003b04428220c110e000904758483c08aa089700018040c1e0e132502028100c1126088f001284d841366099901e980f44143a049906df8249c1a2a08e10209811b2004b003b044b805d41242045500018040c1e0e040504498100c264a02bd00048009401420157081c81e920143092104758225c136609990217810d2004b0897022a8000c02060175049083c1c080603e7001d81014111e0893099280af4110a088304438002411d612e50480816641b7e049903f48238c085e02d5016b8005402ae037f037884d14010e07368001c0a7c057a01750490800ec110a088304438002411d612e5022a8225c004a020b01bb8028426c2135f0001812640b2e03d501e982664059e0893044683d4c080a040707f3836fc127a07e9046e8103c096e094501c7805441d4a06ef03ce81c0c0fb600b3805980f76037e109281c7c1e940de2070509a282e84003e0853060e4000e112e0009022a800ec004a029f010580ddc26c20fef09af80af4014201750490823ac25ca000300a6805441d4a06ef03ce81d2c0fb6038f039a84164169208930446844a41ea60407038e8104c079b08f3045d40e3e0dde08eb0780808d423f60387033484d74059d0003801280a7c0416037709af84d84057a00a100ba8248400760009047584b94241e0455044b81e940f3206f100a48000c175e073704cc80b3c1126088d015683d4c1fce1345038281f6c0a81000383d28211c0de20d15014f823ac112e00af093281e0c08ca134503ed800841aee000304fe809ac20b2121d044683f9c0e090377815e805d41242003b0004823ac25ca0455044b80e3c16e20377021a40e3e02ea003b015f84204001212e5022a8191410660655000c8055c02ba0f9501f040dde110a088704758225c196610a50647818dc0c6a04588105c0094057a01750490800ec001208eb097281154112e0599024c8082c26c2135f0146840b406ab09b3047080acc26ba13628159c1e64159607368146c2404110a088304438225c1126088d08048101c08260dbe8105c115402ea0921015e8002411d60599024c829b4124e09010012800ec110a088309728225c07ee02bf0934811ec210201fb000a819140032015d032883bc420120ea5037781e840822041302328011c10860519045d841f411b60735032781fd40e3a038f01bf82ff407ba09ff03a5407ee110a088304438225c196610a5047084d74191e06ad034681cd42182000705f040096053e02bd00ba8248400760009047584b94241e0455044b807ec014200250105800540c8a0013000c8055c0de207a504218448407e20499024d8164407aa03d301e380f340c9207a9014681cdc05661037012c82244111a074d080d83044018e071f04d88193c0699028d83788210c0519) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b03228004c00320157031e827340c9604af003181e9c0f6203f7015f82dbc24d20ef106b580a8c108e1007039281ed4085e042b09218126c1ffa065308a54018e0c8a0897047e82484070a063d04e6812bc0c9606550419823ac053e02c503d28211c2242059d00ff8091403fa02f3081b81cdc00c6020d00578126404660075007281644078e) (ReplayFast.packedGroup 1 0x1fd85e5808cc1886029305d08076c1f21006380ba824840006021d000480e1411fa003b047584b94241e0455044b8082c002a))))
def a9 : List (Nat × Nat) := [(1,0x1920a804c81e40b2041), (18,0x1e20d806483181820b80548298110041), (49,0x1aa0c904c81e40b2041), (80,0x7f03e01e00d606602d816807d03c81a00ac041), (89,0x5602a00fa071034010407002d0148030010005), (253,0x7083741b40d706a032414009e04c821c108018), (254,0x7f03e01e00e106f83581a00ca063023810007f03e81e40ec07403881a00ac04101f00e006e030), (326,0x7883741b00d4068032418209904b821c108048), (345,0x3581a80b404e0254108056), (350,0xbe05782a414c08e03f81c40de02e), (363,0x1f80be058029811c07c03881bc09e02e), (426,0xe106e83581a80c905a026412c08804201e40b2018), (486,0x3401820af0500238118088), (494,0x5602a00fa07103400f007002d0148030010005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a5042c821142406025701c380a3c05aa0f27015780adc0f1e134503ed825fc04be109700fc81c7c12ca08a507f381e0a051f07a5042c8220c112e089304468101c200e0dbf01f381e0c17be07e900b7810da04af08970168844141126111e806cc00c402a606f1044b8002408aa003b07f781d34012e109b039b8059c02be088304758388c000612e50480807f404ae02d5015780adc268a07db001080364080e100701f381e0c241207e1041c82c3c0e3e0283898c8012a01b306f103a68025c0e6e020d015b80abc268a07db012f80e1c1202088306978223c13b20dbf03f48228c0f0600830407821141072071f063a8406c0f52017d006c4020e10a207370378800840fb602b7015782404041a0097034e81af40eda06d70475825fc13fa1209011a8017c00f20d89007982e1400e61017010b8084c00fe008302c78314c07b2071f04e5841cc0fe60c950414820b416ed025f839b81bc40e0a0edb07204095e001204550972823ac0076109b00188054c02be0167044b83fbc0e9a090100fe80e1c0e6e020d03788025c0f8e088307118000c1a5e120f044982234080e100706df80f9c0f0607e9042a805bc24ba0705098084d1401f6080f0422820e40e3e0c75080d81ea401b2017d07fa813bc0f1d00fb80a981bc40fb6078300b7821541202009703b681b5c02ce015f04bf808d40246013f05c28045c202e0217010982f7c039e01b700e38163c15860f9b059f84cdc0f1e071f007d813b40fe61073010ec0654026d01fd839b808340de20097044b80b3c05a20e1107a480abc056e089303f4812ac268a040703ed800841df203e7058382c4400960d1905c2400c60012109b044b8115400760fef0441823ac1c460003069784b9407ee02bf05b8838dc071202b7001881b640d7e069f03b783a8c0de6074f039c82c04264207db0010808340196007900fc82c3c1a560a5703f482014100e07e103ee81c1c1b1200a903c283dd41bea0ae300ec83f9c193a0d6704538229403e201f587b081e4203b30901026883fcc065d00cb83798343400960063898c81c82006300090475800ec1c6e02b702d88225c16e20387031180e240bae02af015f80fdc0c1e060d084d8174408aa0fef02ea8388c0b7205c30001834bc0bc212e50907818a40c06015300ac8057c02ce05ff02fe817b4083a1201077283bc4200e062f03038470c07ce04330215817d40bca061f02fd83ff408a209f10974814f40c5a12ed03108256c12ba060903138173c0196003104028203c1026083f063e82114107200d9037d805bc0c360bad039f80684051e024300d4808cc022e0ce9012f8095c0c2a05d9014180a14076e10010031400c625da05e503118175c07ee0d2f001882eac0e7e0731042a805bc03fa01bd00fa82eb420fa131903f48045c024601a900ec8328a03eb01f505f8407f60e62016f039f82eac0b9e06270976818240c42062d02fa824040c5e05b701fb817ac0c1e060d02e8817540f8e088302dc8170c1a5e05e1030d807f4043a05cb05d68229420fa0a63098c841ec0b7e029f02ef80f641b12032b064b80c7406520c6d02ec817240b7a05c7030a829ec200205f9030b816aa053f061b048080f04076e0339053880d140bb605dd02e3824b409120619028c84cdc0be605f901938184c0b7a05a4810ec24040f8e0d2f00ba841f414c6034901a3841ec04170c79028c407f60e62085505d58173c0c4e12ed0304818840c5a05f5031780fdc0c1e060d02e8817540b8603c901e1814040a1205db030a807f4175a0063083d841f203fb073f097680fdc0f8e088300ba807d414c60bd5019f81ccc131a0d348031c18640bbe090102db817ac0b7205cb05d68229420fa131901a7816fc06360323018c816f40b9205c502d6816ac0be6006302f8407d6050e028f068680766101201a080bac1cfc0f8e0eef090284d4a006303f703e38220c171a00d9011a82024105a083104bf830dc26320eef05b5844bc006211308065c18240c42062d02f2817d4094a0901031780e1c0712060f03068174411060629036281aa40d120eab084881bac0df20b01071380834171a00d9042a805bc0fc20293011e820b4106212b904dc8047c15de00cb099b84004050a024b0126836ea019701cf030a806f40c3606df02e4816f40dca090101c38188c071205d7015f816dc07ee05eb02ea8170c079203c302808176c17b2033502ef8186411560fed06278387c0b7e033f018c8172c0b8a09d48031c04340bed003b8004823ac08aa089707118000c1a5e12e5090782d441bb2099d001d827a402b20151086e827cc13f6099b04908392424d208170480823cc11f20b4f04fb843c413f209cf014b80764182e00d300188303c03ea07ff04f2400ee25ca000306978002411d60455044b8388c1bb208cf046382674241e0b51084d8278c041a009d001d827cc12420e49040b8240411e608f904fb843c413f209cf014e802ec003a0063005180adc22ce02d48051c278c133a134904fe81f64237d006384f9827dc139e0c0f04ce849a416be0b4f04cd8076400620acd00fa400ee00060d2f000484b9408aa015300b38436423fd00038004823ac25ca120f022a8225c0076017504908000c11fa0385010e8018c0146001503228006402ba063d09b083a940f3e09cd015f82dbc24d21089099080a7c0c9604af064881c740f42079d041d8032c03fa0499024d80f1c08ee119703c68452c1cbe0653010a80bd406e6074a80fec2dbc0e3a0645077883a940c7a083301c2823f4110a08eb044b8323c082608bb061581fd4114e0311066a8465c0c720d7903814028e00c6017504908000c043a000901c2823f40076088504418221c11d612e5090781154112e00a305f98266416e20893044684d7c1f820d7f02028101c1b7e0d3304ed8104c081e04b3024c8126c0b220b4700fe81e9c02a2079e80fec406c1cfa01fd00a881e740e96070303d084564037e018b03c68106c03b601f501488368203fb101b03cc81d340f4a07a900a48031c03f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf31057c838941b120d7480c1c060c2041025784418240411d608970711834bc111a0dbf03f48224c080e03e704dd812ac112206f307f781d3c012e0ea303ed8426c0e7202cf089980adc108a126f070981ebc052e0b84806cc00c40012109b044b8115400760fef04758388c00060d2f09728483c02a6015f00b381bc40e9a0737004b8083401b2) (ReplayFast.packedGroup 1 0x5b6153e004b00008203c0ffa08130422849bc0e420707001b81ebc1ad20f7505718060c053e011700b6849cc1bed029f8480806dc038e))))
def a10 : List (Nat × Nat) := [(1,0xc904c81e40b2041), (24,0x70035c1aa0d006482a013207d03c81a00b2018), (29,0x32415009904301e40b2018), (49,0x70032418c096043818005c027), (65,0xf807883581aa0c105a02a0132095049022810808003e81e40d006102b013c09a04001b80c0018005), (81,0x1680a8051027813808604201d00d003c01c00c0048014), (101,0x2500e0064831815009604381e40d006001c00dc048008), (108,0x7003541a00c905402640fa07903401840b2018), (125,0xfc07c03c41ac0d006603181820a803e81e40d006102c811006e035018003000c005), (182,0x6ee2be85e429813609a04a01e20e607203801a00cc06082d81680a805302901440a004f01f40f207603401800ae04d022010808003801b80d406202e014809004401600a8030010005), (186,0x7f03981920b605a02b81500a204b022010e08404001d80bc03701a00c005e029), (193,0xddc57d05101fc0be05702100e804401c), (236,0x3c41d20cd06483041780b405682a014408c04200d4058029), (250,0x1c00ce05701c40de060), (254,0x1e20d806b03541a00c905c02d01600a8050026410e08404001f40f206802b012006e018), (261,0x8003c41dc0d006082f81600ad05002340e0040), (270,0x29c0ce03701840b2050027811804200e), (299,0xf107003601aa0d006483041700a804c825c10e08403e81e40ec0680300120080018), (303,0x3581680ac05401f40e806802b00e0028008), (321,0x94032418c0af054025810e06801c00a4048008), (327,0xfc07803601ac0d506803241820b0051026412e09204382000fa0680308158090030)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f902418272c11b603d901c8841ec03030ff106df8101c111a0cfa80a5c225c1fde0e83037883aac11d60599061381bac0fc20921024c8118408ae0e230480849fc14da109b0372847b411060d2f05ce80a4c047e018102028101c094a049f02178109c085a02d504488223405760dbf046d80aa40296039101ec80ec4121a0909029c81be418a2018b05fb84ce418d20dda80c0c3aac11d60599061381bac0fc20921024c8118408ae090104418225c1c460d2f044a80fec07e6088f07f881bb41b7e0fcd04278052c17a607f3051381be401ea09cb01054052e0b32049902308115c11060901062481b8417620353018e830b201eb06ed0759804dc200206f88079c000408aa09210004823ac0b32049902308115c1a2a0c27001d8220c112e0e2300018240418920a6d084d81b8c041a0fef037284b941d56120f09908107424d20d7b023d811f401fa0101037c84ae40dda08db014b808540dbe039107f1830b40dc100d980048426c0dc6020d044b8115400760fef0372847b425ca0eab000082484110608eb07118000c241e015300af8059c032e019b00ce81bc407ee02bf065982dc424021321020e83bc4200e02af01c381664085606eb024e83ff413e2125d0238811ec08ee0219037c81b7c11b606ed011980e4405260c2d05e281b820003003b0907800040f5a015303d38036424fa0923099240366241e000103d68057c0076015303d380fdc200e0789044184b940d4a06c10004823ac08aa089707118000c1a5e06db03b882b7c1ae607bb06f382bfc15fa07e1084d81cf40dee00210614838dc056e02af05b880e1c057e016707f781d4c004601f9058780f9c264210c5053b822bc116608b9049181e541fda07b1080a8252c108a070b025b8259c127e093903da8296c13e20e7705f44008e0dee00970025834342645000180048426c112e0455001d83fbc110608eb07118000c1a5e12e500008040c045e0225078383c3c1dda0023036c81afc0d3e076f075181bcc2276074f039c81e440f0a100d058081f6c004207e100d8806b412460f9d082280f9c112602d5015b82c2416220a570039802a4017a006107ba82b8c01030f310026c042c036e011c8011c00040012109b001d81154112e01530011806cc009a073b039b8248c07ee10448026c000400760009084d8008c03660897008183c1c1e1e0eed08078054c1e32022b0117811541fde08eb0972800c412460f05087d81d440f0e079303ed800840fc203f7015f838dc1fda016f053b80adc08560c4f01f382c3c08a2004f05868060425b90031801d800242136002300d6806c403660897008183c1c1e1e0eed08078054c1e3202250117811541fde088304758388c00060d2f097284c94080a040303d281e3c0f0606d703b681af40d3a074d044980fec07ce090100b780b541b7e02af015b81fa4268a07db001082c4416160b09052b801cc022e011f0054802f400c201cf00db804241462051b052481ea42002082504168035c02fe0beb03f882ca200470897008183c1c1e1e0eed08078054c044a022b0001834bc001212e50907811541d5606f1037181bac0fc203f70992805bc14ee08b3045c8248c07ce03e5037a849741c4e01bd036f8045c14a6027306c5400060012109b044b8115400760fef0001834bc25ca000104918246c1ace0023075181bcc0e9e0739086f81e140fb60021004b82114077d002380008248c1ace091b048a822e4116608af040c8002421360897022a800ec1fde07c704758388c00060d2f09728483c02a6015900af800c40046073b036581ab40e5a068d039b81cc40e52084507f6805bc037a009704b28313c040201f9002680124100207db008b82af407ce00f48011c359c1106020d004e8008c0f4a078f03c18371c0dae06bd034e8211417be016f04b2809dc040a01f90131825fc01521345057e82324118a0aff057681edc15aa07b9057a82bc4105a0cf88011c02741ace07c707f6802040ea206af034781d0c0d9a074707e58211402de01bd04b28080403f2097f061b80134157a08010011829a4022d00818475838dc056e089705b880e1c013a020d06b38426c189e008103ed80084019e004b011a801e403f20b85052b808641b120f0904a5812dc127e0939019781c240e0200d584228259201030d67074a8382c108a016f04b280914040a01f905c282edc186e0219071c8202425de0fb28018c359c2136089707f78220c11d60e23037881b940dc606eb037a81bb407ee02bf05b8838dc1fda016f092a80e1c055e12df036f81be413e20e770210810ac11b60a7701c8838a417520315049c80cc200030009084d8225c08aa003b07f78000c1a5e08eb0972800c401b20ea3037981d3c0e7207a303ed80084012e014d00a88055400020d6703d58211412fe0235089380e1c17090001884d81ce4041a06f3044b83fbc0e9e0097069783a8c004207db04758388c0d3e0883035f82c040f460001016a80b44055e02b701c38033c0e0e025703c281f8401020407077b8032a01030d2f075181e140fc20901039c808340de6074f004b800840fb607a303b781afc0db2089501fd80fcc111e07910806803540ffa0845041c849bc0e4207af05c880614046a0237011f80904160e013b009b8012c00e600f30084821d40102006107f58052a01ab078503f0824040e72020d037981d3c012e07db03b781b6415c20d2f04bf84d24046a012306c4802a4017a0b8505c882d1c04ba025b03d780f6402360ead006a804241e1a1162812bc2d7402db088f07f34033e107e00bb09a44000612020897069783a8c213606f3039c8443c1fde074f004b800840fb608eb071181a7c110606bf058081dbc0db20ae105a48224c1122088d015d826ec080e100706df812ac094a049f01f38435c0fd2025700b682e1417220b4703d783ab4186a1163058780ee4019e00d1000080f641bee0e1b01cb80e441f1d016d837981d3c012e0739069783a8c004207db03b781b6415c20235011b808e4047a0b0704bf8343402d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8eb01fb82dc424d20387037c808541722024500c281bac037a085706d182a8c03b601d704db80806177206ec80c2c1bd416ba010105da82db40dbe06e100a5c22941fcd00f3806c80024213606e3010684b941d5600010490800ec110608eb022a8225c1c4600030697824040b320a6d024c8309c08ae0461037581f8401e606f100aa8052c052e) (ReplayFast.packedGroup 0 0xc2c115400760fef0372800041242))))
def a11 : List (Nat × Nat) := [(0,0x7003541920a804c81e40b2018), (17,0x12807e032418c0a804b021c0f807903400dc048008), (24,0x6a83401920a804c81f40f2069030816406a018), (38,0x14c06601f40d6050027813408800c), (64,0x381853019807d03901980c8050027813408800c), (103,0x2d015007d03a01a007003501680a4028005), (106,0xb803c010007d03881a009a029), (108,0x3541920a804c81f40f20680308164050018), (121,0x3c41aa0c905402640fa0790340164050018), (122,0x29c0f1077833815005e028011805000e), (165,0x6683241820af0568280110087), (182,0x66832418e0c10568280110087), (192,0xe106e83601aa0d006603241820b005602881320920460228110087042012003000c), (194,0x1e00d706a83241820a804c822010007d03c81c40d006002c80d4050018), (256,0x7703841ae0c9054023809c028), (299,0x1b00d506683241820ad050022010e048)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1203093f837ac0b22018d050e4093601060037000082484007600030004823ac08aa089701fb80afc16e2126901c38093402aa10070191c3c9c2561024d8004800ec112e08eb05b880e2400020cb301578020c1242045505bf849a4057e03f7001b8036421360fef04418388c000612e50900803f40202010500c4811ec08fa0477046d809340e66073b039481cfc03ae029d04228085403e202ff018dc07e405eb131900244093611d6092101fb80afc03120477023e80e1c071202b70934834bc112e020d092f84acc11f20391012683fb411560175060182d1c1815024d8490809341dde0bb101fb80e44062a02a30204810ac1ffa12e9029e80bce12ba02c584ad82632054704b70149c24fc12720d308126c0fdc12a2094b06fc83ff20313049b00c0c10a408a1017583fa822942576117508bd8461c136e0c1703a44020e006e00d90000824840012109b001d823ac25ca120f022a8225c02a6015f00b38066c033a120103d281cdc108a125903828095c04ba078309a2801d61e220964801bc03640002092100048426c112e0455001d83fbc110608eb07118000c25ca090102cc800dc14da0c49024c8309c0712045702308020c00ea00ff00aa804140e6e078309a28096c041a002103f0826cc056e12090588820e402e9007580418000408aa092100048166411d60037024c8118408ae0c2705368240401b2109b044b800ec1fde088307118000c1a5e12e5003a81cdc20a2018100c480a5c0e7e048304e5825e411b50181884d81cc408c209210441823ac112e0e23037d841ec0fce018080c4c225c1fde109b039481a340d5a092104758126408c2045704418388c18920389069780624080e042f016a832dc111a02bb06df8236c218200f301c882bfc0e7e0c2d06148353c1759018983948248411d6049902308115c184e08830624834bc112a03fb01f98223c0e66118b06df8062401e602ff039f82ec4185a0fe305d1401d601060001022a82484001205990475800dc09320461022b8345400760883044b8388c12020003062480e24184e127f05368036421360fef069784b94241e018d00a6805440bfa007502028101c094a049f063d810bc084e042d016a82d24111a02bb06df8236c0fd202a9007980e440a7203d906168271c1212090b01d9831441bb604bf019a8036c052e0755071c81c9c0fb61162806dc02ec041a0b9d013c808d404c601cd077e401d612020599053680634041a05ed0490823ac09320461022b834541106089707118312407120c27093f8182c21360fef02dc834bc0c060895044980fec07e6088f02e0816dc13660dbf015b810bc085207e90154803cc0bce040302fd81294155605bd003a80a5c1c72079700c48124411ca03d906c480c742692083907da401d60fd208830154808340bea062304808183c0f8e05c305ce809e405260235011b808fc1dfa00750010825fc00e2083906c480f64185a08e503938062c092100758106834ac0b9205b102fc817a40c3a060103028175c0c62090102e8817540bc20629074b82a54031604910412823940bbe03d906c480c74065205d901328295c1702007502e3818540a32024d041b8186c103a1001030b830340546074303a481a3c156e084f05e98036a0547060903168188417ae0bc702e5816aa031b020d0490823ac09320461022b8220c112e0e23062480e24184e109b07f7834bc268a07db012d826cc056e042f012f8101c111e018d06df80a5c01e607a8812dc1e0c268a07e103ed81d34110608eb062480e241a5e0b49044680aec1b7e08db0154803cc0722101b03d4830b403fb0bdb038f4063611d60c2703c1824840932046109a281f840042089707f781d34041a045704418388c18920389093f8426c1a5e089301fd80fcc111e09d907f8826cc21920dbf015b803cc203607a905c2806341fc60185811b805d60e3e0071007dc3624185900f382418272c12f20c828041c000408aa092100048166411d60037024c8118408ae003b04418225c1c46090100018312407120c27093f829b401b2109b07f7834bc25ca03f7015f832cc24d2041d023d811f4056e042f0214803fc02aa08db020483ff4093e12e9004181ab40d1a0731039f84304052e01748041c220c11b6020d00c280a5c1c7200cf007981c32006f0009000081664120200d904908426c112e0455001d83fbc0f8e00030697823ac25ca120f00a98057c02ce019700cd8067404b606d703b681d340e6e01fd004b80834070e0083080381014080e078302528127c07ce125d038280974268a07db001081f8401f607fd0422820e40e3e107d063a831ac20360ddb05c28219c046a023d011f8012c022e0ce9001b806dc038e1337053d82cfc09e20fe503c74097611d60823015780e5c08c20b548041c23ac2136092104808225c1fde025b03a6807f4070e073701068025c0b3208830711834bc112a089301fd80fcc111e09d904d9836fc055e02b703f484d140fb6025f012b81e0c010607fd0422820e40e3e0c71063a813c420360137011f82e1204b705990480824842136089707f78220c11d60e23069780fdc057e0cb305b8810741de211c3080380abc056e042b01c480e1c093a03e707fe827c408f6047109748236c030a06ad034681cc421820175857f82bf40fc20175083e8280c18590175839482eb41072017480c2c220c11b6020d05c2808dc1a5600f307ea81f6c1c2500f38441834bc11d6039101ec830b412160eef08548300a01b3000104908002421360897022a800ec1fde0003047584b941d5606e50371847b4041a00d9007981bd4053a0185037883a0c02aa0241037581f84037a0857012d8101c07ce025d014fc12640b22059706f54097611d60d15006f8045c070e023d05c64096e0dea06eb042b83aac0fc2092104758225c112a0893044782664070e0deb05fa81644102e083d050e83fc40dc20475023f409060dea089705ae8363c07e6059102cb81bb40417085306f54061601e606f5014e803640012109b03718225c0309) (ReplayFast.packedGroup 2 0xdb804e80834173a00db011a83f540e12032b8422835da049b08f904bc40636049a0083001b803640002092100048426c112e0455001d83fbc000608eb09728483c0f4a074d039b80a74108a009700c6803fc020203bd024c816440b2e101b05c283594046a070504bf80c9e04ba134480c6c1e94053a109b039b82484112e0fef04758388c2242))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xefd04bf8215c1d2900db804e82484110608eb044b8388c188e0591050e81264184e0483023a8345408c200df08ca8236c1396038701268036c053a0709074a81f6c2569) (ReplayFast.packedGroup 0 0x66b0257093f837ac10261283014b82e74046a))))
def a12 : List (Nat × Nat) := [(27,0x1e20d506482a013207d03c81a00b2018), (58,0x7802a010007d03c81c40d004d01a80c0052005), (65,0x1aa0c905402640fa07903401840b2018), (108,0x1aa0c905402640fa0790340164050018), (109,0x1fe0fc07803841b00d5064830415009904382100fa07903401800ae04802000d4052018), (121,0x10007f83841be0da06c03401820b0056828013809204682280c0040), (125,0x4001b40c1057828013809204501f408003d), (186,0x1fc0f006702d815008f04382000f206802f014008c029), (192,0xde06e83601ae0d5063025812a056), (194,0x5e42000da06b03041680a004e024811407d03a015808003801a80b8048014), (196,0x7083781b00d706a834018c0a004b02540c0056), (198,0x1aa0c905402640fa07903401640ac018), (254,0xd605b02b815007f03b01a00ac03801b80a402c008), (261,0x1fc0f807803040e2068030013c090040), (288,0x3c01c20d806a83341920c1054026410e0680300120080028), (294,0x4001820be05d82b4140040), (301,0x8003841be0da06c03581a00cc06082d81600a804e026412e09204382100f20680300158080029), (302,0x1c20d506082b413a099), (329,0x1d20e505e02b415402c), (335,0x7803841b80d806803041400680300140090040), (337,0x1f00f007483981780ad05502a00d002c), (354,0x3dc1e60be05e02ec1640aa), (377,0x1ee0f305f02f01760aa), (378,0x94032418c0af054025810e06801c00c0052008), (397,0xb8832418c0af054025810e06801c00c0052008), (401,0x7f03e01e00d806a83301920c105402581100870340180090040), (403,0x1c20d606a830415a09904382100ac004), (405,0x9402a00f207103400d4052005), (410,0x3f81e00e106c03541920c105802b41500a004c824811008704201f40f207403401800ae04802000e006a029)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb09728483c010600db00ad84d7c1d4a079f03a581e7416e210a509348025c053a084501c38487c0e6a07a1069382e2a01b7008300188001c000a092100008225c00120455001d83fbc000608eb09728483c01b607a503cc81d34108a0149004b803f406fe105901678224c111a02ad015a83d4c080e134507f380f8c0fb60705000fc007c0fbe0c56807ec225c1fde074d004b81e9c0f4a029d0490834bc11d60737007e8406c0f520101022c80acc0932049b04628232c11ba059705e5808cc09221025067a81c7a0203089707f78406c0f4a029d0490823ac05aa10b1044982234070e0b8d07a983f9c1bd6023504068390201fb073703d381e94124208eb044b8311c0b22078f024c8214c08b20d15016a849641126088d038283f9c1ea500db8041800c4000e0005049080004112e0009022a800ec1fde07c704758388c00060d2f09728483c07ee02bf065982dc4214a126907728466c1de2045901c480e1c243e0deb07f6827ac14c6093d024c8126c101a0813093d849dc096e0b470238811f4042a086304998251c04660ffd011a837741a1a081f0426845f40e45008380188001c000a09210000800ec0f8e00030004823ac08aa0897037781bd40de2015b015f82dc424d2119b01c3837ac13d612808018c001c000a0001044b8002408aa003b07f7823ac25ca015300ac8057c02ce019f075281e640dde074b03ce81f6c16e20097042280e1c07c100078002824840002003b0004823ac08aa089707118000c25ca090102cc8001c14da0ec5024c80dfc0046135f014680d5200470927023d807ea000f000109078054c02b206ef001881e7a000b0001001d8008c000a01030783806cc000e0923086f805642351000780bb83b9421ed000589078000401060023044b8002408aa003b07f78000c1a5e08eb09728001c1ace0005075181d3c0f5610f703cd81f6c012e084501fb80afc16e210a500a88056c070e07390010825fc046a0f4505d982edc0f0a021903d78246c1f66048d082d81e44212e07208002c483c0002008300038359c0046089700048115400760fef047584b9402a6015900af83a940f32074b03ce81f6c07ee02bf05b8838dc214a0097042282164070e121f039a825fc1e720005092f807e411ba070304b2823e40f02091b08734020e0f5a015903cf4001e0002002300038054c006100078491800040046089700048115400760fef04758388c00060d2f097283a8c0e9e10f703cd8025c07ee0e3708528052402b60f5302028001c0e7202b900678237411be01d90383400c612460001044b8002408aa003b07f78000c1a5e08eb09728483c02b2015f00bb83a940f32074b025281f6c1c6e10a507788025c1ea2121f039a83ce4000a125f046e8237c03b207028011c1bcc02b206ee8000c00ec001208eb090781154112e00010490800c40dee0023008183c1c24fa132507fd8100c0b3207a704498054c143609b28011c00ec110612e50907800c40d4a06c10004823ac08aa089707118000c1a5e06db03b882b7c1ae607bb06f382bfc15fa06f707f781d4c012e109b039e8000401b607b10422825fc03f2002300a980554068a008303da837ac1882124308fa81e5201070883035281b0411d608970711834bc0db60771056f835cc0f760de7057f82bf42136073d037b81ec4108a097f00fc82484188e059103ca81264143a0c2704298115c08c2048303c48272c11b607e101268020c0e1608f300e18287c0e490023806d800ec110612e50907800c40d4a06c10004823ac08aa089707118000c1a5e06db03b882b7c1ae607bb06f382bfc15fa06f70000824841fde07a7090080fdc057e0cb30011803f402be010103ef81f8424d20189038581e240f6a047d023b83f9c173e0174806dc00242136120f001881cf40dee003b044184b940d4a06c1047581154112e0e230001834bc0db60771056f835cc0f760de7057f82bf400420c2907f781d4c012e00010490824040b320037001181e9c029a015300aa81264143a0c27022b811840f12008303da8062c174a0dbf015480634056e042f020380fec07e600db03ca812440446029904278239407b2039b0194801c42692051900a081ff4026f1001009b406360f6a018b037b8225c1fde0753004b8220c11d60e23016a832dc112202bb08378353c11b6072501d78329a01b707a703da8062c174a089501fd80fcc0f2a0491042783f8c11ca0c73039240366063a03d88041c426c0e7a06f7044181a940d820d2f036d81dc415be0d7303dd8379c15fe0afd0010830a4124208eb02418272c11b603d901268386c0e160dbf07fc82a7a00470009084d8483c0062073d037b800ec110612e5035281b0411d60455044b8388c00060d2f036d81dc415be0d7303dd8379c15fe0afd0010830a41fde075300008248407ee02bf065984c841e160022801bc24840fd207df03f081c2c0f1204d104ba400c60002092100048426c112e0455001d83fbc110608eb07118000c1a5e12e5001b8040c045e022b010f808941e0e1325078783bb41e3209bb020183d24112a089301fd80f9c136602b70217800c40932049b02c881664078603cf089c83c14205e10fb08ca8400c1b7e018b03f48020c036601b100d681f6c0042117103a881e1c0f260b11058282c2c1fc60071003983fa41ce200bd0030807941e2d008381fd81b940dda06f507f183f840dc100318000824840076003709928002421360153001881cda006f000100048426c112e0455001d83fbc110608eb07118000c25ca120f006c800dc0106018d00aa80d1401b6073b039480a74012e033506f58492410a60b5d019fc0fcc0e650335839d821140d1a06ad0490834bc11d60591050e81264184e0483023a811840e6210c1046d8272c15fe024d057e844940df500db81a28426c112e0fef04758388c01b6033506f580cfc168e0b9f061384a0a068b0921047580e1c0b2e00df061740cfe013a020d06f582e74101a0235054f8491423ea12b2819ac0274041a08eb044b823e40669) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ef03a581e740fb600970422800c406fe105901678224c111a02b507a98101c1fce03e3000f81c0a006300010041805440dde000703ce82114241e079f014e8225c00120455001d83fbc0e960097097283a94006200050490823ac243e073504bf808d4173a038702cb80b3c26ba04988041c00c4000e0005049080004112e0009022a800ec1fde) (ReplayFast.packedGroup 1 0x3f08dd049384d7408260c8f039a8051c08d900078002824840002089700048115400760fef047584b94000e008300a8805541d4a))))
def a13 : List (Nat × Nat) := [(0,0x3541920a804c81e40b2018), (2,0x3801920a804c81e40b2018), (3,0x32415009903c81a00b2018), (15,0x3f01be0dd06a03141680950490234108059), (17,0x3841be0dd06b83501920a004c821c108018), (27,0x7e03c41c20d506481f001a005), (108,0x10006082f81600ad055828011a040), (155,0x29c0f107783380fe05e028013c08c00e), (415,0x1920c705a021c09c034)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2af04cc8224416e2109b05f9842fc00e60ec502cc82d1c0b220e4906258483c0f4e074d039b84d140f52020d05c5802f401fe0105079482c1a017b07a508908379200e70009000080e1411fa0003069784b94005210bd085f8248411d6120f022a8225c02c2015300af8059c0126099901678426c16e202af015b81cdc00e613448014c002400020385047584b94112e00290049827cc0f3610f700ae82dc201270009000080e14000612e5044b8058402a6015904df8388413d10029800084b94241e00bd04f981eb4020207ab06b38051c00520017000c8055c09fa07a3041e83ea200530003069784b94017a0ea300a38246c0f0a07e1090781eb4020207ab00de824540f22081906b3827cc0012000101c2823f411d60455044b82fcc059e02d1084d82dc4056e0893039c81e8c029a0155001481ebc256201d702588368c1e6a0a7703ed80f9c16cd0029839c808340e9e009306b381eac070a08fd0475827041b1200290422847e41b1a0bf48014c2244112e0f350188812c400520e9b05ce4051e017a010103d584b9413e60009000080e14000608eb022a8225c028e016500ab805740f4603f7015f835ac1de20d33086b810ac10ae09f106f44051e241e00bd03d6804041ace07ab035084b9413e60009000080e1411fa0003047581154112e0bf3016780b4421360b71070881d3c055e0893044881ce40f4607e900498083402aa1153080382e740f0a02a901228215c12ca0deb0422827040283032501884040625ca09f300008248c095e010100b28055c207901018000812bc124612e504f980024070a08eb044b82dc41e92015503d1402f60012000101c2823f400060d2f047584b94241e0455044b8058402a6015f00b3843641c4602cf01688426c055e02b7000d82dc4112607a703a681cdc268a100706bf8024c041a078303d28215402de01bd03f0801cc122a078f005e81f6c108a002104b282a4c16ce0d8901f38270407ae0a7702a38168a017b07a503d381cdc041a0093044880e1411fa08eb044b83cd4062204b1001484b7c152607a9003ec36241381007384498401c0f0607e103d38225c1afe07a500de805bc10aa089101c2823f4051e040704058211407ce0311008b800a41611001b8697823ac112e0b5107158266c1bb209e3040c8248c122a091b035181a5c041a09f500b7806f424b209cf000a82d3c02fa021500eb8368c04ee0291013180a041b120fff01ed400561a5e0dd9035182d441382039b0131809dc1e26001380ef8368a000300030004823ac25ca120f022a8225c0002001b00b08059400260017000c8055c02ba001504f481aec26c2079b037781e7c07ee092107a98101c264a126903d080a5c00e6079d042280f840b2e127f06bd823cc23610073837781e6c0d76069b0475824040b32049906248104c06f2107d03a58353c0e39001580008055c02ca01610001834bc001208eb09728483c08aa0897000a808ac043e0225078383bb40062092104dd8100c07ce00730441822141e1e0f190772840e4219206f103d381e0c0f4a090102cc829b406d2096106df81264189201cf03f480aa406520463022b80de4022e00db061681d3405160fb703d4401ce07ca09210783823ac112e0b5104ce827ec13ce01b3093480fd413ee0b4f04808166414da0bcb04de82584148e049906438111c087e0dd900e78400408c6042d06ed823041b32024f0628400c61e0e09f3089d81e8c12460dce800ac000402ae001900098059402c2001b000a8000c001208eb09728483c08aa007300188248400fa00bd008081e9c0f4a029d04228448407e2029e8080c248411d6089701fb80afc24d20ef10803804041ad603870191404060312042f023b812640b2e12b0805ec248411d60897037a81bc404821269077881bac10ae0deb01c38165c14360d6a803ec24841a5e0b5104ce827ec13ee126905a78061c13c6020d092f8273c11f210bd01c3837a4232208570687400c600e6000100ae8055c0032001700b2805840036000306978002425ca120f04f981eb41d4606f303d581e8c00620d67042280fdc057e0915048d81e440f0a119904b280c6c0e41007380008057402ae0019000b8004c02ca0161000d8005400060d2f0004823ac25ca120f022a8225c1246090104de800c40b320a6d06138126408c604570230801cc110a127f062480de406fe007d005e81e9c0e9a1345039b808340042025f006d8406c0f520b9105ed8061201b709cb02418093411b500bd84918225c11d6090104de81664110a0c49016580dfc06f2127f024c8118408ae0c270536834bc07ee126908e183bc408f603e702138236c1ffa12e9004b802f401b600fd838781ca417b6073e806dc0b2c00420e13006d82e440e4a0bdb03a94036e2306131a805ec22141d2e113105ed846d2012f08850480826f420fa0c2d03f48280a00fb0009022a8248c112e08eb0480826f40b320003000080584110a0c4901bf80de424fe0a6d00ab805941a5e12e5090781bdc1d5606e50378842440dd6132103f0849a41dca0d7b023d808340df204a503768236c257e021505c88389c109e06df011e8045c049a039100e782ef200e708eb024c8118408c60c27044b826f416a20dd904ce827ec217a09e70466849a41af6047d01bc80e1c06fe0b4f04fa8266c13c6021505c88213c041a0235011c808f41ad20073085d8101c07ce0e1308df82dec006a07ed093a820140096008b008f801ac02120b2106d6401ce047e0237011a827d4109e09e306ec82334133a003b08df800841826004b0038801cc0ffa007d005e804ec164a00838084836b200770035095b400c600320015044b827cc1d4607a301fb80afc1de21321086b81f84000e0739000fc0dfc1b8900078379827cc00420b0f0609800160096083900314000600060d2f0004823ac25ca120f022a8225c1c46003b044180004000a092100038040c1e0e132500bb81014080608930447826cc205a001f08d48054421f5001f8475824040b320a6d06df8007c0931) (ReplayFast.packedGroup 2 0x891015d80abc056e101b03f4803fc02aa0de5006f8401c080e12430924846542506049b015480f9c041a0bcf01c880f6c1ffe0105016f80c44013a002105c280104145211308082c2034028e085703a3804141d5d0147874a81d44020b0b0705c5403fe001208eb0000823f4070a08970001834bc25ca0029085e824841c2207e9022a80b3c056e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1888010c002400520003000080e14217e0897047e801cc1d8a059905a38164411d6045507248248418960d2f0972842f4241e0bf304cc80b3c21360b71070882d241126) (ReplayFast.packedGroup 0 0x4186f2802f4232e03f7015f835ac08ee))))
def a14 : List (Nat × Nat) := [(0,0xc905402640f2059), (2,0x2500e0064831815009604381a00c003801880a4048008), (3,0x70032418c0a804b02100d006002200e006a01900a0030010005), (9,0xb803c01de08003881b00d004f), (10,0x3fc1f80f006082e01600ad050024810c08404001d00d806802e014009e040), (13,0xfc06483041700b605a02c013209204302101000790340184080018), (15,0x35c1aa0c105a8264110087), (16,0x35419209903c81a00b2018), (20,0x1c00c904c81e40d0059), (24,0x3801aa0c9054028810807903481800ac048), (29,0x179043013c08c0370148058010007), (32,0xfe07c03c01c20d806a83401920b8058028013208804382100d006002b0150090040), (57,0x19209903c81a00c2059), (62,0x7f83041700b005001f408003d), (65,0xa2049822809e04d02580e803c01c), (73,0x1a80c904c81e40c2059), (75,0x2000f106d03401980c105d82bc14009c044021c108040), (109,0x8003fc1c20df06d030415a0a004e0248114040), (126,0x7f02d81680ae05401d80d003801a00a402c008), (128,0x7883801aa0c904c81e40c0059), (160,0xbd05c02c015a0a90530234110028)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e706dc401260d2606b5035b8328415fe0695057d81ba40da60dd9015882d1412de074506cf801e400b601a3011a8039c014a08430734846240efe02c3073180124132e038701e980f140796072f004e81df41cf20c7f08028318c0dfe04cf02658051e1d6e0772804ec1cbc0efe06e90421820d4014a00af010682e3401ca0219003f8030c00ee07170965813ac1b72057903b98123c017d0049834981ad40d6e0ca1057f81a5415f606e906cf8039c0efe0843041a830a40da60dd9081a8321401c207170064813ac0092077d02c28385c18fe03a90725401260e2e08f503748210c106a0693035a81adc19420aff034a82bec1b3e00e700708068c024606d306ec80ac4168a0a7d0057802e40dfe072f044e80b9c195208bb0744836e409aa07f5045482f2407de077308f18403c02de01a1009480482004306e90421820d4002e00a5034a81a4c0d6a06b7065082bfc1852077703698376405620afb03bc82d14115a08b50473823a411d602c7001081dec10b2009d03be805341312072f070381bfc02ae077f08b581c5c009200e700fc8038414aa00b105a18051c1116106c8024c1dfc0dfe077b045a822c40d2a0693035a81adc19420aff0374830a40eee06d306ec80ac415f6077905f28012402a20e8904b181f5c0faa0cc701f680c5c221a042106ed814dc089a044f020084bb4230e077480abc1bfc0ef608590475823a411ce08b5045881ba410860693035a81adc19420aff034a82bec0da60dd903bc814d412f60e6f06638350c02a200e700fc832141d8e01ef00f882d0c06620315038b809fc23a20155876581dd202a306ff034a81a4c0d6a06b7065082bfc0dd20c29057d81b4c1bb20dd305f2833240e2d014d83be81dec10b206e90421820d4014a0695034981ad40d6e0ca1057f830a415f606d303a2847841b3e103503bf8039c034601f9038b831fc16b20f850763807bc069a0e1705a182a3412a2054902bb80e34091e052901d180684020b0a0f04ee402760ef608eb03748210c0d2a0693035a81adc19420aff061481b4c1bb202b105a2802740e8a098903978381c220e00af037f81dcc01c20ebb06dc402760ef606e9042181a4c0d6a06b7065082bfc0d2a0afb0369837641b3e00e700fc82d6414fa01ef0057802e40dfe01c1039780b9c20d900218163823ac11d208e7045a822c40dd20843041a802940d2a0693035a81adc19420aff061481ddc0da60dd9015882bec0ef20b4500108262406fa072f070381bfc00e604cd004e804040efe010500a38222c1fb20a5b01978331c074e042100708052408b600e7028f810e41ba60957038b813941c7d014982b18157c08710147837f823ac11ce08b504588210c0d2a0693035a81adc19420aff061481ddc056207c505a280a9c1ada0be502108039c198e0d43055f80cc4062a07168082c1bfc116a08b103bc81adc0d2a0777008283a2414b603ed0663812d40842094908b94041611d608b5045681ba410860695034981ad40d6e0ca1057f830a40eee02b1044582f9405d20d6d0073812d408420abf04a582514198e0103876981c5a020304cd029a803fe12f6009f863f816141a860c62804ec23ac116a08b1042180ac4015e00e1007382f9414b6032f0663815940ace0b688039c1bfc0e5e08eb0474822d411620843041a81a540d2606b5035b8328415fe0c29015882d140efa00af01068038401ce0be50744836e4247a03ef03b9805bc258900218475823a411ce08b5045681ba410860835034a81a4c0d6a06b7065082bfc18520afb03a2847841b3e1035007380022002f0695034981ad40d6e0ca1057f81ba41852077703698376405620afb03bc82d1414a202d3040a822b4116a08e70474823ac0582075703a28367c1086009f08f08039c03f200e3081a803840efe00c9038b800240ef6085900f783b1c069a0a8d04a88252c002e077d066c81104091a0d6d03ba80fac21ca0772800bc1d5c0da60a7d0057802e4038206ff0654837420013071703a281d5c0dd208430071803240efe00e1035b81ad40d2a0693058081de40da604eb01a680d3c151a095104a9832e40b0a077d053e802dc0dfe0aef018a8307c0007048b066b4000625ca00090001834bc000208fd01c280084020604b300398024c002e009d00ae84d840f360921077240276002e12e50001834bc00120001047e80e1400e600930010812cc020608eb022a8225c137e0b710449843dc0033092102024005e25ca0003069780024000208fd01c2801cc012608850010812cc020608eb022a8225c013a0157000b824841d8a0ee5084c816640f490017822a8002411d60001047e80e1400420103003984b9400060d2f00498027402ae0019000b812cc0456120f03d181eb402020b6f06e781eac09fa00bd841e81c82013b04b3044b80b3c05a20f49079a806cc21bd0093885e827ca00e700010010812cc044a02310115808bc0206000901c28000c11d612e5090781154112e016100a98024c1c4602cf084d83bb4056e004107a482dc4124610fa8020c0e1411fa0d2f04758225c16a20f3f07158376413c609e7049181a8c02de01bd07bc828cc15260d8904e0800a60b4603d68010c002400020385047e8000c1a5e08eb097281154112e0029049083924217e10bd003983b141896059102cc800840082016500ab8057426c20f4306f281e8423260cb1023b83f7a008300210004800a40006000101c2842fc112e08fd003983b140b320b4702c8823ac08aa0e4904908312c1a5e12e5085e8483c17e609bf016782dc41126088d015d84d7c20360fc10203836fc1bca09db02098103c11ba049b0020805440f3e07a103ce81d2c2326070305e58214c08e6041b00df8076c1b460291012283034176e0fff05cd81cd2008302b303d381e940f520705042982f2c037e078f05d0811cc03b60a3706d180f6c05220fff06064008600120029000180004070a10bf044b823f400e60ec502cc8164411d6045507248248418960d2f0972842f40042016500ab805740081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ef0073820d4185206d306ec80ac4168a1035007083e140e2e015103be82d0c02ae052901d180e0c13ba0e4b05078119c08b610e303b98236c17921015081881bfa02af077d03bf81ba4014a0695034981ad40d6e0ca1057f830a40e5e038d0703802c40a4a058302a281bfc1c960ab507ad4054601c2077b053e82594015e06ff03b981cbc029b) (ReplayFast.packedGroup 1 0xef00e5003f836e42596007680adc1ba410860693035a81adc19420aff034a82bec0e8a0d9f00fc802942312077f03bd821641d8e))))
def a15 : List (Nat × Nat) := [(0,0x6482640f2059), (1,0xff07b036c1b00d706a831817409c04c8248114056), (4,0x14007883601aa0c806002d81600a804f027013208e04302000fc05602400e005c020), (11,0x7003601a00c805c02a013208604001e40d006102b0150090018), (12,0x3a01c20d80648318110048), (16,0xe006c03401900a8050826410c08003c81a00c205602a0120082018), (20,0x7f03f01f00f007003041780b80580280100040), (32,0x7e03e01980c906082d0152099049021810808003c81d00d206102000e0030014), (36,0x3c41c00d806b83541a00c805c82a014009904302000f20680308120082018), (57,0xfc07883541900b4050826410a08003c81a00c204802080e0058029), (59,0x5002680d506682d0150094044021410007703a010407803801b80d4060020), (73,0x6482e01600a204c8218108060), (78,0x5e02c014009a04001f00f1070035c1aa0c805f02e41680a804a022010a08003f01f40f20680308120082037), (79,0x7f83f41e20ec06d035415a09e04e024811407c), (94,0xe005701c40c0031), (127,0x7f83f41ec0f107603601ae0d5056827813809604902280f8056), (128,0x3fc1fa0f106c035c1aa0b7056827813809604902280f8056), (129,0x7703201760b0053023809002e), (130,0x7e83e01e80f007603801800bc04001f00c205d), (163,0x2580cc06402b00d804802080d405a029), (164,0x8083f41b00d506902f4128054), (166,0x35419a0b50568250110085), (168,0x1700a003c01aa0c8060025011008504001f40d004802080e0060020), (170,0x1fe0fd077035c1900be05b81f809c048), (171,0x3b01ae0d5064030017c0b905b02d01500a004f026410a08003f01f00f2068024010407a020), (173,0x7803801ae0d506403001720b6054028013c09904b82181000790340184090041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef00258265c0e5e007700c281df40b2a015b05a1823e40316006d880a81bfa009706e903bd8211416f601f9007381d5c23c2015103bf81df408f2045f07b7400860dd20693035a81adc19420aff034a82bec0eee06d306ec80ac4168a00170476825bc0e8a003503bc839a405860ecd00528398c1852002104cb80e1c0b3209010397801b402b6077d009a80834108a0839041f81c5c0dfe089d06df805740efe021505c5809e4046a023900258022c2596006b09718076e09aa026280adc23b41cc602b1073c8117c1efa049d051083ae408ee0c2d04448479200db074503748029410860d9f01e28462404d6023503bf811e4093a045f03be802bc041a0b8d0132819f41aad002183a281a540d2606b5035b8328415fe06e9061482bec0da6075708f08210c1b3e077f081a8039c08f2058d038b83214093a04eb00648115c08c20579070b8236c0a6609110546842ba002f06e903bb81a540da606b706ec80ac40d2606b5065082bfc15f6077905a28005c116e08190457822cc11720a5107348398c12de00a5016181d14006a002103bd8211416f6023500478016c03f209b500f7801b4132e03870397801dc013a077f010a82db412ce0bb700ed802240e2e077503be83ffc12260e7905a180d340ee60a8d04a88254c202a0c25037f80cbc16b6088b075c8335a013b0387037481dec108a0819034981ad40d6e0ca1057f81a5415f600a505bd807e403de0235045c822dc0eee06d306ec80ac41d8e009d03be839e40b0e0f5705a1831fc11b60c63022d80f041cb60f3705c5402760dd2077b0422822e4115e0819045b81adc0d2a077704b282ed40ee606ff048980fac259a077508e881c5c16b608db096882a5a00ef0387034981ad40d6e0ca1057f81a5415f606e9005281d140ef6084505bd807e400f20235007381b4c1bb202b105a2820d407a603c508c4801dc0efe077d0763839e41cc9006d80ad81d5a00430777034a81b4c0d6e0dd9015882d14002e08b704b781d140ef20e69016181ba414a200a50731822e4116608af040c81a4c0d6a0ca1057f82bec1232091f03ba81dcc0fda002104cb80e1c0e5e009d00368203c108a0839041f81c5c0dfe00f703bf804ac0efa0e7902c983d7c0732088b07c54075e08420d6c8095c2edc02de12d2807bc13ac1ca60c668036c0e1c0d2606b5035b8328415fe0695057d81fb40ee606e903a2800d4014a0c2903bb81b4c1bb202b103bc81da40da20b7b096d809ac046a012300478068c00b6005f007b804ac1cf2059300c381dfc1716021501088082401160d690044801b41ffe00d701ec80e64144206ff05ca820a4031b0d1300bbc06ec1491012b81c381dcc0e8a00a503be80834176e0b8d03bf808640426058f0095833b40dfd012b83b9805bc01ee00f903f681d14006a0779035b81a5401ca08c9041180e5c18a603d9038b80ee41a220c15064a830cc0256013303dd806841e62080300e38046a01cb00e501268000c11b500e581d88000c1395009d839780e1c0dd20693035a81adc19420aff034a82bec0e8a00350052830a40da60dd9015882d14106a084306cf80f4c078a0d2108c48039c046a01a3003c802740dfe077f03be8039420090021834981ad40d6e0ca1057f81a5415f607ed03a281ba4185206d306ec80ac416020769036881d5c106a084306cf8280423c2103500738068c0fca07e700048321401c206ff04648232c018200c501d28360c05b20de1053582b9c03420f21056d4005e0dd20777034a81b4c0d6e0dd9015881a4c0d6a0ca1057f82bec0ef20b45000b802940042075704758265c16be0e69073181cbc0e8a02c300bb81dec10b2084505bd808d400b601f900f7806140efa0e7905a18062c202a0c25037f823e4113a0ecf01988222c1d720d6d02218111419ae0f57018a81dfc182e071680c5c39440ee5018583bd807bc070e0777034a81b4c0d6e0dd9015882594176e0b8d05da807040ee6077f010c81bfc113e03eb0763823e41b7e12cd020a81fd408d212d104e580e4406620315048880aac091a057680bbc1ba40d2606b5035b8328415fe0695057d81d14006a072f03ab80e1c11d600a503bb81b4c1bb202b103bc8240402ee0e7902c98061416f6023500478061c0efe0b8b010a814ac01120fff01ec8261c1441018782c9824041eae08db022d844340842048b06b6810e407da052b06f882e2c1cfe023280c2c1d5c0b260901047581adc0d2a06d30422820e4107e0717037f80e64099a089d01ec8146406960dbe80bbc1d5c120206e9034981ad40d6e0ca1057f81a5415f60035039780e1c11d600a5061481b4c1bb202b105a281df4041a01350409821141072083f038b81bfc113a0dbf05e4805740efe0b8b00be808d40486004b0965836e4101e01a100bac05bc0ee5015d8454824040b1e03b502758319c24e20f9b049c812d4063e094b0857404d60e5e077d010681d5c120203870374802940d2a06d3035b8376405620693035a8328415fe0afb05a282dec04d60235002d807e4176e0b8d03bf80864042e058f009a81bfc0176001d056381dcc1b7212d90177836dc12860d1b028f830841309013583ab81dfc0b1e0693035a81adc19420aff034a82bec0dd20b7b002f809ac0efa0901001a823ac0da60dd9015881de40ed2089d06df81fd42546015d04118232c072e02d901ec8314c24e20a6b023480ee40e2e04e9024680ffc0ee60c15064a81604266e0135013483d641502055900b2c1a141bbd015d83ab81dfc0b1e0901034981ad40d6e0ca1057f81a5415f606d306ec81de4009203c101c88236c0842048b02bc8114c09d200f903ba4012607b2127101d88272c1b2a03ff0503400860dd20017005281ddc0d2a06d3035b8376405620693035a8328415fe0afb03bc82d14106a08430010839a41cc6096f03a2846241b3e077f0073808d400f201f9002481dec10b20ec700ad8265c070e03d301e28385c00ee077d0072c39e418fd0077839781dec0dd20843005282594015e020d05c6801dc0ee5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe6304b7802940e8a0021045c81254123a0925024b8245c0ee6077b03ba821140fda0b7b050083e0401ce01f903f281bfc03de0c4104b2807140efe077d0753842d40eae00e107c28055a00430777034a81b4c0d6e0dd9015882d14002e08ed04b781d140dd20ecd005281de41cc60e69034981ad419420aff057d800840ef6084505bd808d403f2) (ReplayFast.packedGroup 1 0x2f06d306ec80ac415f6015303bc82d1402ce016300b08005c11da019f00cd806741d9a))))
def a16 : List (Nat × Nat) := [(11,0x56806a8320150099049022810c07903401840b205402400a4014008), (36,0x2000ff07b03601ae0d506082f01600a004e024811e08a042815808e040), (54,0x170078032015808003881a009a048), (78,0x7f83c01b00d706883201820b9054027813208604001e40d0054024010006e035), (114,0x10007f83d81b00d706a83181820ad050027813809904902280ac040), (123,0x7f83c41820b605802bc15a0a8051023810c07002000dc05c029), (149,0xf807002000fe07d03c81a00c204f02680dc06a020), (174,0x7f83e01e20d0064030415e0ad054028011e08503801a008002e), (178,0xfb07883a81b40cc06582280f6071), (186,0x1980c803e81840ba048), (187,0xe406d03301900b404d02100e805a02200f007002400a), (195,0x17807f83f41f00f106c035c1aa0c1051028013c09c04a024811408504001e40d005402000e006e035), (197,0x7e83b01aa0d00640214098048), (198,0x4a40e406d03301900c205a028013408403a01800b404401e0090038014008), (235,0x7e836c1b00d706a8310128054), (237,0x2f80fc07883b415a08003e81d00b803c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a90134833a41ac2024709704065e120201b300da825840a3603c90048c0d0c0661007980af8000402c2016300a981de402b207770158808bc168a08eb04cb81cbc0efa01f903bf839a405860b5f03a28398c14a206e900d981dec120201ad00d8806d4044a021f034981da40d6a06d100b38024400f2019700cd80674148e05990800825840422026b014380a14181a024901258091c01ae0b7701318135403a206fe8108c1dfc0efa0745048081a540d2606b5035b8328415fe06e9061480ac4168a0769036881b4c009e0d29096581bfc1b72089d026a81dcc1b7e0e8906cc81fd407de0d2303f28292c01ae0b2700444024602be000100b08058c02a6077900ac81ddc0562022f05a2823ac132e072f03be807e40efe0a510374806cc0ef601ad00d880894043e069303b481ad40da20167040182044032a01990416820c4149600910108809ac04d20db5026a81bfa0423077d034a81a4c0d6a06b7065082bfc0dd20c29015882d14009e0d29096581bfc1b72089d026a83a2404d203ef005dc09cc1349009183bf81ba40366077b0480806d412c2051b01e4840041a4a01fa803cc1dfc0efa0745039781ba40366077b00d6806c40d2a0693035a81adc19420aff061481ddc05620b450108801e4009e0d29004884b2c0dfe039b06dc813540ee6016f0131809bc04ea0b650115401e60efa0745039781ddc056207c503b481ad40da2026b00478068c00b60079004582d9400c2022b037f802ec003a01d106eb82e0c17ce0235859b8003204570901035b81a540da6089d0268836fc0ee60d3905e4402460efa0745048081a540d2606b5035b8328415fe06e9061480ac4168a06d30027834a4259606ff06dc8227409aa077306df80cdc10aa016f03fa8024417920cef0111c09d4034a00d38131801ae00d6008a8048c2d9401a6026f0048806941b660a910134408460efe07450374806cc0ef6090100d6806c4036a069303b481ad40da20961028d80f24200201fb01438023c0346008905b28035c0e2e04ef03ba805f415820cee8104c05cc149501fb834a81a4c0d6a06b7065082bfc0dd20c290027834a425960b79037f407e60dd201b303bd8240411d601b5034a81a4c0d6a06b7065082bfc18520b4505188163c18360a9b08f28227c113a0773037f8073c03df00bb00c2c34a4014f005b072a400ce05860b4505af81d140ef60901042180f4c015e0517001981dfc216600c700778324a00670843041a82d1416be074503bd8240411d60695034981ad40d6e0ca1057f830a4183604eb03ba81c5c23ca085103f484152000706e900d981dec036201b503bb81a540da606b706ec80ac40d2606b5065082bfc15f6076905728378c1602077905a281b440eae083504218000c00660e6904b7838d40586074508e0800d40e2e11d7047a81dfc14620f5507cb813ac1536077d0053801dc190a00e10332829f41a9a00c90062802dc0dfe089d026880b9c247204d50542822ec0ee603ef018a82f2410aa016f05768360c15aa0de103dc82b9c15ea0adb06c282ba40212017b00908055e035201a0803bc1df40e8a06e90421820d40d2a0693035a81adc19420aff061481f140da200e700778069c04e2004f004480bac018200c506dc81dcc10aa016f00e782b14034202630134800ac016e085d0598400ce0eee0003037481d5c1086083500d981dec036a0695036981adc1bb202b1034981ad419420aff057d81de4168a08ad045a8239c11da02c7003b826240e5e01570652806140efe10c300e2825840316085500fc8039c028601ef001981c5c207e013503ba407e60eae0777015881b4c01c20aad055f802c40dfe071708368138409ca01f1844580ba41cce0dda80f7c1a540d2606b5035b8328415fe06e9061481ddc009e0d29096581bfc20da0d4300f2c1084029101c583ab8133409960b4300cfc1bfc1c2a077280c2c23a411ce08b5029a825ec1c0a0c7f06638056e0846052109a14055e0dd207570421820d40ef6077d0053802bc00660b93007081c5c02860cbd03bf8167c0a2e0ceb027881dd410a2013580be82fe2014f077b00108489a00ef08ed045a81ba40eae0843041a806cc0ef601ad00d8806d40d2a0693035a81adc19420aff061481b4c1bb202b1057d82d140e8a038d001a801dc0efe11a708eb8039c04e207d300078013c05d60db903b982154159207e503f381bfc216e077b034981da40d6a06d103be8489c02de01cf0052c292c04d1007783a2822d40dd207570421806cc0ef601ad00d8806d40d2606b5035b8328415fe0695057d828c400ee0f97065281c5c09da07eb0819401de0dd20693035a81adc19420aff034a82bec0e8a0035047681d5c10860835061481b4c1bb202b105a281df400ee11a700738069c04e2004f0175836e40ee6085500b78073c0342027b0134401de0dd20693035a81adc19420aff034a82bec0e8a003504748239c116a08ad03ab8210c106a0c29003b8013c01ce10d50004401de168a0695036981adc1bb202b1037481a4c0d6a0ca1057f82bec0e8a0035001081df411d208e7045a822c4115a0757041a830a40f8a0769036880bac1b720e8903b980fbc10aa016f00e7849340056004b0004803bc024e0271008b8048404c6026903f28217c10fa00a7059882ce4001e088100454012e02de0855001a8210c106a10d508e081fac018600ef0093809c4001e0ac900468048404d207e504258217c10fa10188010c1df40dd207570421820d4015e0f9300104000e0dd207570421820d40366077b00da81a540d2606b5035b8328415fe0c2903698376405620afb03bc82d1414a202d30456822d411ce08e9016180b040e8a003508e08475c0e2e000903bf8039c01de0a31027583e5c009e00890064830c4069a0a8d04a88254c0042072f0175832ec00060cc68010c1df40dd20695034981ad40d6e0ca1057f830a40eae08430027820d41a5212cb037f836e409aa12c103b94005e0002015f034a81a4c0d6a06b7065082bfc0dd20c2900ac8005c0eed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3503bb823ac132e072f0369837641cc60e690528806cc0ef6090100d6806c4036a02b103b481b440efa003300fc81dfc00f2080f041c820fc0e2e06ff044e836fc179208a900be8065c09a204c9026a812fc0ee60e1d00b78066c19de0a4702cc80974200204e501a5836641bb6024d01278108c11b6045700cec11c41409019b826a8134404ea) (ReplayFast.packedGroup 1 0x3cc3adc073a120d01ec400ce02be0001037481a4c0d6a06b7065082bfc0d2a0afb00b18058402a6077905a28056402ce00170117808c4043e0225000182d7c0e8a))))
def a17 : List (Nat × Nat) := [(1,0x3e01b00d0064030015009904302000f207603a01a40c205602a0120070018), (11,0x2a013208603c81a00c2059), (16,0xfc07883b41aa0c806002a012808804282000f206102400e006a026), (25,0x7e034015009904301e40c2059), (37,0x1f80cc06002d810007d03c81d80e806c03301900c204d022010808203801b80bc0520220090028010007), (53,0x26c0b603b00f407003701a809804a016), (59,0x5041f80ed07003541900b605a82a012808804282000ec074032018409004101c00d004c016), (60,0x4b02000fd06082d81600ac05001b009a03f01e80d405a029), (72,0xef07602f01600af056823c11802c), (82,0xbe03f010007f03e81d00d8066032017008402200f007002400a), (83,0x9482b00d804d01e00d405a029), (93,0x17d06603200d805c028012008800c), (105,0xbe04d81f80b604001f40ec074036017007003701a809804a016), (154,0x14e06701fc0dc061028013c04e007), (171,0xa6838010006102f01700a0020), (173,0x7e83e81ec0f306b83541760b7), (194,0x2b015006c02680f007003501680a404c008), (205,0x16107e03c41da0d5056821410007f03e81d00cc06402e015009e04d0240108062022), (206,0x3e81c20dc06d835c1a40ca), (207,0x6603201800ac04001b009004101c00d4052020), (226,0x3f41e20ed064030010004801c00d4052020), (242,0x10107e836c1b00d706a82f4128054), (247,0x2b015007d036013407003501680a404c008), (248,0x7e83a81cc0d706a82b414a0a204c825010a054), (253,0x9403b01900bc05802a010a04801c00d4060026), (260,0x3f81f40f606603201840ba042011007802400a), (273,0x5841f80b604001f40ec074036017007003701a809804a016), (282,0x9403901a80cc06402a010804401c00c0054024004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15903bb81a540da606b706ec80ac40d2606b5065082bfc15f6015303bc82d1402c205b900b38058c0dd20c29000b808bc0462021f0112806d4036601b100d68188c0ef60003045b820641232091f0528839a41cc6096f03ba81dcc0586074503f6800d40012099702e881cbc0042005303bf8013c099a04c505a181bfc003a0d2903f38395c05de012300cc8326c07de01168027c247c0ee6091903ba8249410320695034981ad40d6e0ca1057f81ba418520769036881ddc0efa016f00e7802a41006080f0416820c4011e0a4b00278034604d602688054c1df402de0745034a81a4c0d6a06b7065082bfc0dd20c2903b481b440eee0e570068833bc033606fe8029c1dec0a1e06e9034981ad40d6e0ca1057f81a5415f60745001a824640eea07ed0369837640eee08b7073480b0c123e07730731822e410320c2901588014c1cf204cd025e81bfc1c3a0e570726829fc106a0c4c8029c1dec0a1e04ff037481a4c0d6a06b7065082bfc0d2a0afb03a2800d4123e0773048c81dd4124a08b90459822bc103208b7061481b4c1bb2076903bb81df402de01cf00298200c101e082d04188023c009e026b00918098c022e011b005482e5c02120b328047c1df40e8a081909658326c07de09a501398049401a5005383be8073c0dd20693035a81adc19420aff034a82bec0e8a003503f681dec185206d3072b81bfc099200530421820e401ee07168029c1a540d2606b5035b8328415fe06e9061482bec0e8a003503f68395c0dfe077d00b781dec0ed206d103698034400a60717007b80ed4135600af05468254404c60579003bc09d425dd005383f6800d401a20e5700b78376400860077002784b2c00a6022300d04014e0fda048f002d80f6400a603b900998315200b703c101cb80e441c2e0579046d814cc1bdd005381ec80cdc07720a2506d94010e015e00c30131809bc01110021837481a4c0d6a06b7065082bfc0d2a0afb03a2800d40ef6091903ba81fb4123e0773045c822cc103208b7061481b4c1bb2077903b481b440eee0043073c8164c1846002103bf805f420020995038b8139409c20053041f834a41cae028700918023c027e0d1300cc820b4050a10c70045835a40272088106224014e0eee02b1036981bfc03e20f5e8010c1dec0b260c23034981ad40d6e0ca1057f81a5415f6077503f681dcc18b20ed502768387400420a7f07ab8236a0087061503a282f5c0dd20693035a81adc19420aff034a82bec006a05bf02da81dec1232077503f681754123e077302fa817e4124a060d045c822dc0c360611030e818840bae0c2902e181ddc0da60dd90158816cc0c5e07690368817f40c0605ff02f7818a40efa016f03028016c0c5a077f054a805f40c12099502e581c5c032e080f04218010c107e0cef02f0816ec0b9206ff00d4806941636019506b08022401160d69007c8308c2416006102f5813c409c205df01ec82cf416760617070e80e6c172e005302f9817640bca0f1a80cbc1dfc0ef6091903ba81d140dd2017d04ca8247c0ee6077d00b781a4c0d6a06b7065082bfc0d2a0afb001a816d40fda0925040c830a40ed206d10068820d4105a083102f08292c032e0d290135836d2032f0717030481df40efe0a950316818140c5206e9034981ad40d6e0ca1057f81a5415f60745001a816fc0ef6091f03b9824640eea08b9030d818440c3a062102eb81b4c1bb2062f02f781bfc032a0c23027880a14052a0287013280e6c03f5019582e48172c0c2a0bd702ea8247c0bea091902fc824940c1a08b90459822bc0b8603c901e1814140bb6032f01988177c0c320e71044584b2c062e031905468254c0bce05bb070e817140bd600d782f9816ba01a3016f0677809d4034a01a3058e802240116004f03f28035c17b9005b837481a4c0d6a06b7065082bfc0d2a0afb03a2800d40ef6091903ba81fb4123e0773045c82064185206d306ec80ac40ef2076903688163c18b20c23038b813b410720021006880654105a0831068f803e4032e005b0072c34a40dfd005b845c807ec0b1e08b7015881de40d6e0695002d80e5c0aea00e480cbc023c027e008b0688804e400c20eea8068c1ba41072058f048f81dcc0efa016f03a2824640eea0925045c82064116e0695034981ad40d6e0ca1057f830a40ed206d1069081bfc00ee005b05b28069419dd007780b7809ac011e01a305008022401160d1100d081f94077200d10030805ec07b20a4901cd8017e036e0262802dc138c0b1e08b9034a81a4c0d6a06b7065082bfc0dd20c2903698013c03f612cb01e080e5c07220c9b046d80fb409160def072e400860dd20717041c81a4c0d6a06b7065082bfc0d2a0afb001a81b4c1bb203cb07588017c03f50009837481a4c0d6a06b7065082bfc0d2a0afb03698376405620b45045b825bc0e8a003503bc839a40586077b048f81dcc1cc60a51045c81d5c1c6a11c1041a8210c23ae071703bf813ac00120a8302c281bfc1daa0c2300e9813141ce60a430725400260dd2074503ab847040e2e077b034981ad40d6e0ca1057f81a5415f600350421820d423ae077f0275824640eea07ed048f81dcc124a08b90459822bc103206d306ec80ac416020ad103bc82d140ed206d103be805bc247e06ff002d8143c004204bf003b832140cca0009006480314119208cb065f80d341c2e0de1054682b9c12660adb02ad8094415d1005b83ab81dec0a3a005b03748210c0e8a0695034981ad40d6e0ca1057f830a40f8a06d1037f80b9c1952122f01cf8353411b600e7007782b241052004f004481f94005600c1003cc03141661005b83ab81a540d2606b5035b8328415fe06e9061483bd41d0e0033865481bfa0007015f000081ba4002e01b303bd806d4044a021f0118808bc0d2a0693035a81adc19420aff061482bec0da60dd900a981de4168a015903bb8059c02c601610001823ac132e0b5f0480839a40e5e07450161800d40066059304b0828541a3a0b43037f81dcc107e001d069481f9c011e005b0044801e400ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x333066380d8406c6031706f783b641bb5000983ab81df4015e08e9045a822c4012a08350004805bc247e06ff000bc0b741539000983be81dfc11620757004a820d40eee02b103e282d140ed206b7035a81b440d2a077301f5836e418720be3020a80b94198e06ff05358210414fa0aa7094f806e403920a99059b84b3c1042000c8001c057c0002) (ReplayFast.packedGroup 0 0x1d83be8002405c20dbd096480c440ee603ef017d8215402de125d037f8296c20da))))
def a18 : List (Nat × Nat) := [(1,0x15009904301e40c2059), (4,0x7e03e01d80d006403001680a9050826410a08003f01e40e807203401980c205402400dc06a018), (11,0x7e03b01800b405802b415209c046021407802c), (14,0x3fc1f80f807b03b01cc0e406a83401900c005c02d81600a90510284132092046022811008604282000fc07903a01c80d0066030815009003701a80a004c018), (25,0x7603201780b5058021409002c), (33,0x3f016c08003e81d80e806c02e010407003701a80bc04c016), (45,0x4001fe0ee07203781ae0c105e82e415a0a204f024811407e), (47,0x17c07e02000fa074035817009a03c), (59,0x2fa0ff070037c1ae08003081700a0020), (60,0x12502d010407e03a01b807002400a), (104,0x9483f010007d03d01d00d805c), (107,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583280ca), (114,0x2500c805602a009003801a80a404c008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x773042a8073c02de0117091982014234e00b080cbc000402be077d05a28058c02b20777034a81b4c0d6e0dd901588058402a60779000183e240e8a0757004a820d402ce0221010d808540162077b042c8068c0e5e038106de803e40ee500b183bf81df411da08e9045a81d5c106a0777015882d140da600a903b9805bc247e06ff063081324097e12c5039783a4419aa0509027d8252c1bb6042302918290408de04388054c1df40eae0835034a81b4c0eee0dbd01f58134409a604c7039782e3c0dfe0aad0055829ac14e5001d84738000402be0b4500b1805640eee0695036981adc1bb202b100b08054c0ef2000307c481d140eae0095041a81a4c0d6a0ca1057f82bec02ce001d0054808a4032e018b0295821540162077f00638261c032a084103f380664234e0ac90077832d2033307cd03e78048e0e8a075700638025423ae00890420803bc0dfe0199051d402c60eee0695036981adc1bb200a900cb8062c10aa052b04748239c116a0b45015883e240e8a0757004a820d40d2606b5065082bfc15f60c7f0010802c401f20381039783a84039206ff016e841b4021301e507b3403e6116a08b1015882d140212072f017084b241d2200f90188402c60eae0847034a81adc032e08e70474831fc10aa07770295822c4168a06d306ec80ac41f120745004a820d40b0a012301c081cbc082e0f3702b4827b4141e045b00588350c01c206ff007483db4180201fb81f783a220247019702c281d5c108e0695035b8239c11d20c7f03bb814ac116a0b4503698376405620f8903a280254106a0693035a8328415fe0afb016980b0c02460c8d08eb81a1c01d20f7b0600815a2024702c302c281d5c108e0695035b8239c11d20c7f03bb814ac116a0745004a820d40d2606b5065082bfc15f606d306ec82d140246072f086880b841d2203a307bd8140c01c20e1700fcc03bc03e300c900444048e0eae0847042a81ddc0a5608e703a280254106a0695036981adc1bb202b1020b8048c1e6e056904f681114141e045b06b68350c07de0f6d037f4065e11d208b5045882d140eee0695036981adc1bb202b107c481d140eae0095041a81a4c0d6a0ca1057f82bec0efa020d010781cbc21a203810170836f425920e91005c80b4c06220f7b01b381dcc07de03ed04a580b0c05f60905042a805bc198e03ab09818108406660439019e80c5c0672092704948376c06ae095d0045803bc147600c702bb81dfa015308e90473822d4168a0695036981adc1bb202b107c481d140eae0095041a81a4c0d6a0ca1057f82bec032e018b042a806a4071602d30161806d4108e00a903bf8475c0f9e0f7b001e81f5405ba09a107c081bfa01530757045a806d4108e052501c581a540da606b706ec8062c11d208e703a280ac40d2606b5065082bfc15f60b45063f8160c015201c9039782a9421a206ff01d18074e1eca101480e4c1d5c0d6e069500d183a840ad60569037f8116c1a8501b583bd812b413ad01a9845a81d5c012a0835035b81a540466023b0122843540e2e01b503bf831fc0042084707c2803840372101500d4406e60b0a11a480dac1d5c012a123b08d382104035306ff00ccc0b74074e106c80cbc22d4168a0695036981adc1bb202b107c481d140eae0095041a81a4c0d6a0ca1057f82bec0efa019701c580b4c05860199042380694134200a9001e8475c0efd01a583ab8211c10b2077d041a80ac4168a069503698068c0e5e0dbd029381dcc21a2016f00de8259401720a8a8054c2684007a00a880d1c1d5c108e00af0070807fc220e0bb503b981bfc033702dd06dc402a6095a058900548147a0333038b03a281d5c012a0b4503bd812b413420e9104c2800f40e5e121103bf4065e0efa08e9045a822c4168a02b107c481d140eae0095041a81adc0d2a06d30119808ec04720a7d086a81bfc0e2e02dd05f1841b4247a0333052d80fb401720381074883354062e0cc7091d80b4c1ef6094b06ed810840efe02c300458148c0a6205550069c0d5c18a1001d8476822d41162000100af82d1402c6015903bb81a540da606b706ec80ac402c2015303bc8000c1f12074503ab802540d2606b5065082bfc15f6016701108086c043202170109808540efe001d00cb81cbc070202e106de84b241d22031107bd81dcc07da094b025c8034c0a26050303be805bc011e0def090b8331a032f077905a281ddc0d2a06d3035b8376405620f89000e821640efe08ed04748239c0e8a0757004a820d40d2606b5065082bfc15f6000900c5831fc024602c704bd8331c02720ea100cac3d9c0dfd013983bf81d5c012a0585009c805f609d60133009fc00e40e2d0139870b8023c12060ff68099c1d5c108e009500f4813a409d60775083381c5a0247085903bf822d40eae083503a281a540da606b706ec80ac40d2606b5065082bfc15f60b4500848034c0f9e0f7b03ea83a1c023702dd037f40426116a08b103ab83a840dfe02dd05f1839b4061600f981f683a7201a708e70474831fc11da08b502c2802a40b020e1700478122c02de0cc704818318a01530503076b80c32011f0859041a8160400a70e17024784bac1f09000983ab8211c10b208b105a281a540da6077703be800241b7a12c903b980fbc0c55001d83bf822d41162075703a281a4c0d6a06b7065082bfc0d2a0afb036983764168a077703bd82614094204a7001081df4003a072f01c080b841b7a12c9018883dec0ee603ef076b80bec10aa016f091a81bfc245e0333066380ce40916004f86f7815da003b0693035a81adc19420aff034a82bec0e8a08b503bf800840da60dd9000e80e040011002183bd81d5c012a0585088b8146415860efb038b813b41d0a0774800ec1dec0efe08b503a281a4c0d6a06b7065082bfc0d2a0afb036983764168a001d001c83dec0e2e02e1088b80022003b077b03bf822d40e8a0757004a800740b0a1117028c82b0c1df6071702768419c0ee9001d83bd822d40efe098502538128411620745034a81b4c0d6e0dd905a2800740eed) (ReplayFast.packedGroup 2 0x2dd0185812b4034a077a80b5c057c0efa0757004a820d40f8a0693035a81a540da6015903bb8059c02c20dbd01f5836e40e5e0be30172802bc0dfe0f7f04208074414fa0aa7094f803a40326017300b58003400ae0b2f03fb83dca0163077d045a822c40eae0095041a81ddc05620b450119808ec04f2023d053e81bfc05ba0c6105f1836e407da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x77d0473822d411620b4500b1805640eee0695036981adc1bb202b100b08054c0ef2000307c481d140eae0095041a8059c0162038b016980b0c02d6077300b7848fc0dfe) (ReplayFast.packedGroup 0 0x92c142407560c6b06ed80d5c011600ef0092833a401c100b180cb8000402be))))
def a19 : List (Nat × Nat) := [(4,0x7e03e01d80d006403001520a104c821410007e03c81d00e407103401980c205402400dc06a018), (14,0x3b01a00c0050826410c07903401840b2028), (16,0xff07e83b01a00c806002c00f2070030812006e007), (39,0x1fe0f607703981c80de06d82f814407e), (41,0x10007f83e81dc0e006f835c18008003f01c40c205c0280104070020), (71,0x4001fe0fa07b03b81c00d706002000fc0710308170082038), (84,0xfc07c03c41da0d806683201800a904a02141000740308150090038), (88,0x7e03b41800a104c82180f207403401840b2028), (105,0x3e81ec0f4079834816a033), (124,0x3e01e00d506403001700a9050826410a08003881a00a004d02400e0050020), (132,0x2020fd07603601ae0d505e82b415209e04a02140a802c), (141,0x1900a9052821409002c), (145,0x7e83b01900c005b02a414208504001fc0f20760240098040016), (146,0x1f80f107683a41cc0e4068030017a0ba05b02d41660b0057828813808003b01c00b804d022010407803801b8098040016), (153,0x3fc1e20ef06403000f2071030812006e026), (156,0x7e83e81ec0f107603801ae0d5064030017608003f01e40e2061026812006e007), (159,0x1900ae02400dc04e007), (181,0xfc07683341900c0054827812808c04402140f2074030816406e016), (190,0x3fc1e20ef06403000f2071030812006e007), (202,0xfd07603681900a904f021409002c), (203,0x7e03b41800a104c82180f207703401840b2028), (204,0x7e83b01900c005b02a414208504001fc0f20760240080012007), (205,0x35419a0ad0548250110085), (209,0xf006a83201800a904a022010a08003e81c40d005002400e006a020), (212,0x1fa0f8076035c1a00c806002a414209e04e021410007903b01d00d0061026812006e007), (218,0xfd07c83b01a00c805802a40e0048), (220,0x7f83f41f40f106b82f815e07e), (233,0x780300100071034013408203c01c00c005a020), (248,0x13605f82d80ec04101c00dc04c016), (252,0x14105f82d80ec04101c00dc04c016), (253,0x1aa0a404c823010a045)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x130308e08475c154e06ff038b81dfc09d600b5003f8083c21a203a1018f8038403f20c30803fc210c106a016f05538025400fe0232805ac199c1479007f80b78215410860035041a808ec04f20239011e8090c01c200e30332809a401160117009080684016e00b90062821f40fee085b052e849e4166a065f00948044200e7000100af81df4116a08b1045682d1402c6015903bb81a540da606b706ec80ac402c2015303bc8000c1f12074503ab80254106a016701108086c042a077f003981dec10b201c100d182a240e5e01ff06de84b2421aa0a7d07c280fb40e2e06ff06ad8137200e70b4503bb81a540da606b706ec80ac40ef20f8903a2808540efe021903be81d5c10860693035a8328415fe0afb001a830a411da08e9045a822c4115a0095041a802a400de077301c080b842592085500e7805bc05a603ef091f84884058606ff00058435401c200e3038b802e40192007f02758297406ca1031029180d72001706ff03be81dcc02de0855041a81a4c0d6a06b7065082bfc0d2a0afb03bc8049c034e0271008b804840342026303fb8123c01720b15052e80cdc0252090f074f81dd20013000100af81d5c003a084304748239c168a016300ac81ddc0d2a06d3035b837640562016100a981de400060f8903a280254106a0693035a8328415fe0afb00b380024031608550005802c40dfe0195016e841b4130e03a7029581494247601a9010c801ca0163077b03ab840541d4201ff0397803840a5200b50868401ce0d2a06b70473823a40efe0c7f045a822c40eee02b103bc82d140da606ff00ca80b7417c6106d019982364221a0421053f8122c07da014904ac8335c0b02005184a68376a0017077700c581d5c10860745001a81a540d2606b5035b8328415fe0c2904748239c012a083501588002c00a2066700d4814ac130e0cc700ca81f9c0cba01c3070681cbc072610d08028c1ddc03160855045a81d140eae0095041a80084036a077f00d48469c0246052b03e98261c159207e700ca4002e11da08e90473822d40d6e0695010c808540efe0c7f0010816140272013302c08122c198d000980008057c0eae001d0421822d411620b4500b1805640eee0695036981adc1bb202b100b08054c0ef2000307c481d14012a0835034981ad419420aff057d8059c0efa0009000581dec10b201a30397836f42592077301f7805bc12ca0f9f00ff81bfc005f0ca90015c02e401c1000b83be81d5c10860b4503bb80ac40ef20f8903a2800d40d2a0693035a81adc19420aff0614823b411d208b5045880254106a07c5036881b4c00de03810170836f4259202d303b980fbc0586085500b78470423ae071703bf813ac00e61303020b81bfc19520a5b005c8331c01c2082902458039c01de01a7011d80144011201a10119821bc005600c10062800bc03220b3100c78002c0fca07ed064c401ce0cce0d628037c1df40d2a0693035a81adc19420aff061481d5c106a072f003984a2c1a59000980008057c0efa0b4500b1805640eee0695036981adc1bb202b100b08054c0ef2000307c481d140d2606b5065082bfc15f6001d001a822d411620757004a820d402ce0221010d8085c04260215000481dec10b201a3039780b841b7a12c903b980fb402de123f092081bfa0013077f03be81d5c108608b505a281ddc05620f8903a280254106a06950369801bc130a013300048147c0e5e0dbd03b9805bc037a123f037f832a40172008d85398353200df077f03be81d5c10860695034981ad40d6e0ca1057f830a4116a08b105a280ac41f120745004a820d40f8a0769036881b4c061204a701828128405a60db9016181dcc02de123f037f841b414b600b906638038410520def0073809c400a202630132821b410ee0a99059c8094c1ee2002a800ec22d41162000100af82d1402c6015903bb81a540da606b706ec80ac402c2015303bc8000c1f12074503ab80254106a0693035a8328415fe0afb00b38007401620b43009281dcc10aa01970102808a40a5609870663801bc0ef60a89007c807fc070210d5039781c5c1d4201a48037c1dcc168608e90473822d40e8a0757004a82d140da607770266812f4098a04df037f82104039200e900778049c04460dfb025083a440e5e0ab30172801bc061e003d017880234045f00c3038b408ae0da60dfb025081d1402e6077f04c08031c09ca04e7065a83ac40e2d0223842a80ac41c020e67050780fbc16a5020583bb82d1405620f8903a281d5c012a012503b982154168608ed04748239c106a06b7034a8088c0ef60ce70544807fc048a0205086a8469c0466071703bf80e2c0a4a052f063f8160c05a60ccd02478110403420a0f021c4088e11d208e7045a82d140eee02b107c481d140eae00950266812f4098a04df037f821040392023b011980e2c0a4a04ad016980c2c0423054d044580746088a0d6c80e4c1d5c012a0835086a8469c0e2e077f0275839ca032f015f00008059c02b20777034a81b4c0d6e0dd9000182d1402c602b100b08054c0ef20f8903a281d5c012a001d0058804940ee6085505a1822d411620835034981ad419420aff057d808840432021503bf8065c0ef600f9054480e04058e01ff0397825ec21aa0ea1066381c5c034b06ff016e83322032f0695035b8239c11d2021503bf831fc043208b503ab80254168a06d303bb81614097a04c5079e8065c1be201730746839cc1c2e0775038b8032400720fa480cbc161411ce08e9063f822d405620933021181484221a0e6706288331c1116090902bf806e409f60ede80b9c37ec09420e048092c2d0c0eae0835034a81b4c09960dbd026c81dec0e5e06ff042c83d8c151100b1800e823a4116a08b100008057c168a016300ac81ddc0d2a06d3035b837640562016100a981de400060f8903a281d5c012a0835034981ad419420aff057d8059c0efa01970058808a4041a020f039784344070202e106de84b241d2200b9016980d9c06220f7b03b980fbc07da094b025c80b0c120a016f017d814340249) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x779000183e240e8a0095041a8059c0efa0073003781dec10b201c100d182a240e5e01ff0170836f4259200e1053e80fb401720a53037f401be0efa0757042182d140d2a06d3035b8376405620f8903a281a4c0d6a0ca1057f82bec006a0c290476822d4116208ad004a820d40ed2006f01c080b841b7a12c9016981dcc07de02c3042a8073c02de) (ReplayFast.packedGroup 0 0x6f85a28058c02b20777034a81b4c0d6e0dd901588058402a6))))
def a20 : List (Nat × Nat) := [(4,0x1d80d0060028413208603c81a00c2059), (5,0x2820ff07e03d81c00d806a83301900b805a82c014809c04c823010c08003a01b00c20560240110082034016009802c008), (14,0x1a00c0050826410c07903401840b2028), (21,0x14006002f410007d02080e0060020), (23,0x2800ec06002d41600ad04282000fa04101c00c0058020), (40,0x1e40ef075039018e0a2), (55,0x1f80ed06803201800b0050826411808603c81a00c20590240104060029), (70,0x10107e02f410007d03a01b00b804101e00e0060020), (88,0xfd07803541900c0054826410a080034014009a04801c00c005a020), (90,0xff07c83c41dc0d005802a40f2029), (146,0xfd076835419a0c806002a410a0800340184090038), (185,0x1fe0fd07903c41da0d005802a4144070), (232,0xfd07b83601ae0d5062025c128054), (264,0x2000fd07c83d01d00d806b83541700a504b825010a054), (273,0x2980fd07983601ae0d5066026410a06c030815009a02d), (277,0x13609703f41e40f107683401900b605802a40ec0700240104070007), (279,0x1900ae024010407e037)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc3016e835bc00fd002783b982d0c11720819045b81d140eae0095041a81ddc05620b45034981da40d6a06d103698246409fe050f028580714099a0775037f81fb410820aad03f383a1c01d200ef00938050c0fa207cf05598088c1b4e11d707b880b94004e0dfb03bf8326c061e0863029983a0407de02f1070b81604134a011d038b80324091e017100858433419fe0089043f82922001b000100b18056402be0167000182d140eee0695036981adc1bb202b100b08054c0ef20f890004822dc250a0a5101c5839a40586001d03978398c117208b30457820640e8a0757004a820d4001a077b0673800b41d420aad03b9807fc122603eb06dc8119c136a077506b680c0c05fa0d5d05478077c03ba0445022181c5c1b920cd3071f400b60eae0ce703bd802540eee06ff00ca80b741d26042104c3836e4074e0149029581574005a00e1091d8122403fe023b03bf83b1c1c9e02328006c000402c6015900af8059c00060b4503bb81a540da606b706ec80ac402c2015303bc83e24001208b709428294407160e690161800740e5e0e63045c822cc115e081903a281d5c012a0835034981ad419420aff057d824941232091f03ba81dcc0fda002d042082ab41d0e00ef03e881f3c23ae0f7103bf81614001a008900648030c0e2e04eb00dc83ef41c66055102a780bc4016f0e9906ed4003602be000103bf8050c10320693035a81adc19420aff034a82bec0eea07ed03b98369c034e01270076803a4168a016303698376400060161045b84a140e5e00ab03f38210402a6077900ac81ddc1cd202c30731822cc05620f8903a280254106a076903688059c04360219010b8084c001a00b7002b80b94004e0c9b01f782694023a019300b88042c1ee60a48805bc1dfc0eea077306d381f9c0d6e06b5034a81a4c16020ad103b481b440da6077700dd8073403960b3d079882e5c0f760add056d82b9c1bc200b700c9802e60226013a805bc0684023e048f00bf80434197e096b063f8236c1cea00558481815f2006b058501588222c05c603030733837c40a39000d83b981f9c0eea072f03bb8398c056207c505a281da40d6e06b5036881a5418c20d6f063f80034134a011d0507805bc021a0a7f0768400360fce01bb002a8073403960b3700388318c001a0d4300b8829fc023e040b070e400b60ee6077503ab802540d2a0777037f8065405ba0e9301998261c074e052b091d81dfc14fe0959070e400760e5e08b90459822bc1032074503ab80254106a0777034a81b4c0d6e0dd9015881f140d2606b5065082bfc15f60b4503be802bc041a00b9091d802ec124a0919048f81dfc0eea077303f6805bc247e06ff016e8318417c60a5b0915801bc07da0823000e808cc082e023b011e8090c100a080b041d835440342011f038b80324025204eb058b800f41f79001d80e3806dc0e5e074503ab80254042e0213001683cc4006a07bb07b8830ca0013000100af82d1402c6015903bb81a540da606b706ec80ac402c2015303bc8000c1f12074503ab80254106a0693035a8328415fe0afb00b38002414a20e69073184a140586072f000e802dc1686012503b9821540182077b0673802c4151206ff00ff8227405ba08f70260835bc21aa11a7045d8258c0e2e0bc903bf822a4242a0e1d053f403060eee074503ab80254024a0773042a82d0c106a0b450369823fc038a04cd026f81bfc10820aad00748049c03fe0ab3011180b941bf604a10187800f4129e02f104a88475c1302071703bf807dc1cd601dd024681dd2016f0b4503bb80ac41f120745052884a14003a038b073181d5c012a083500c582154016e077b0673802c40dfe0195074981084130e03a700a4814ac0aba00e1091d807fc0476077f0763808cc09160e4e805bc1ddc168a02b107c481d1414a21285000e8062c10aa072f073480b0c07160e6303ab80254106a00b7006082104155a04170077808ec0466052b04c38039c0efe00f980638475c196a07cf07434039e0eae0095041a82ab403fe01a70420823fc10aa06b7034a81b4c0b0a002100e1807dc03d2051f071983cdc18c60a0f022f811ac034208db0247809f41206057a8060c23fc0eae009503bb81bfc032a0e9302108261c074e01490295848ec0466077f011d83bec01c100b7847f81ddc168a02b107c481d1414a21285000e8062c10aa072f073181d5c012a0835034a81b4c0432021503bf8161400420efb005b8070c155a012700ff807dc03d2051f025380c0c1c6604a106dc816041c2e0223075c8123409160ddb044481dd423ca0865045d837b4068204ba805bc1dfc0b0a06d303bb81bfc032a089d05f1844340916055301f68421a003b072f01c581d5c012a083503bb80ac4168a077d0057808342476077f005c823fc017600b7000e8210c0612016f077f82a9a0177077d010681d5c106a0777015882d1401520773042a8073c02de006f091f831840dfd00b983ab820d40ef6085900d1402de07160757004a81cbc0efa020d0057848ec0efe0835015881f14168a06d3047f8007410aa016f091f81bfc113a02dd063082f8c06660a5b045d848f41b7203ed0411801bc037a09850250800b4082e0233041d83bec04f20243038b8163409f2026501a080c5c03420ddb02478336a015b055702bb400b60e5e020d03ab80254042e02130016401be0efa020d03ab802bc154e02630402802ea005b072f03ab81da40da201b700e383cbc167207bb001683dfc1865001d847f81df40eae083503b98227c07d60db905f181054060606ff053582614108201bf0553400260002015f05a28058c02b20777034a81b4c0d6e0dd901588058402a60779000183e240e8a0757004a820d40ed20ae506f181ad40d260b0103688059c116208b50473823a4003a08430004801bc1686012503b98215400e601c503bd82a24016201ff037f8435401c200e3066180b7400ff07170056803141ed5007383bb80ac40d6e06950397814a4130e10a30868401be0012000100af81d5c003a0843045a822c400dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaa70535805bc14be07728004c000402be0b4500b1805640eee0695036981adc1bb202b100b08054c0ef2000307c481d140eae0095041a81a4c0d6a0ca1057f82bec0ed20ae506f182c040da201670004822dc103208b3045c829441cd20e63094280e2c0586072f000e800341686012503b98009c0ef60ce70544802c403fe06ff086a8038401c6) (ReplayFast.packedGroup 0 0x6c1d5c106a08b104768489c03d601b300f683a440e5e))))
def a21 : List (Nat × Nat) := [(4,0x30013208603c81a00c2059), (6,0x7e03e01e20ec07403541a00c806002c01520a104c821410007d03c81a40c2048), (19,0x1fa0f107683601ae0d106603201800b6054827813208504001e40c205402400d402c007), (26,0x3fc1fa0f1076035c1aa0b905802a414a0a204c82140e0054), (42,0x8003fc1f40f606f02f417607e), (55,0xfc066032018008003c81b00b8050024011006a020), (57,0x3f41b00d706402a41420990428150090034), (86,0x7f83d81e60ee06f02f80fc07b), (91,0x1fa0f207603a81d00e606a82a4144085), (92,0x29c0ce03681780ba050027813408c00e), (93,0xfc07c03c41da0d8064030015209904282000f206102a0120070035), (124,0x26c0c005b02000fe07903b014009a04101c00dc06a030016808002c007)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b0054400360e5e075703be802bc117208b3040c830640e8a0095041a81a540da606b706ec80ac40d2606b5065082bfc15f60b01056882d140ed206d1049282464123e077503b981fb402de123f037f800b405ba0c6105f180ccc14b608230465801bc07da086900db8003421aa00e10770835441986071704218031418660cbf018b80c3c0f760de1001e80bc415ce0af9056d821cc15d20b1906d3400361196083503a281adc0d6a0695034982c0415a20769036881b4c01de01a700d0805ec02fe0ae9056d82b9c1bc20ec9065f4002e02be000100018002418320225010f82d1402c6015903bb81a540da606b706ec80ac402c2015303bc83e240e8a0757004a820d40d2606b5065082bfc15f6076903688059c0016000d05a18003c1cd20e63094280b0c0e5e002103bd8339c036601af00d58216400e60aad0055803a401da00ef0093807fc03e6005703b98088c01f2012503bf83a040116077f03b982d140d2a06d3035b83764250a072f03ab820d4155a00ef03bb839a4058602b107c481d140d2606b5065082bfc15f6003d003080224125e03ed006480bec1d720d6d027a811140aed007383ab820d40e8a0777037f8227405ba08f702608135c1ade08bb04b180c3c0676003d038b83a3c21aa00ef008e4008616860c1903ab820d4168a06d303bb823fc038a04cd02628132c0dfe0773042082ab4015607e70074803ac01de012700104003e001a0b43060c82d140eee02b103bc83e240e8a0757004a820d40ed206b50368822c4116a0073006081dec19ce01b300d7806ac10b20e91000782ab4015600e900768049c03fe01f3002b81dcc04460123009283a24061e007181f68018200af0b4303e2836e409b202e505228015c1c4a0071043d81f8c0469000f83ab8339c11da08e90473822d4116208ad03a280254106a0777015881de4168a06d3037f80b7418c204c1026b8136412c6030b018780b1c007a0e8f000784354234e071703bf80bc4022e0e72808fc15841c01000f83a2800f40ee6077b042c81d5c19ce0b43041a81adc0d6a0695034982c040ef20769036881b4c0eee00ef00938069c03fe01f3008e81f4c0f9a000f056481f9415de0af1057a81ee415aa0ad706f082b9c15b6011f0507805a41c020ae906ed8108412a6095102264047e15ba07bb03b9806840242085b0096821e415d2077506d880ff415f1011d83a281d5c012a06b7034a81b4c0eee11d7004481dfc019200c3063f81c5c1c2e02f1008bc1584237100c18039822d416860c1903ab820d4168a06d303bb80714099a04c5026581bfc0ee608410556802ac0fce08550074803ac01de012700918008600ae02230172821ac1bf6022b01878218c00c1000d860c82d140eee02b103bc83e240e8a0757004a820d403160e990060839a41cc61285016181cbc001a077b0673806cc035e01ab001082ab4015601c30074803bc024e012506dc8088c00c2008b8187823c40e2e0039801c8264200c30757041a82ab4024e00ef042a81d140d260769035a81b440da60777001e80224011600c3003081c5c05e20ddb043282cf4172e0bed00b88476a0043075703a281bfc113a02dd047b83a4c066608bb018780e9c007a033b007084bec0e2d000d83bb8062c10aa0c19074c81d140eae0095041a80ac4168a06d3047f8003410820aad0055803a4024e00f903bf816140042051f00f5804941be20db90111403e6012a0aad00778210401f1000d847f830640e8a0777037f80654113a02dd000683a4a0183077700c5821541832074503ab80254106a02b103bc82d140d260769035a81b44116208b50473801cc0182077b0673806cc035e01ab008b82ab4015607e700e1803a401de012700ff807cc023e0123009283a24061e03ef001e82fb4023a017100b4821e423b10125817280b7417fd012383e98477a023f03eb06dc82f8c1f0501178473822d411620757004a820d40eee02b103bc82d140da606ff00ca80b7420da033304c380c2c061e03a702ae80b1c01c20289008b8122c0912077f085681dd2022f0421022d81144140a095304ac838fa018308b503bb8062c10aa0c1903ab820d40e8a00c1008b81dfc0b0a002100be8147a022f074503ab80254155a00ef00638066402270cb5074340306116a08b1060c81d140eee06ff00ca80b7420da000d81998108402920961028f80c3c007a0e8e8005c0024044a021f01188000402be0b4500b1805640eee0695036981adc1bb202b100b08054c0ef2000307c481d140eae0095041a81a4c0d6a0ca1057f82bec02ce077d00068002c1cd20e63094280b0c0e5e00bb03bd8339c03820aa700b781dcc113e016a8005c1ddc0ef20695036981adc1bb20693035a8328415fe0afb000681df418320757041a80ac4168a08b5000581dec19ce01b300e083a440e5e0aa70535805bc0153077301f5836e4009702e305c74002e11da08e9045a822c40eee0779034a81b4c0d6e0dd9034981ad419420aff057d800340efa0c1905a280ac41f12074503ab80254106a07690368802ec0152072f03b980e0405c212c907488073c02de02d301898317c1ef603ef01f6830a4036601b100d6848fc058611d7002581bfc0efe0717025f82a6c05e20ddb0291814c421a2000b06a6400360efa0c1905a280ac41f12074503ab80254106a000d03bd8339c036600c1094281cbc015e00e101388039c0dfe0ac5090e804460ee6010d85358042e113e0a5e8073c21640efa0757015882d1405ba0c6106dc8038e0c5607728060c1df40eae08350458822d411d20e910397802bc01c20271003fc00b4158a121d03b9829ac14bd002d839781df40dfe001d816e8495a001b077d060c82d1405620f8903a281d5c012a0835047f800341cd21285016181cbc003a0aad013882b140ee6089f01f582984082a1227053584872003b08ff03be830640e8a0757004a820d405620b45037f8227405ba0c610199822ec1b720773042a805bc00de01eb04c28146c0efe0343009f84842001b08ff03be830640019) (ReplayFast.packedGroup 2 0x843041d807b4061e0717019e8308a00430c1903a281d5c012a08350070803bc05120021028e806cc061e003d08eb8015e01120e8b03bf400860da60df103bf8031c001f100104be400360e5e074503ab802540d2a06d3035b837640eee000f005d80032001f072f03ab81df4015e083503bb80ac4168a077b06738039c01c206ff013884874158a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x77f03e781614011200c9006181c5c09d601b9028e80d340a9e01af00d58018200430c1903bb83a640eae06ff00ca80b741d260333088681084130e03a700a4815740042) (ReplayFast.packedGroup 0 0x43077503b981fb400420aad007c83a1c01de))))
def a22 : List (Nat × Nat) := [(5,0x34018009904301e40c2059), (6,0x7e03e01b00d1064030016c0b4054826410c08003c81d80e80690308150090016), (7,0x2fc0fe07883bc10007f03b018409e03e), (14,0x7e03b01800b405682a413808c04281f406a02c), (16,0x3f41e20ec07403901b00d706703301900c005b02c015209e04a023811808804282000f207603481840a8050024010407003701a808002c007), (22,0x3f01d80c806002d015209c046021409002c), (28,0x13605b01d808203801b80bc02c007), (37,0xfc07c03701b00d506202d01520a504a02140e8054), (43,0x4d82000fa077035c1900b603f01d809004101c00dc04c016), (48,0x3c81c80cc064030016c0a9053821410007603881980c806102a013409003801a80b402c007), (56,0x7903541980c8062830016c0a9053821410007603881980c806102a013409003801a80b402c007), (63,0x5f01f80ec06a83401900c005a02a413808c04282000fa0740388184090041), (113,0x3f01980c806001f40f207403881840a0048022010406a030), (124,0x30016c08003f81e40ec050026810406e035016808002c007), (133,0x3b01b80d5068033410a04c), (134,0x7603541a00cd04281840ba04c), (136,0xec06a83401900850308174098048), (137,0x9b030016c08003b014009a04101f00e006e0350168080010007), (142,0x9b03f41dc0ed07503901b00d7064030016c0a9053827813809403c81d80a80480180098040016), (143,0x10107e83cc1da0d806b8354128054), (145,0x3001000500268104070035016808002e007), (146,0x12c054829410a07102680f006002d)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 0 0x430e99045c822cc115e081903a281d5c012a0835048c8247c0041
def a23 : List (Nat × Nat) := [(16,0x1fa0f107603a01b00d706a83441900c005b02a413c094044021410007903b01a40c205402400d402c007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2503 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2503 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2503 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2503 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 31, outRef (256+i.val) < 2503 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 287) : outRef (i) < 2503 ∧ newAt (outRef (i)) = (i) := by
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
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 287 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 287 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 287 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 287 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 287 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 287 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 287 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 287 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 287 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 287 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 287 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 287 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 287 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 287 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 287 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 287 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 287 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 287 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 287 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 287 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 287 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 287 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 287 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 287 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 287 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 287 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 287 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 287 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 287 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 287 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 287 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 287 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 287 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 287 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 287 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 287 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 287 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 287 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 287 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 7, newAt (2496+i.val) < 287 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2503) : newAt (i) < 287 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7530
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7530 < 287 := by omega
    have rr := routeEq (i-7530) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 7530+(i-7530) by omega]
    change Replay.Sat f (wantedMask (i-7530))
    rw [ne]
    exact good _
