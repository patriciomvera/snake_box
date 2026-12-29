import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa5424a86ac3571ac0dc06bc7481caa1e50f0877a490a8c54c2bc1561d0ce6c79b3c61e34f147880dd1e1ce7e0de06d03601ae0d606a9cf01a873b2da895c4d425d2db15c4ade46823291808b4457265866832c1950ca130c8d20b705982c08c40ab05482a08ba0a7 else 0x4beae11700b8130ca3a11ce61553aa9d11ac8e14702cad6428342c2160d64c5b42d920c105e58240ca060b00a67533166502e5a44112084b02ad3569168d040a5740aa95a956ad426d9e7c9b04d9a55299086c474a548ee87829861fb9e647e23f61fa8fd0f263f0) else (if page < 3 then 0x66733369db4e3a5e52b86f037a1c30dec6fa3a46b5b5aa9c54c7a5dd2b69302e31730bb85d4cc60f0b34598a1dc661b3081f60f807ab2481e8c90a68531a9754aca4b99d4cf268634199ecdc2b2a36d9b68dbab1e58e9b60dbe6d958e2ee12e098531b2b6d2deb58 else 0x6fe18f9bf4eb775ab7cddfedf878bbc4db5ee7a6d2368de286236d69875b56e796d136a9dfada92f3b4fcb8c5da2e21765a6e5c52eeb4e9a6ce65a7852c1d60cb925592ec9c24e4a72b9b888a48324091fe9dd4c9a578f687b63e420110059aa3fe20035c199e3fc)) else (if page < 6 then (if page < 5 then 0x852427dcfd0a15483a0dfa3510a8353ea9e54e8a66530296549e4f5a7b13e09ef806409934499e4db38213430254dab815c0700e48924a5b7c9116dda4420169256dd36d1fdd50aa7cd3c69cf4cba5fd2c693a6b735d9b2cd886be3739b95dbcf3c75c37d9be8643 else 0x7dbc1fa23151aa8bd44e9eb4eba61d2d5e54bae5d52ea1746bc7a8b544a9f94f4a6152d1e0eb765b92db96e2b865c4bc82022b8c78ec4a16b8f035add456a234f3a74d2cd618ed3586ac4561cb2f59e2ce1674b3984ebb9616f0b557a3afd5d0aed5793af55e1094) else (if page < 7 then 0x9b148f129694d4ac27126029c54e148d915e8b045ba4c25da7ef3ed1f90fbd215436c84a5d287090a4b8e5c47b097e4be65f12ec3b11d865cb2e42a494b4a6724a9319224910487926313d8b6c46630b1258aafa863231318aec5d7d8c1e189cc597d6b17df66c63 else 0x5e8cd1579f37f9a1ae45726b8f997ae517213325c94dc665cb425a32cfa4fab4b5a0ca1263127c5a44a0568731593d4dbd6952835a24c5d69337c9414dae4ff3139b54df66f6ac7560aae557eabb93449ae4d53039334dc14a2a4651ec94a5e125092a4bbe6c7253))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x94750ae7c528ba104f7e83f42a7553a6dd3f2729374f524e341a9e84f4e842e5b729396278125e92ed0668314086ee3775bcf3ce6c63639b88dc2901b461a2921d6b2486a77321c9e54ed19decee9e34f159613b86574a9d812c08602b1a18d52b15d92ed5768bb3 else 0x9ff4ce68a933c99dcff28cf4647ee4c726453ea98f4f9a8a33209f45166558f877c63e2df12fb995bd111e5af2f7a3bd15e954077a450b680af0d7863c99e50f249fc3c9e8493f676bbbc5ddeef49453bc1def290779ca267c8ef5946ca1e7c328ca114f8251f3e3) else (if page < 11 then 0x9c2d0c28f948184d4dd21550ac9b9d096161378a14515e15f3779bb509e8f5352835c1a60cf0829ad504611d4139ac503e8c508f9aed0526b3410a31c2368dd461a39c0aa69f029815cd2605f350a06cd328b902d9a7502e8d346f802c05267501380b4cda03733d else 0x8c451263133ada2551328ed1879d5ceba89744da3bd13a8f14858b5c5aa2d31678b845ce73f1769d1ce922891438a1450229914d9cbce6287f39ca38d10a8e112c89544ae711115886442e20d10a884447623f122a41c2ea1810bc861c2f617f382a17ce1e86545f)) else (if page < 14 then (if page < 13 then 0x6ec3625a40c7f5efaad14709474551fba45e71a2a448ac82afb07d4bcfdc18dbf6d93675ab0ce66703159894c4859b244d21890b484a40d1e88ec430213d08c83a41a9ffcffc7a83d197acbaa5cd2e49708b805bf2dc9638b1848423e45ea2f31788c24ea230b3a9 else 0x698366d0faa02408a03d1a68d23fb25ad2d48024641b80ae45703089840ac663531a159cc7a3ea26838994266f15051b90dac3101868c1c75c3941fd8fb87163f90c5062074009604a0c483881890c2037c1680af04a821410602ea9ed4c62b1133863c0d9eb2e94) else (if page < 15 then 0x9ead1625eb3c397a4f0a8ab450a2dd03a7bd3dd9fa4fce8074029edcd5a625311996ccb261b3419a04c3e6532b393bc9da46723191748b66af2b4956c87a42e34291948c245522990b483a4191ce8d1c2451010988013f49ae8f016b9b865a68da06cf34b1be0def else 0x11a43e9ebcb6c5899a8d1e4ed072d43a219e1ff7482506068dd37ac1fa95c50e11bfb91e25af8d5ee9f9e1c50fe8f39afde249da68c9f8981a53f516aabd9fe53583341a01c85302ad95453bc9e44f0a2c4bc081e2ea4d966d141ba3cd1aa8cd3059844f5e60f45d)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x1028890408aa0472ad860c6ac63329fc478c7243334de93582803292fa4b44a444051c796c90ed87723920b26cc4140c54652c3879599ae0acb0f6f59969f470471313e65610dae17aba2227828c887c35d3d09ed2610c9063b06d57f3e39d7c5e57cac444a72b14 else 0x1c2100e2c08b695323f85202d2899455cf564e8851c469ff6d1f0858cb06568751a500bc41220010408183fc20b022810007603a022010407ee185db2c05db6fe01079c3cc6660c2ab2d49df2efba9e54eaa73538a9bd4cea5952ba93548ea4552100845f93186a6) else (if page < 19 then 0x130bdb1ef90741b425897421cb89d069974abf85fabb04e4f1136b64c8ce46bfb7c101ec38a8e22bda9012006120d789e849e9944563d0d2f49736be39b0b505a927c1d141a610e5442a30b1025973424096d0f082b98380b6204b58530042145aa86719c47c0381 else 0x86cc57a1a006887e1374ddae4d4163a7a0882bf68683441a0240575b85c7809cc87d9aa4cde56b7c1c35a1bc21f114274209484905cc12183713e72b81e97ef04b88700d42cc2a216cc58d7feba23d145857e06d24ebbd6e3d27df3f002d43d4b6043a0ad859c547)) else (if page < 22 then (if page < 21 then 0x4b0a2687c467e2b695611770ff897967955a43a19007ea0c26ac7910b557d6bea16b043ca967896658bcdd9e9651f444255443437ce17cda00aab7a84281c92f4d5572289c9113134ea03136e8898069b2545e6af8c68ef4f647b4142a815ea643e1bb02c9d53166 else 0x302a609bcd2341ad1fb0fda225327193d804c00952b05c53b0d539d3045fb50ec950afb98649ea3d9874dee255d33e2b9d6fa1094754a88cb85775fe3dd971ce726198899a1c20d02a0aa856304c072c40a0d4f7d4cb41b0218a4572b0f8c4e8fa072236104bc053) else (if page < 23 then 0x38441b8c0f2c54ab14c97d11e602f819225d2d44cd8d9d7ca2fb0292566576dcf28c3734e591374549f1d8686a2340833453504014e10cdcba0cc96f088a0c52cb8c9cb365b92df8184b3a5b72da76431e18ef2d765eb2ed90a2150e688c65ecacf4a3260d8ea82b else 0x7b0beda0760f28138a5e31f1e502eb7d5c127b944223f5ecef550fb9fea0b705881ec1413d303e3502c1848c49a955bd90fab03c7cdc659034079687aa5d522fc631797f814ab5082793ec1dad9408104060e70b97c8a7d80ca8ad6c53dade681817b43db4458651))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x894a75648e17a47aa23179c9d927d13f9a3c4ff007b9718c09d802513e4a2e0ea633a58d390272070c1693e466971db60d27e66432ca4219d00a130a4b0d1689b879b15399ec1a92a7b07d2e933855b429a24e6e210a0b4586282616623bc59a5572aa3d8d21cf80 else 0x8664178a866f539cc10a0e254a8c59cc4f0644f22712fa4e6e287cf3e68032dd74a14db6654a9610db941dd622d1878b4d3c08da0ecae65b6c72696140e06e41b1082926cfac42a82983290caf5744c22f8d48a7d8b72d8c0b2dbd58b8b0d066f3d0d9c525e9c1c8) else (if page < 27 then 0x7ec1341c609b4cf828d32a3877564021f2c68c60e8920cb006a58c434c4665114aa29647004fd535432c5bb0398274448196513185bbb81900d91152bfc3f320230da4d060b2bd776238c5361b05e53c85676bbd853901c5528f34ef8bd8d54b9d65bca817db046 else 0xb29dbc6e156d0b075622dad5deadc09e41f405115795b1cce69e353bbc9c74b290819464a1843f594388c5422eb6e733285ee8f069eab10d12aaa59205f0fd666d999af840e60726ae815c0ea7bd3c23e617c423f2e999861bef4b26081ad8c4f8514b41f44f732b)) else (if page < 30 then (if page < 29 then 0xb5c573ec2b6adb785bdac4f6c3b7fd812aeb660b5b5a2ad63633af75832c7770bb2758f2aed5fbb6f594ad3f659b34db52ccb6b3b42dadedc5635b70d5b2df76f8b055b62b6b658ae5d732bed557ad95a4ed775fcb745af2d7b696b7e5c26dd56f4b72d75ab5570c else 0xc16dcc6ec3815bc1df12e4f73dc1de0cb0b982fbf45fceecd765c52dcb6f35774ba55d12f33856c3a61dae497bcb97624ef45750bb5e13afe9830c30dd1af2b87fc405f6b1418a7bb1df6efa9786c03dd82ed5775ba7df2ef99870bb9dd4ac5b634b17593ed59663) else (if page < 31 then 0xc2d622f04d862c1a5e770197c9bcfe236edb7a7bc75e3ef7f7debfc616f0b17d1b935ea6ebd791c00de36ff37f5c13de7b01f77abc05ecb0db73cbb8601af0f7f1c1ae1faee588ac26dde701b818bd8df9312d894c0e5ebef297a6c32dce6fd77d0bdbe0eae8b749 else 0xc575e4b0f1751c42623300b84cc22623f087867c53611f0c97dcc475c8eff97eabe561170bb7e5c3cdffb0f57e9c25e15ef037b6c2cdfbf015866)))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x68144678b91803289e0000164a07304a17605c0112c2284705505011e08c0e8201364fc418d102a0241d86d00e7fc72016084384848483aa290a29430b40bc8789f0f837095a141200181c80c0364e09e90c24609143803 else (if page < 2 then 0x2f82349c86c2ca764c30c842a1488884e5502712a077c76238b30fb2d20ba4d0709c04142e8e7080084228273a017858142020404130790c8540e20802103c00c01900a5005b88b1681d06084732a2c83d0ee2be0f429857 else 0x1864407f0ef1403682a0931b62241c073282478ed8442142584235d1b00a87585930e32c43907226048050ea12203c041d701d5885e0f376e0780f86217c650208711aa4f86484b04a1d85d01a0744106f9961103101417d)) else (if page < 4 then 0x520cd1d0310d62cca616b40a3380e11812a3342b1440fa48066036252208938352ba5541606a2e018c3416e2c05508308a3490c03a94826e17cbfe030b65dc260f81d83c4a49160fe5385b0300780c8d58d20562504b82d else (if page < 5 then 0x13c29c7415e2da85c378602b24389812a08c198680d617a2042695206e2686283e0f0364a98d7092570748f60aa298088d31c41c833865478518a52534143f08107b2424642780d3503e53b9b222a2607a14d1ba16034885 else 0x218638c616a52c8690b0b840cc400145663c218d40fc6a4308fa)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa9ca084c710a1c12b595bb1d03f7f319f8c8091a980e561aa9fe813016516021554cc4284aa5852f503a20a051190704753a9a8a3a5b4f26e18081ba84449d0f8289f53000c69038 else 0x65d0dde0f88114b12738229b24a5a46920689cd4c407c7db9202e18ccca30577125283386b178cb4b6984d5102203c63eb9209d87c2c869d25ad1460d24618244ccc2b0a286d2263) else (if page < 3 then 0xa9a4e5e9919a24795326b269e4b7d11aa65da9d4ea753a98b6a7539f47aa616a9d4ea6bb084fea67213caaa70660ab9e6c25c54d3e0b159b8fd53263716c8352d4a00ad12baa5c54 else 0xa9af6a7123650214d0a9c82a7054c54d9c525e112a6cf54a82433d320d6a61da9c6c355342d4e060e5baea4cab924c11f448e31049311ebd9e4ed530e91a78a8d4252825fd4c923b)) else (if page < 6 then (if page < 5 then 0x132380a39a9d4cfa066bd4ea753a9d4ea735a9d4ea63006cd1d63674d4ea75301d4e1eeea9acaa62ea9d4e1cf4a9b320e2f51d4ceabe08cda9a04a62bc325352374cc86a5444b553 else 0x6ad4d007fa9d4ea7536954ea753a9d4ea6e3a9b8277537c54cd753a99b4f753a9d4ea6df21cf1cf22a9d4e6f53a9d4dccde92cb2a656a9b2a08f9a74559ad8a9c582af00a171664e) else (if page < 7 then 0xa9d4ea753a9d4ea753a9d4ea753a9c22a753a9d4ea75362d4e850ba9d4ea6dba9d4ea753a9d4ea753a9d4ea753a9a108e92a9d4ea753a354ea753a9d4ea749539e6a753a9d4ea753 else 0xf54ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea75358d4cf5534e54c2f53a9d4ea65fa9d4ea753a9d4ea753a9d4ea655a9d4ea753))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa9d4ea717a9bf6a753a9d4ea753a9d4ea753a9d4ea753a3d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea7539d54cee0ca9d4ea753a9d4ea753a9c4ea753a9d4def53a9d4ea753 else 0xa9d4ea753a9d4ea75384d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea6718a54ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 11 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea673a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea75300d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753)) else (if page < 14 then (if page < 13 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4d5953a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 15 then 0xa9d4ea753a9d4ea7534bd4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea6daa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 19 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a99a6a753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea667a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753)) else (if page < 22 then (if page < 21 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9a6aa753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 23 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xa9d4ea75337d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea7536a54ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 27 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753)) else (if page < 30 then (if page < 29 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 31 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753)))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4b4253da0ad03680b65806c01e00c005a02a0120032580ac01e00c005a02a0120032580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120033680b4056025b4056025006eb01d80b4057ac05e02d015f602f01680ae521199401a007003001480980480089402a00d003001480980480089402a00d003801800a404c0089402a00d003801800a4048008a901c80a404bc80a404e025af05380bc04fc80dc052027a701b80a404f4e02f014809f380bc052027bc052027003ee02f014809f901a80a404b4a03501280169405a025002ea02d012801694052025002e5014809400ba80a404a005ca02d0148096d014809400ba80b4052025f205901c80663009801c008003201600a00223009802c00e004001900b00223009802c00e004001900a0022640b203900ccc81640420199901c80840333205900c80566407201900acc80840320159900c805c02b0806402e015b205700c805eb80dc02e0079700c805c00f5c032017003ee01900b801f700f806402f3209500c8056540aa015002ca80d402a005aa03500a8016a80d40320159500c805400b54032015002ea01900a8016a8074032015e806402a005,0xddb0dc50d960d320cce0c6a0c060ba20b740b470b190aeb0abe0aa80a4409e0097c091808e908bc088d08600831080207d407a7077a074d071e06ef06c2069306650638060a05dd05b00582051e04ba0456042703f803c9039a036b033c030d02e002b202840255022701fa01cd019e016f0140011200e400b50087005a002c0000) else (0x4101f80ec05f820bd02080f6040fa04101ede81f408203dfa04101e8076f408203d016fd02080f405b0407a02d00ede810407a035fa04101e80d6080f406a02dfa03d01d80b6080f407602dc105c81040730207902080e6e40f2039014dc80e4052019f20390148066e40f204101cdc8104072019f204101c8066e4082039014f902080e40530407202900cdc80e406a029f203901a80a7901a80a40337204101c80d7c81040720358203901a8066080e406a029f203901b8066e4072037014f901c80dc053c80dc052019b902080e406fe408203901bc101c80dc03304072037014f901c80dc06bc80dc06a0298203901b80d66e129f207701c80dfb80fc06e017ee03f01b809fb80dc066017ee03901b805e6a1298203d01c80d6680b403a00f00700350120053a80e406a0159784a65c0ae01f00c005e02a013003a5c0ae03700f806002f013003abc0de03f017ef01f80bc01f5e03f017809ff017809c01f5e02f015803f780bc05600ffc05e02b007ef01780ac04f780ac04e00f,0xbe70bb90b8a0b5b0b2c0afe0acf0aa10a730a440a1609e809ba098c095d092e08ff08d008a208730844081607e707b9078b075c072e070106d206a406760648061a05eb05bd059005610533050504d704a9047c044e0438040a03dc03ae03800352033c030e02aa027c02660202019e016f0141011200e500b60088005b002d0000)) else (if page < 3 then (0xde04f025811ef813c096047a685269a141a684b69a129a601b00b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c026812808800ca603300d805c028013408800cba04d02280375813c09a04bb604f026812e92141a484be9212da484a692119a401a00b00500248118088008a403200d00500248118088008a403200d0058028012408c008a403200d00580280124088008b2057024811eb813c08e007ce057027811f1c09e049023cf024811c00f9c09e049023d7027812408f8a04d0228016a813408a005aa04902280171409a049022cd024811400b5409a049022d0426b41097d0425b41094d0423340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418208102080870410204101ce081040720218102080e40438204101e80870408203d01cc0810407a0398203d01c80870408203f010c101f80e40430407e03d01cc081fc08203ffe03f01b80bff810407e02f8203f017807ff810407e0378203f01b80bff810407e03b,0xd300d020cd40cbe0ca80c920c7c0c180bb40b500aec0a880a5a0a2c09fe09e809d209bc09a60990092c08c80864080007d207a407760747071906eb06bd068e06600632060305d505a70591057b0565054f053904d50471040d03a90345031602e702b80289025a022b01fc01ce019f01710143011400e600b8008a005c002e0000) else (0x37c0c205f027e102f813c03ffc0c205f027ef81840be057fe06102f815f0817c0ae04ffe06102f816f0817c0b604fe106e81840bb0207d0308177740fa05d026ee81f40ba055dd02e815409bf40ba055026ee81f40c205dfa06102e8077740c205d026e102e813403bf40c205d026ee81840ba055c205d02a8137e81740b604dfa06102e816f081740b604dd903c8164033b206102c812708164092019f205902a8066c8154092019c205902a8067081640aa049b20570248067081640ae019c205902b8126c815c0aa049c205902b8156ae149ab84a70817c0b2057ab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ee057023805fb815c0a6017aa8507081740b2055aa03500e805c02c0154088014d503a815402bd40b205500af502a814c02b4f0a4d3c25f4f094d380dc05e028013c09404600753819c05e028013c09404600753819c06e02f014009e04a0076781bc09e00fde05f027803f3c0de04f023ef027811c01fbc09e04b007ef02f813c0979e04f025811e7812c08e00f,0xc7a0c4b0c1d0bef0bc00b920b640b360b080ad90aaa0a7b0a4c0a1d09ef09c0099209630935090708d808aa087c084e082007f107c2079407660738070a06dc06ae06800652062405f605e005ca059c053804d404700442041403fe03d0036c033d030f02e102cb02b5029f023b01d701730144011600e700b9008b005d002e0000))) else (if page < 6 then (if page < 5 then (0x1f20f503c81d6040fa07903afd03a81940abea07d03c81d7e81e40ea035fa07903a8157e81e40ea065b88586e2155b88536e2149b88506e212fb884b6e2129b88466e008003881b80d806802800c2e00f003881b80d806802800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3c4102071036f883bc0e206ffe06f02780bf7819c09e02fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067027f883b40e206ded036813405bda07d03680b7b40fa06d026fd036813405bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bc40da065026f481e40e2069b0855ec214db08526c2141b084bec212db084a6c2119b002000c205e02e01600a0020b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020810308164043840ba059010e102f81740b3c20df030817f7c0fe05f02bef817c0ae04ffe05f02b813ff81840be01f,0xbe10bb20b830b550b260af80aca0a9c0a860a700a5a0a440a2e0a180a0209ec09d60972090e08aa0846081707e807ba078c075d072e070006d106a306750647061805e905ba058b055d052e050004d104a3047504470418040203ec03d603c003aa0394037e0368030402a0023c01d801740145011700e900ba008b005c002e0000) else (0x4081fc0fa0618103f81f40e30207f03e81e6fe17dbf85c6fe161bf8526fe141bf84b6fe129bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03efe07b03b80fefa171be8586fa14dbe8526fa12dbe84a6f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3e81d40ba03dfa07503680f7f410207d02efe82040fa06dfa07b03a80f7e81ec0ea05d8103f81f40f7f607d03d80efe81ec0e605bfe07d03d80eef2171bc8586f2149bc8506f2129bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c8164073f208103c80e7e40f207501cfc81e40ee0398103c81dc073f207903b81d7c81dc0ea059f907b81e40ef0207f03c81dfdc0fe07701bfb81e40ee057f207702b80dfc81dc0ce037fe07903b80dff81e40ee057f207703980dff81e40ee073,0xd0b0cdc0cad0c7e0c680c520c3c0c260c100bfa0be40b800b1c0ab80a5409f009c209ac09960980096a0954093e08da0876081207ae074a071c06ee06bf069006620634060505d605a8057a0564054e05380522050c04a8044403e0037c031802e902ba028b025c022d01fe01d001a101720143011400e600b8008a005c002e0000)) else (if page < 7 then (0x1e60b705a82cfb817c0b005782a814c08ebe05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbbc15e0a7017f782fc15e0a7bf05882bc05f620af05380bfb01780b005682a814808cbc05802b41540a404600b3b01600ad055029011802cec05e02c015a0aa04600b3b417a0ad016f682f415a0a5e805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028e905c82a4113d20a905280a7a41520a5044f482e41520a5e9054829c053d20a90538227a41520a7052dc82a414e0a5b7057829c04fce0b7054829f9c15e0a9053db82bc1520a7e505a82b414b6a0a90528096b41520a5012f282b41520a5b505682a414bb00b8050026412c09400c6c02e013209604a0220031b00b8050026412808800c50826412e095d705b826412faa0b504a80575413209500ada826412a015d505a826412b0104081840830104081c40830207103081060208103c8106040f2061020c081e40e20418103c81c40c30104081f40830207d0308106040fa071020c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0fa041,0xe0d0dde0d880d320cdc0c860c570c280bf90bca0b740b1e0ac80a720a430a1409be0968091208bc088d085e082f080007d107a207730744071506e606b706880659062a05fb05cc059d054704f1049b046c043d040e03df03b003810351032102f202c2029302640235020501d601a701780149011a00eb00bc008d005e002f0000) else (0xff06082fc07ffe0c105f82bf0417e0b701fff830417e0b7c105f82dc15ffa0bd05680f7f417a0b501ede82d415a03dfd05e82d415bfa0c105e80f70417a0ad01efe830417a0adc105e82d407bfa0c105e82d70417a0b5056fc82e4132039f905c82a4073720a904c80e7e41720a904cfc8304172039c105c8264073f20c105c8267e41820b9054e082e4152099f905c82d4073f20b905a8266e416a0a901cfc82e416a0a9b905a82a4133f20c105c82d7e41720b701cfc82e416e099b905b82a4073f20b905b82a7041720b701cfc83041720b7c105c82dc133f20b905b82d6e416e0b504cdc82dc16a0a9c105c82dc16bf20f705c82df0417e0b905bfb02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0b7053825fdc17e0b704bfb82dc166097f705b82cc14f6e0b3053825fe41ea0b905afa02f01700b50590290069e80bc05c02d416409401a7a02e016a0b20520250069ea0b50528257d41720b5052dc82d414a095f505a82cc12bea0b50598297d417a0b5059de82d4166095,0xcf80cc90c9a0c6b0c3c0c0d0bde0baf0b800b510b220af30ac40a950a660a370a0809d909aa097b094c091d08ee08bf089008610832080307d407a507760747071806e906ba068b065c062d05fe05cf05a005710542051304bd0467041103bb03650336030702d802a9027a024b01f5019f0149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3841b20d704cfc83841b20d7e106c835c193b20d706a8267e41b20d706aec835c1aa0c9e106c835c1abc20df06c835fd81bc0d806b834818c056f606c035c1a40c604b015bd81bc0d806b831812c056f706f835c12fbe0d7063825fdc1be0d7063fb835c1a6097f706f835c1a7be0d7069831fdc1b20d7063f083741b20d5f406e03601aa0d204a0153d01b00d50690310128054f406e03601aa0c404a0153d41ba0d5062ee83641aa095f506a834c12bea0dd06a834fcc1ae0d5069ff83bc1be0cfde068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bbc1be0cf063ee034019a0ca0620230099d80d0066832818808c02676837419a04ded066831409bd00d8068032418c0c40447403601a00c90630220091d00d80680324188088024748364192089e90648314093d20c90628227a41b20c9062f4832418e089e906c832418fd20c906383179c1ae0c7023f3833c18e047e7067832418fae0cf064831f5419a0c5022f283541920c5cd064831408b0006082f81780b80580282000c105f02f01600a00204001820be05c02c01400408003041780b80580280081820b905081070417e0a1020e082fc17a0a1c005f82e816c0ae04f00fbf81800bf05d02d813c03efe06002fc1740ae04f00fbf817e0ba05b02b813c03e,0xf1e0eef0ec00e910e620e330e040dd50da60d500cfa0ca40c750c460c170be80bb90b8a0b5b0b2c0ad60a800a2a09fb09cc099d096e093f091008ba0864080e07df07890733070406d5067f062905d305a405750546051704e804b9048a045b042c03fd03ce039f0370034102ea0293023c01e501b601870158010200ac00560000) else (0x7e83c41da0cdf1076839415bfa0f10768397f41da0eb056f883b41d60adf107683ac19bfa0f107683ae020f907883a7e01e00e90730390150068f10748324153f20f107482a7e41e20e9064f883a41ca0a9f10748394193f20f10748397c41d20e7054f883a41ce0c9f907883a41cf0007083781b80d80680283841bc0dc06c03401400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a0030708364142061e106f83741430107f83841bfc00df06d035819c09e02f7f03801be0da06702780bdfe0df067817f7c1ae0cf02fff83841be05fff070837c19fc20df06b817ffc1c20df06bf0837c1ae0cffc07003741b40cc04e0173f01ba0da06a033013805cfd06e83340bbfa0dd06a8177741aa0cd02efe83841ba0cde106e83540bbfa0e106e8357841ba0d5066fc03641ac0d406402600b1f20d904c81676419209902cfc8364192059f906c8324133c20d904c8167e41c20d902cfc83841b2099e106c83240b3c20d90648267e41c20d9064fc83641aa059f906c8354133b20d50648267e41b20d5064f083641aa099f907083641abc20d906a8327e41b20d704cfc83641ae0c9,0xd730d440d150ce60cb70c880c590c2a0bfa0ba40b750b460b170ae80ab90a8a0a5b0a2c09fd09a6095008f908a2084b081c07ed07bd0767071106e206b306840655062605f705c80572051c04ed04be048f04600431040203d3037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x7c83dc1e60b7f907b83cc1affe0f907b83ce020fd07c83d7f01ea0f20720350168074fd07a835416bf20f505a81d7e41ea0d503afc83d41aa0b5f907a83941abfa0f907a81d7f41f20f505afe83e41ea0d5fd07c83d41cbfa0f507981d7f41ea0f305afc83d41e60b5f907a83cc1abfa0f907a83ce000f107703b01d00d00584001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41d20b1038c041e20e9058c041e20e9068c041e20ed038c041e20ed068f883b41d20b1f107683a41a30107883b41d30107883bc0e30107883bc1630107883bc1a3e20ef07482c7c41de0e9068c041e20ef074f883bc1da0718083c41de0edf107783b41d30107f83c41dffe0ef05781bffc1de0eb057f883bc15e06ff1077833c0dfe20ef06782bffc1e20ef037ff83c41de0afff07883bc19fe20ef07382bffc1e20ef073f883bc1d606ff107783ac15fe20ef075833ffc1e20ef075c041fa0f1076fe03c01da0ea07203300d9fa0ed05681b7f41da0e5056f883b415a06df107683340dbe20ed06682b7f41e20ed036fe83c41da0ad,0xcbb0c8c0c5d0c2e0bfe0ba80b790b4a0b1b0aec0abd0a8e0a5f0a300a0109d209a309740945091608bf0868081107ba078b075b072b06fb06cb069c066d063d060d05dd05ad057e054f051f04f004c0049104610432040303d403a503760347031802e902ba028b025c022d01fe01cf019f0149011a00eb00bc008d005e002f0000) else (0x2020f90788206020f90788386020fd0788206020fd0788306020fd0788386020fd07c8386020fd07c83c6020ff0708206020ff0708306020ff0788306020ff0788386020ff07c8386020ff07c83c6020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83d81dc0de05f01fbfc1be0bf03fff83bc1be07fff077837c17ffe0f707781fffc1ee0ef05fff83ec1de0bf8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0f4076037017807cfd06e82f40fbfa0ed05e81f7f41da0dd05efe83d41ba0bdfd07a83b41bb0107e83b417b0107e83d41dbfa0fb07a8377f41f60f5076ff83ec1e607bfd07d83ac0f7fa0fb07981ee000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41d20b903cfc83a41b2079f907b83a40f30107f83e41efee0d705b81dffc1ee0d703bfb83cc16e077ff07b83cc0eff20f705b81dfe41ee0d703bfc83dc1ae0b7f907b839c1affe0f907b82dffc1f20f706bff83e41ee0e7,0xe2a0dfa0dca0d9a0d6a0d3a0d0a0cda0caa0c7a0c4a0c1a0bea0bba0b8a0b5a0b2a0ad30a7c0a2509ce099f09700941091208e308b4085d080607af0758072906fa06cb069c066d063d060d05de05af05800551052204cb0474041d03c60370031902c2029302640235020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0xce045813b3011604cc804581222c0878008b0205b022c06d6808b01a57022c05d5808b01654022c0514608b8b011cc022c0312608b8b009fd83e41c207b03c8187e41e20e103c81c40c3f20f106f81e40e205ff9078833c0f2071027fc83c419a0790388137e41c20cd03c818409be20cf06681c409e04df907883240f2071024fc83c418e079038811fe41c20c703c818408ff20f106081e40e2041f907083040f2061020fa83841820750308107fc1e20b903f81c4073de0cd05681bc09a02de106682b40c204d016ec833415a05902680b73c19a0ad027813405b9a0c7056813408e02dcd06082b409a041016e682fc15a04d01f80b7e41e20a903c81c4053f20e105481e40c2029f906482a40f2049014fc830415207902080a7e417a0a903c80f4053f20ad05481e405a029f105682a40e202d014f8833414e071026809f841820a7030810404ff20e104c81e40c2019e106982640c205300cf083341320610268067841920990308124033c20c704c818408e019e106282640c204500cfc83041320790208067e417a09903c80f40339a0ad04c813405a019f905482640f202900cfc838412a079030805784192095030812402b0107f03f01e00e00600202020fe07c03c01c00c00404041f80f807803801800808083c41c20818083c41c20c18083e41c20818083e41c20c1,0xf7c0f5a0f380f160f010edf0ebd0e9b0e790e570e350e200e0b0de90dd40dbf0d760d2d0ce40c9b0c520c090bc00b770b2e0ae50a9c0a530a0a09c10978092f08e6089d0854080b07c20779073006e7069e0655060c05c3057a053104e8049f0456040d03c4037b033202e902a00257020e01c5016e011700c00090006000300000) else (0x5102781268813c09be80ec057c4082031e2031014c101880a7880c405b0406202dc405a029e2031017c101880bf101780a7101780b708104043840420198202100ce101080760808403b080740338404201f8202100fc201f00cdf01f807ff00f803ff00f805f440a362031a1010d1018d1010e2021a2009c401308026880361006e200f8401fe00d9e02f007cf007801ef007801e680b401b3401a005b401a00589004c7013801e3803c00f7007801e2809400b1402a0059402a0058a00d002ca009002d4012005e005e046efbf45e7fe04581fbf011607cf804581e3c0116070e0045818358116056,0x74b072a070906e906c806a70686066506440624060305e205c205a205810560053f051e04fd04dd04bc049b047b045a043a041a040503f003db03c703b303a0038c037903660352033f032c0319030802e702c602a6028502640244022f020e01ed01ce01ad018c016c014b012b010c00fc00e400cc00aa00880066004400220000)) else (if page < 15 then (0xe9073831fbc1d20e7f50728297d41ca0c5ed0728297b41ca0c5f50768397b41d20e5eb073f883841a3e20d1064f08344193e20d1066f0834419be20d1067f0834419fa20cf064f88304163e20b1054e082c4153e20b1056e082c415b620ad054f882c415f820b1057d882bc153620af056f08304143c20a104ce08284133b608bbb045cf822e74117a20b1d1050d8828744113620898b005e5822eac1171e08b8d045e482a411392099044d48264113160878b042f703a81cf5812c057e6073eb035f28197d816c097ec0be05bbe05b025f1030814708144093c40a204dc2051026d102681278814409f840a204f,0x770074e072c070a06e806c606a406820660064b0629060705e505c305a1057f055d053b051904f704d504b30491046f044d042b040903e703c503a30381036c03570342032d0318030302ee02d902c402af029a02850270025b0239021701f501e001cb01aa01890174015f014a0129010800e700c600a500840063004200210000) else (0x33019006c03401700b0050026812408800c0044001fe0f9074035c1920b803c4001c20de06803241400990305f01f808003e81e40d806102a80f2f00fd07a82d410007903401600716007002000fa06102c01340417c07e02000fa07402e013408202db0038010006102f01700b1fa0f406c035419a0c904a0152000f907b03601aa0c105a81e2000ff07c83a01ae0b804c81e252050018008001c00c0046b0218108056ae043021005de008604201c33810c084027700218108060f107282e016a0a904400a2f00f804001e40d005802b810406f0007c83a01aa0c905c02d40f14c06601f40e205c028013408800cd404302100a9fa0f807a03c01d80e006e030017808003e7e83c41c20d806a82800c1800860420103a01700b505682a4110028fd07c83c41b00c905c02d40f1fa0f907a03c41b00c905c01e3401600a00458222e20e004001840b80580280083f41c20d806803040c005dfe07802000fe07603881b80d005e02800f8061d00d806a83341920880245c02d415a0a90530220051fa0f106082f01700a00207c838417009904b0220031720a904c80d80696c08604200db2010c0840246c035c16e0b504c8250110018ff07883b01d00d005801c3f41e20ee07403401600709402a00d003801a80c0052005d805b82801320940440063601ae0b70548280132018d806a82dc16a0a004c82580317004001f40e206e034014009a030b803c010007f03881a009e030b803c010007d03881a009a030fd05802b41540a404600b35813c09804b824810c05700cde01f008003e81e40d005801a80a6c00e004001e40c205e0280067cc1a60b3fb07982cfd41e60d3f707a83cfec1de0ebef07683af9c18e0a7f7073829fdc1ce0c7ef073829fdc1de0e7,0x140e1377131312af123e11cd116910f810a1103e0fda0f760f1f0ef00ec10e920e630e340dde0d6d0d090c980c690bdf0b890b5a0b040aa10a3e0a02099e094808b1085b080507af0759071d06ee06bf065c060605b0054c04f604a0043d03cc0368030402ae024b01da017601540132011000ee00cc00aa00880066004400220000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0xa48140060020007003001141028013c06002f01000300114102800c004000e0060023fc1ec0b805b829812c03f01b5f01f808003e81d00c204d01e00b6000fc06082e01680b0056028013804001e4001fe0f1076033c160070d705f02e016e0b205300da800c004001fc0820380178083c41920b805482980512e05701fc0dc04101800bc04c00e9602b00fa04d01e00c005a024a0030010007f02080f005e0208003fc1f20f407403601700b7bf03f810007f03d01d80bc02f8c035416a09804a816007002000c8022800c004001040700350168083fc1e20c105b82640817807c02000fa079034016006a019fd07a02e016a0ad0548250069cc0ae054029c14408601780a6500a803881240700290125c41f808003e81d00d806102680f3fc1f20e807083601700b703c4001fe0f907403601700b703c5f01f808003e81d00b804d01e00b6000ff07883a01a00af0385041c00df04001fc0c205c02800839816c0a8053828810c037014ec01e00c005a02c81580a803a00f00700300120057d01f80f6072035016807401e00e00480157007802000e206c03401400837e07f030417e0af04001fc0ec06e02f50018008003e81040700350180083fc1e20e807082c015e070bc03e00fa07903b01a00b0038ee06f033c1940c602750018008003e810407002d0104001c20de06e03600c1f20f107603841520708c038414205801c0064028008f107083781b00c10305e01f008003f81e40d005702480e3d01b00d506202500fa05d026d2019006802c015409a0490047e03801ba0da06a02700fa0558003f41f40ec06e02d40f91804c01840ae03801b8064011fe0fd07c83a01ae0d503c4001fa0f907b03a016a0a903c5c01e008003881ac0d00500185c01e007f03881b00d00500187c835c1700a004c8220030017fe07d03d81980c804201100780380120057203501980c805a02100e804401e00e0048015fe0f107703a01c20b003850018008002080f8078038ff07883841b00d705001830417e0a204302100f207702bfe830414408604201e40b2019fd07083601aa0d00608183fc1fa0f907b03a01b00d503c6a82e014009904b02200317807f83dc1ae08003c81a00b0038,0x192418cd1869181217af173e16b3165c160615a2155914e81484142013bc135812da1276122d11bc115910f6109f102e0fcb0f670ef60e9f0e2e0dcb0d270c9d0c390bbb0b4a0af40a900a4709e30999095008ec08a3083207cf076b070806b1064d05f70593052f04cb046803df034902f3029c024601e30180012a00c700710000) else (0xa603f41c20dd036014009a04400657021810804f007c001fe0fa07c83b817c0b703f7e83b016a0b005682a411802c8003fc1820bc05c02dc1600a0a603300d805c028013408802d8c02600b005702080dc0320089402a00d004101b80bc052008fc04302100f9fc08604201faa414e084013cc825c108017f505a81e40eb0106082040f3e20e9034cc82240911c05a02700e805c01e00e004801e00a0034ac0b403a00f007002400a92816807401e00e00480154905d01e807c03c01d80c80554904e017007802000e80500190805002200c004802000a0038018008002dc40a0030010003801800896814006002000700300116102800c004000e00600229a050018008001c00c0044640a00300100038018008be81400600200070030011710420110048014006002000b490420110048014006002000b2d0420110048014006002000b290420110048014006002000b610420110048014006002000b4d0420110048014006002000b410420110048014006002000b0c88120d00287c03b705f00fbb61c582f017003c01c45c21983600b12688ba0e803462408e046022001c00c0045e62de82880456f0b4e09e00f5a62be8270039648afa09800c64c31182e8075bb8d8a0da02d6c706d016b771b1f631a7f621a774f19df4e19d71117ee75130e61126e040f878a1b1ec433bce86275a010c08400300127584001017007801fc0e2068028010405f60070037c0c205c02c014009e020,0x10c4105310170fb30f500eec0e880e240dc00d910d620d330d040cd50ca50c830c610bd70b800b290ac50a6109d70980092908d2087b082407cd0769070506a1063d05d90575051104df04ae0463043103ff03a703750343031102df02ad027b0256023e0226020e01f601de01c601ae0196017e01670150013900fa00d500710000)) else (if page < 19 then (0x4601c20a104c015c07001900a0022000f907083701a00990304001c20d806a83341400608003c41dc0ec07401c3c015808003e81c40d005002080b404800cb801fc0e206c0340140082030017df81fc08003f81e80dc05701f4b815c06e01f00c005e029003c001fa0f907603701820b503e4a410c05702300bc052019003df81fc07f03e81d80dc05e01f7e83e41820b805682800810006082dc16a0ad0500102000f9074036017007f03b815e580bd05281f409a0300168092000fd07c83cc1d00d806b81e34f836809e04d025fd03b81d80eb06502aa580ac03881340780300168092000c105c02dc15e0a00204001c20d806b833c1400609402a00d003801800b4052008002d3819c06e02f014009e027003df01f808003f81f40d805c01d80b6500a803400d405a02900cfa02f016e0b505202500694c06601c40b8050026811005b2c05601f40d8030016809003b5606b01d80bc05802b813c0320078c02600b005701c007c032008ae05401fc0dc06801c00dc06002f01480380114e06701fc0bc050027811805fd80bc05802b411602ce106f81fc0bf7e07f03bc10007f03b017806e02fbf03f810007f03b017809e037017e803341940c404601f40ba0550265e01f007d03c81d80e206802c0156f00f804001f40f206802a80dc0337807c02000f206802b80dc033820b901b00d00316a0a50430210052025bc05802b415408c01600a404a005e406a033010805a029012808802400a0035e01f008003c81d80d005801ade01f00b904001f40f207603400d6f00f804001f40f206802a80a40331804c01600ae01f00c80500117807c02000fe07903a01a00ae055a6037419807d036014009a044016df01f808003f81f40d805b02a80f2f80fc06082f415a08003e81d00d805cb7857d04f02700420199402a00d003001680a404c005bc03e010007f03c81a00ae03800cdc410804401a80a402800c0040016f00f804001fc0f206802c015c0710006082f016e0b00500102900c804d02100d004a0220090034014006bc03e010007f03c81a00b003700cc001fa0f9074035417009903c50018008002080f006e0300105381fe0e106f81b80bc050027811801d4c08003f41c20d806802800d8060028013408800c,0x199f192e18d71880183617ac173b16d71673160f15ab154714f1149a143613d2136e132f12e61282122b11d4116310ff108e10370fe10f7d0f190ea80e440dad0d490d000cd10c600bef0b7f0b0e0a9d0a3909fd09b4094408bb085707e60775071106a0062f05be054004f40490041f03ae033d02e6025c01eb0187012300a50000) else (0x4001f20f607a03601520788003fc1f40f606f02bc0fd0007c83d01e60d705c02640f11804c01600700350100064010005f907a03c41c20d806482e00f1c20c904c825011005701b805ede15f413c09c0308087341920c50430152f00f804001fc0f206702c00e0053ec0de06b835418c09602b7e83c41dc0c905481c2500f107483240700300148098011e20d806483101520880244d016807902a80f00700350120016680b403a015407803801a809000b61028013405a0290100038011ac0b6053827812e09202b80dec00e003f81f40c205c02c015c0a12e05701ac07c030017809801d4003e818408203e01e00e0061fe0f9078835c1920b803c5801c008003081600ae04f01050018007f03881040700370180082800c003e810406e0300178080033fe0f1070836019e0a00304001fa0f9074036016a0a903c4001f20f606c035416e0b503c50409e04901800bc04000c0045040e204f01800bc04000c004500180079030810407c0380184001f20f107283401600ad0385e01f008003f81f40f205802b8154053a20b805a027013209604200d40300058003c41d60d005802bc15a070f907083041780b80580102000fd07d03b01aa0bc03e7983701b00d506202500a94806401a00b00500248094010005fd07883041700ad0500103f41e20e807082c015a0708003e41e60e806c035c1aa078b404201d008803c01c00d4048014006002000b1804c01e40b00370100064010007e006402000d006102c015c0a004f02480800112805b82bc14e06801c00c00520088003fc1f20ee070835c17c07e80030417c0b505802800817e07f02000fe076037016c07d4e08401b809e000ff07b03b81bc0c105b81fa000ff06082dc1520a00207e02b00fa07a03a01b00b803c0168090043fc0f003f81f40ec071034017809e03e0187c83841bc0d00608280132060e106782c013208e0460223a01820b80548290110028f106482e01520a404400a2900c803401600a004900a8016900c803401600ae050024801efc17c07f03f010007f03e81cc0dc06c01f00f25c12c05702b00dc06c01f00f006002f01680aa500a803400d40600290130022500a803400dc06a02f0148022a4112018,0x192b18d4187d181917a8174516e21696165a15e91593154a14d91483141213a1133d12da1269120511a1114b10e7107610050faf0f4b0ee70e830e1f0dbb0d570cd90c5c0bf80ba20b4b0af50a840a2e09d8097408dd086c07d50764070006a90645061605b2055b04d1044703e4038e033802e2027e021a018200ea008600220000))) else (if page < 22 then (if page < 21 then (0x3f81e008003f81d80e206802f0140082030017de02b41540a404302100e206d01653819c06e02f015c09e0490077f030010007f03b01b80bc04101f00e0060020b0038010006102f0124040019d806a82d41520a004c8063b01780ad0550290059fe0f907b03c41b00c905c01e30417a0ad04302100f97807c01fc0f206802a80d4033820b905a82181080369a02d00fa07401c00d405a02900a5f81fc08003f81f40dc066032015c08403e01100780380120056601b00b8050026811006002000700300110007e83c41d00cd05801c2c00e004001fc0c20580278083841ba07d02efc02a00fa07903b01a00b003701780a4011f20f106082f8132040f907883041780990204a015007903400dc05e02900472035019809a0490228108044012005001bdc1b00bf05c02dc14009904a0062d810c08401780a404fac0ce0430210092047e006402000d006102f01600aa04d0248022920e004001840bc05c02c5c00fe07103601a00c205001800be3009802c00e004001f00c803e020fd07c83d81d00d805c01e2000c105c02bc140086042010006d41027812406002000c8038019fe0fd07083701b00cf0306a02701300950490218108019e10688218108048d704c825c10c08401b7883841b00d7050021810807e0305a826412a08604201f40f2075fd07c83d410c08402a4001fa0f907b03841a00b704c81f40f0060f905c82d410c08401b7e82c01540a4046021810802cfd070837410c08402a4041f20e104302100f96007002000fa06102b81340920209702b810c084037013c07c03701800a6000e8060821810807f03780bfb01600aa046021810804101e80b3b415a08604201c40db6007f837c19e08604202000b00500107c03d01800bc05a82a014809804a00e00696007002000fe06102e013c0416c09e04c025c1240860424b815c03b01b80c005e02d013003ba01700b0054828811003401700b0051d00b805802bc1520a204400d00580288c02600c205501b80d4032008f00600104063f80f807803841b80d806b83401800a00400183f01a808003e81d00d805c02c015408803c00a7e033010007d03a01b00b8050026811007800cd805c028013208801a805400bfe0f306f035c1aa0c9063015bfc1fa0f6077037817c07e,0x19da194318d3186f17d81774171e16d51672162915c5157c150b143f13b5135e12fa12cb124111f811af114b10c2105210090fc00f360edf0e6e0e0a0da60d350cd10c7b0c180bdc0b930b230ac00a7709ec09a3094008f708ad083c07be075a06ea06a106230599053504df046e03f10374031002e1024a01b3011c00b900560000) else (0xb7857d060828403c01cbf03f80fe07d03c819c0bc03e017f7035c1a00cf065023809d5f01172c05601f407603001780b404800c9904480a3401600a004c822c05149028013c06002f010003001119060010407c03801a80b404140060010407c03801a80b4041fe0f906082dc1600a00207e83e41820b50580280081fe0fd06082dc16a0b00504001fa0c105f02dc16a0b00205240a004f02680c005e02d0100022000ff07e83e41d00b705a82a40f1d00b805a82c01520880140097fc1c20c105b82a40817007802000e206e03601a2000f907403841ae0b805b81e2000c105c02dc16a0af0568283f41e20c105a82a4140040b002000c205e02e01600a0041a082000e206e03601a00a0030e805c02c01520a2044010407203701700b00512805401a0082037014801ffc1e20e106b82640c1c20d505a82a4132018b0830010004101e00e0060020bc03e010007d03c81d00e206802c015406ff20f106082640fa04001ecb0158072036019808403c01780b4056029011004801800a0034001820b805802800fa03d016c001820bc05c02dc15e0a0f004001c40d006102f01600aa05002680b40413605b01e40ae03e01c00dc04c0198003fc1820b805782800810007f83841ae0c905001830417a07d01efc83640b2055b003800f206102e01600a0041b0814009e0300178080018008f106c032418c0a9044012292061028010405200e00600229205502200d405200c0040016500a802080dc05e0290120022500a803c81240820290120023c41dc0e806682b40e12805401e40d003501800a400bfa0f907b03c41b00d505c01e3e41e20ee0760340160070f907883841aa0cd05001829c0ce03f81840a004f02300bff41e20ec0740384160070b505681900840340160094044015009002800de80c105a82b415209401a7a03701ae0d506202500a94e06701fc0dc057027812401d6c0a803f81e40d003801b80bc0520160047e83e41c20de06c03540c1f20d904c8218108054ec06e034019408c04302100994104c016007002000c805001129042015409a0350120030010005,0x17f017a4173316dd16c51654163215e91585152114bd1467141113bb135712e61275121211c91172110e10aa10540ff00f8c0ef50e9e0e550e0c0da80d1d0cc70bfb0b970b400aa90a3809e1098a095b092c08c80864080e07aa074606e2067e063505d1056e051804c2045e04080371031b02c5026101d70181013800d500710000)) else (if page < 23 then (0x164c1b40ba05102781380420117e83c41dc0ec07082c00e1bb8afa0a2030817c09e04201d00880390007f83c81e20ec07403901a00b00517f83b816e0af054823805dae0b8050026412808800c7e83c41820b504c8103841920b004c822c11171042013409202400a002000b41042011006a02d00a002000bfe0fd07c03d01e00ec06e030017808003e7e83d41d40e606a828ae00f004001c40d005002780bfc015808003881b00d005001e00b404800c8003fc1820b705802640814806a833418a06802c01400920089482100aa04901a8090018008002ff83c417c0b005782a811c02eff07e83ec1e20e9054828bb81ae0d0065023810c0840276802e01600a205002641100860420063b81a00ca063023810c0840274d016807903980f007003701a8092000ff07e83c41de0ec07203701aa0a203e7602c015a0a404580b3c41d00e607282c015c0ad054826411008604200a2c00fd06e83340f206102c01400836007e83741aa08003081600a004d0104a418008002080f80700300106002b010006c02080e006a02d010001700150080034010407003501680a4040008ff07e83c81e20e806802c0144070a0813c09a04901800bc05a0200044d016804101d80e006e0350120053f41e60dc06c035c1aa09402a6002b01000710268104070035016808000bfa0f207883b41cc0a28003881b80d8068028013c06002f0100030011fe0fd07883a019e0b00387e83d41d40e605a828b901a80c80628218109f20f707783a81c80b70517f83c81e20ef072028be41e40f107503a41450007e83c41d80e406e03401780b005101f00e1fe0f7075039016e0a2ff07c83dc1d40e40517f83f41f60e6072028b981ac0ce0638218108057cec64d021674325810bc81d40e6072028b981ac0ce063821808dcc0ce064031c10c046e4066032018a0840224640a004f01780a404000c0044a015006801c00bc052007ac05401b00d003c01c00b40520240060023d81dc0e8073831814d7807c02000fa0790398160070037c105b82c015208b0175f81fc08003f81f40d605e01f00bf11836817407f03e81ec0857807c02000fa0790328160070029,0x1895182f17d9175916db1685162f15e6159d153914d5144b1402139e131412bd124c11db1178112210bf10420fdf0f6e0ee30e9a0df60d850d070ca30c260b9c0b2c0abb0a4a09e7095d0914087d082707de0795073f06f606ad061505cc0583053a04e404bf049a045e041503cc0383031f02c8023e01f50184013b00ca00710000) else (0x10007e83841a00cd06482640c1fc0c004081e40c3fe0fd078839c1920b005101c3a01b00d0064822009a0480228017c41de07f037e002a010006802080f00700300148090040008ad20a20490218109e20e106482b413208b0444a410804d0248090028008002c001c20d806802800be057027fe83c41920a903f81bc09fd00b8054822010c08401b00b8051fe0fd06882e415e0ad05502a405c02cf006602000e206802e014009a044016ff83f41c20d506802640c1fa0f807083781b00d00600280100060fd07883041700ac05001b00a004d01a80c005a02901000380180089603f41e20c105c02b014006c02680d405a0298003fc1e20ec06802bc0e10007883b019e0af0384001fa0f207883981c80d006782c0144070fd07883a01c20ad0384a410007103701b00d00500184001fe0fd07903c41cc0e406802c0144070b0038010006102c01540a004d0105001fe0c005f82000e206102080e3c0100071034014009a030016808001c008c005b020008203b01c00dc06a02600b7f83f41c20de06e03601a00a0ff07e83841ae0c904c8183a01820a90520264110028ff07e83ec1e20c905802880e10007f83841b80d70648183901a80cc0628212f00f803e81e40d005802080d405329042015409a035012002000bca0d806a83401920a904401235016809c04a821006b0007e83e81d80dc03c81d406bc0c0e406a03301928810c08402d010407a03500f57d06d02e814409e04e016808403a01100780395406a01d00c205802a8134028005c460d605d02d80f207701d7f83f41e20e806802b40e1fa0f803f01e40b004901a8062a80d403e81d00b0055026811006a005fd076035419a0c90460132980cc03e81b00c2050026812400b4c06601b00b8050026812400b0007f83f41e20eb07401c2000ff07703841ae0be03f01dff41c20d506483040c17007f83c01de08003881a00a0030a482100880350168050010005fd076030416008b0167e83b01c20d00458132000ff070835c1a00990304001fe0e106e034014006002fcb815c06e02080dc05e00e003c001fa0e106a8340132060fd07883841aa0990305240a004f02080bc04000c004780300100071034014009a04101c00d405a020,0x195d18f918bd185a17ea17bb172416e5168f162b15c7157115011484140713b11334125c11c4116d11231098104f0feb0f600eef0e7e0df40d770d140cbe0c680c050bae0b720b010a9d0a3a09f1098d094e08eb085107e00787073106ce065005fa0589052504ce046a042103b0034c030302ba026301ff019b014400fb00970000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x7f83ec1d40e607202880f7f80f004001f40e8071034015409a03c0186b832416e0b50500264129500860340118070030014809802c00e003fe03c010007d03a01c40d005c028010405b7c07e03341600ad055029011808003e81d00b80410166082fc16c03ffe04001fc0ec07103701b00d005e02800f8061920b804c825810c08402a00d0031ae0c905c02a414009904200d8031e20e706c035c1920880247883601a00c005402881400990440218108079034018408203700c5102781380860420018009ee0f406f83701b00d706a82500a9fc0f004081e4083fc0f004001fc0ec071034017809e03e0185402100d004401c00d406002900a0030010005d806b028013c099044021810805401a0063601ac0d505a828013c09904402181080189602b00e204d02080d406002d002ff030017e0ba05b0278083fc0f0070837c10007f03b01c40d005002080c005fe00c004001f40e206e028013408203e01b80d40616c0a803b01a008203801b80bc0520160047802a0100071034013407003001680a400bfe0fd07883b01a00af0385041e00ef04001fc0e206802800c3c018008003e81c40d005002681040700350180083f41a00c9060828010c0840300153b01b80d0045821810804cff05f02d81600af05502a014408e043021005d4006001fc0f204101c00bc0414006001f40f204101c00b40414c06601ac0b804f02680b7c41b00d606a03381980c90440218108047a804201a00aa04d01c00c005a02900a0016800c0040010406e0300168077c81e20ef07202bc145fa0f105a82b414808c0167e83c41920a903f81bc05fae0d0065032411c08604201fc0c205fd706482dc16a09904a0063a019209904302100fe06102f81226c0b603b00f8070037014806400fc20c905c0264128018ff07e830416e0b50205f81fc08003f81d80c204f01b80be000f107703b01d00d0056ff83c41de0e405f02e016e0b5051025806d0007e83e81e20e606e02f014407c03ac001fa0f407983b017807c03dec02d4132096044010404350068028013c07003701800bc0520200060023c015008003881a009e04101b80bc052008a482000c205e02e01600a0041bc03e010007f03c81a00b0037014fc02a010007f03c81a00b003801b80c005e0290047803800f207103401840b0055026810405b800a803c81a00c204101b80c005e0290046a832416a0a90500264031c20c905a826412c018ff07e838419e0c904c8182e00f004001c40d004d016ff83f41c20d8068033c140060,0x1cab1c551bcb1b751aeb1a6119af198018e91879180917b316db1685161515d9154f14b8142e13a4133312dd12391195110b1081102b0fba0f160ea60e500db90d550cf10c9a0c100b860b220ad90a830a2d09b0095a08ea0879083007e70776071f0695061705b3055d04c6043c03d8036702c3023901af0159011000ba00630000) else (0x4001f20f606a82d4132078fd07c83c41d80c905801c3601aa0c105a82641100189502a80d403a01700ac04524052019006802c0140097e41e20ee07082c0152070f107703a01c20c103870832413209604a0063201500980448218109c80ac0540294108024e605b02b814e0860136a02701300950420052d013809804a8210029ac0b604f025c10c016e0060028413c09c04c7903681ac0d30297f83c41c20dc06b83540c1fe0f107083701ae0c9030510278138086042013c01e004e106b834019208b0277f03c41800b605802a014408b04300bbe81e60d706a82dc16bf40f1075832815e0adfc06002f41740b404e01f406b8008003f814009e04101c00c005e0200060023cc1b80d806b835416a09402a4c81e40b3e008003881a00a004f0178080018008a204f027010c0840248027f81be0a804001fc0f206802780dc05e0290045c01e007d03c81c40d004d0185f01f808003e81e40b804d01a80b6900c8034014009e049022001efc0fe04001fc0f407602780fb8181f40e406d0330136580ac03e81340820300168093c81e20ef075039015e0a28003fc1fa0f207883401520a203853019806c02d814009a04401680330015008003f81a008203801780a4040007cc064031414a08402680170016c08003e81d808203e01c00dc06a02600b7c83c41520a404c8220051680ac03a01b009a04101c00d406002d0120053c41d80e806782c015e070c005402000fa06802080e005a0290100017fc1f20f107703401600a903c80a7241700b0051026410c0840307c03c01d20e605e02b41540a803400b3a41ca0bc05682a80596007002000fa06102f0134041f80f007083741aa08604201f40f206802080d7f81c20df06d035819c09e03fdf01f808003f81f40e805b02680f33015006c03401700a004d01c00c0052020007002000b0007883b81a00b003e81b409be20d006002a01440a0049022010c08404001fc0fa06801c56809402a010c08403400e006002f01680a4011b00c0050026411008403c80e4053fc0df030817f0016c0b4054021010007d03400e0052020003fe030417a0ba05a02b013807dfc07803a41c20dc06c03401800a004001e40c15c0a803701a007c03801800bc052007,0x196f191818c2186c181517be1768171f16d6168d164415fb15b21569152014d7149b144513ef138c134312c6127d123411d1113a10d710b510380fe20f4b0ee70e760e120dae0d620cfe0ca80c370bc60b3c0ae60a4f09f90962090c0882081207af073206e9068505ee058b051a04690405034702ad023d020e01770114007d0000)) else (if page < 27 then (0x1d00d806803241100550228016000f1074033415a0709402a00d003701a80c0052005a803401100700300148090042014002dc01e008003881a009e02fd404201d00b805802a811005a02900a00169c0ef06701780a004f02300be980dd06601b00b60500278134019f20f306f03601ae0d5063015a000f1077034015a070036f883841b80d806803040c1e00c003f81c40d004f02080e006e020ff070830417c0b805801025207102680c005a0200070022800c003e81c408203801680823009802b815407002000c802000b0007c83d01d00d806002d015009803c00e2000f907a03c81e20ea07203601ae0a203c5602a00d806802080d405a0290060023c41b00d5064830015005900c4001e20eb07403401600af053023805d4006001fc0fa04101f00dc06b4c07683300fa05c028013408800cd80500264128088043021006c018c0054021810803901ac001f20e806a832416a09903c4a016c0b405702a010c08403400a40110007c83c81e20e8073034015a0a20384001e20eb074034015a070ff07c83d01e20e806c035c0f1800a804001f40d004101c00d4052020002fc83a01b00d706a831c16a09904401e00314408604200a4013e20c003c81668209c03e8134082035010007400b700b0054829811002d01280170010007f02781340820380178080018008a4830010004101f00f00718008003f814008203c017808001c00c0047402dc16a0b005782a4148088be03f010007d03a01b009a04100ed802bc15208b03f810407e02ea20458218108019004c001fe0f207883a01cc0e406802c015a0a2f106002a00f2059fc07083741aa0cc04001f40f4050026811007802dc005401f40d004101c00dc05e02901000230015007d03c81a00a004d02080e005a029010001f0417e07f01fee83340fa05dc105c81e00737e04101ffc83d40fa075bf03f819408003f81f40ec06e02f013009604200f0070025800a8040010407803701800bc0520240045f01f807d03a018409a041016dc00fe07d03881b80d004d018520190068030815409a0490045800fe07903081700b004f0105f81fc07f03c81b80c205701f52013208903401600a004680030417c0b505682a41410006082d415a0a90500103fc1f20f10770340152070,0x19c91966191c18b8183b17e4175a16f61685162215cb157514f814a2143e13da136912de125311d6117310f5109110200fb00f670f030e850e070db00d4d0cc30c390bfd0bce0b5d0afa0a700a19098f092c08bb0858080f0784074806a4061a05760547051804e904c7049803d9034f02eb0287022301bf015b010400ad00560000) else (0x1e20eb05a822c0590007c83cc1ae0b504c81e3c41a00a90500264117648afa07902c815e800c004001040760380180082980cc04301b00c205502480b400df20f107083781400990304b815c07f03700dc05e0290076a03200fa07403401600aa04d02480500111804c016007003700f8064011d00d7068032411004d0228016a010806802200e006a0300148064018008002ca01e20e906480e00600290120022c00f807002000c205c02480800336007002000fe06102e015c0ab6007002000fa06102a81240416007002000fe06102a813c041fe0f907883a01ae0b905a82a00b3e80dc06a831012806102c8153c40f204101cf030a403200e406a034016009e049002f083401700b0051022010c08400c7082d415208604201500315406a01f40f205802a8134088014f107001e4082039e00640218108051e006402000d006102f01600a004902200800116106401a00b00500248110011dc0e6068033c1940c8047021810804ecf0638218108049023d680a4032010c08403401600aa05002781240117c07e02000fa07902a813408202de606b032018e08602b8127bc1ce0d705f02e016e09601b5001fa0bd05a820008203e0180082000ff07d03d81e20e405f02e016e0b505102580fc036f106482a40f204101ce402180d0058027812408c02600b003800fe20e705c02dc15208801450018008003e81e40820350180082000f107703a01a00cd056c001820b505682640811804c01e40c2055014806401000594046015009803c81a00c205801800a4032008002eb03381900c704301269209802c0140070030010006401c008002c6013007902b81540820190040017a016009803c8104072028ff073030417e0a7043009bfc1c20de06c034018206080030416e0af04c8102920c005402000d005002080e006002d014808001c008b004001c20dc06c034014008002e01600a0019f006001fc0e2068028010407002f0104001f20f406c035c16e0b503c4001c20dc06482640e0060d805b82d4132094044006002f1804c01e40aa0380100064010005fd07c83841aa0d006082800f20418003841bc0d506802800c15808003881b00d004d01c00bc05a0290120080011f20f1070832418808803c81c75013007902e01600aa04401c00d40400190044001e20eb074034015e0ad,0x1a6d1a3119da1991195218ee187d182717c3173916d5167215db156a14f91495143113cd135d12fa12cb124b11db1185111410d8109c10050fa10f240edb0e410dd00d7a0d170ca60bf40bab0b210acb0a5a0a0309b9094808a3085a07cf075e070806b2065c0612056004c8044b03e70390032d02bc024c01f5015100ee00570000))) else (if page < 30 then (if page < 29 then (0xee074834019008b0277883200e2068030815409a04902080b4011d80e406002c015008b04001a00820350107603541a008b0267c83d81d00d806a82d4132078ff07c83a01ae0c104c81e3a01700ad054822c1100340147c83701aa0c405a82640c205902a7f83e41e20d806482e016e078c9408b00f70826411608400270832016008b04201bc09c02eff07082bc1160840277e83e41820b8050022c0e206d0268102b01160710368137f41f20e807083001700a804c822c11008401c80a7fc1fa0f907403841700b604c822c11008403c005a800c004001e408203701800bc041700a003c01800b0045821010007903881a008203e01b80c0059c20c90580264117d80b0055029011808b0165c02800f006002c011608404001c40d004101f00e006002cf107082641160840027c83601aa0b5050026412c018f107082d416008b04201c40dbd80b5058022c059fe0f1070833c16009904581c408d4006001fc0fa04101f00e005b4006001fc0c204101c00bfe41c20d5068026410c08403e0183b816e0b0057822c05d00068033c1900b0057822c1080700275f01f80e106e82000fa07403600f3b81d20d006783201160840274001f20f107403601a00b805b82c014407803852013208903c814008c0298003e41e20e806c03401700b005782880f00708003fc1d20d8068032016e0b5058026411608403c01c00a004f0248012000f907983601700b705a81e2000f907883bc1d20d805c02dc16a0af05101e2800f906002e413208b01c00bc05a020fd07c83841aa0d004c8182e214006002000a004101f00c005a02b01000380114006002a010c084040010407c035016ca01800a804302100d003501680a40114009403001600a8045821010006801f00d40600290046c035416e0a004c825811603400c78834019e0a004c822c10802700252019008b034016009e007b803c00f207103701a00a00418003841a009904302100fe05f027d0018007d02080f806002900cff022c10207d038f0837c10c08402f813ec014c08b03881bc09fd00e106c02d415208b04202040e2041fd07c83a01c20d805c02d40f1a00af054828013208bfc04582040fe071ff07c83a01c20d805b82640f1f20f107503a01c80e106c033c1700b705a82c0144070a403841b20cc04c822c0d00089704001f20f207883bc1d20990458210060029003ff03f01f608b,0x1b241adb1a5119c7198b192818d2186f17ff179c1777173b16d8168f161215d61532148e141d1351131512bf120011b7115410f110b510450fe10f8a0f1a0ed10e530de20d7f0ce70c900bf80b120aae0a1609980942089d081f07a106ef067f060f05b8055404e3047f044303fa03b1033402d10288024c01e9013800d4002f0000) else (0xe106b834011604e024811e580ac04581f40d804101800a4018005f907803841b00d705b82c415a08b04001c40d00500278104018008e106c035c1aa0c005b82a0116039aa03500e805c02b8154088014b8830015c08003f81b808203c01800bc04d28070830415008b0340104060004c105a82c01160290128017841a00c904581500990006c03341600a9050022c0c0059024d202000d8064028011606803001600a004fa603841700b0054822c0fa06c03081640a0049be058029811602eb803c01de08003881a00a002f8c02d813008b02c008003201400446013005801b80800320140046803041600990458222900c803401840aa050024802000b60070035819208b043021010007d0388184040019a403e41d20e006c83541a008b034014009c0089403e41d20c105c82a01160680180016500b4054022c0d003801800a400b648afa0d5064830416a018ef07003581a00c6045813be41d40e607203781b00d706a8318144056b003801be0cf04001840b8058c104580a404e004b0038019208b04001f40e205801053019807d03881700a004d012803000bfe0f907a03601ae0c104c81e2c00e004001840b80500248066b40218108045006801bc0100071034014009a03f01800bc05a02b0100022c00e9070834019208b04482000fa061028013b841a008b03881bc05f3008b02c815c09348064022c0d005702a8142000ff07803841b00d006082f817008b04001f40e20680300140080029002ec03581820b805b022c110018ff06c033c18208b0307f83841b00cf0608183b01d20b005682a011602c8003fc1ec0ed07582f80fdc80b405402941179c06e03401780ae055028013c0920440070023f41d80e905802a011602cf9070836419008b03401540a004f02080a7fc1f20f704b822c02d9009804581a00aa0500278134082035a482b810c084028013c0820200060022300b604c022c0b005702080640114807c83841b20c804581a00a004f004568043021005a00d0034a02000ff05802a011606802000d406002f01680a6500a804581a008203701800b40536e09904b822c0ad48064022c0d0058028013c09a008ad008604201340920450034a01c20a804581a006e03001780b40530007e83e41d80e406882c015a0a80458100053f20f1070837415809904582040fe071028013408802d014f603901600a804580b3b01c80d0064022c099dc0e905802a011602e,0x1b9c1b461ac819f01980191c1891182017ca17811703167815e015a4154014cf146b142213b1130c127411f61185112c10d6104c0fe80fac0f3b0ebd0e5a0df60daa0d060c6e0c250be90b920a9f0a3c09f309aa095408fd08c1082a07d4074a0701068406060595051704cb042603b50379030802af0231019900db009200490000)) else (if page < 31 then (0x74839c1a008b02770834016e0b004581c40dffa0f807803981c80e105802a414209804581c40dc0680280106900fd070832011606802c01422c0f2059024fc03841900c105f826011606802c01540a003801a80b4033a00c1050022c0f203901be8030414009904580a3f41c20b804581e408003900cfc83a4116071f907483841b208b03401400700200047802a011608003881a00a004d01c00b40414c0a403f81fa0f9078035816208b04001d80e2068030010406803000c5301fa0f906c035816208b03601800a003400c4c022c082021f0054022c10007f03881a009a03801780b6500fd07483001680a804581a0070030ff077038411604eee074838419008b0274001f20f607a038417008b02080e40532e057028813c09c04302100dc03e01800bc05200494030015008b04001bc0d005001c00c005e020b885001800800280104070030017809c04000c0046c035c1aa0c0054022c072018d504c8254116034f906c035c1aa0d104580e405201894030415008b03400e00612806082a011606802080d40612807e83a41820b4054022c0d004194030415008b03400dc0600199403f41d20c105a02a011606801bcb01fa0c105e82b006002d01500900192805602a011608003881b00d004d01780b401f60078038019208b04001fc0e20680308160060020d0065032411c08b04302100fe06102f815bf415e08b014809400b4806b834011607f03401840be0580280138092008b60458104072035b005001fc0fd07c83c01c00d806b82e015208b04402000f007103401780a805002080c005e02000c5f81f20f706b822c10006102780bff41f20e106a833c116059024fe836019a0c10458182900d5064031410806802c0140092008ef057822c0e206ffd06082c01160710368136e20fd07c83201800a904b825411607103401800820180065001fa0f906e035c1800a904c825c12a08b03c01c40c004101bd4822c0fa04101ed001800a904582000fe03c0180082a411607f02080fc05dfe0f9070835416e0b503c4001f20ea07303901b00b805b82d4144078b0054822c0fe04101fd001800a904582000fa0380180083e41ae0b705a828011608800c5002500c005b82c011608003400e006002e0148082e00fc078030011608003881a00a17106002f015a0a804582000d005001c00c0058020002d882b411602e980458104072029b002000c205e02e015c0aa0500106e034019a0ca064823010c0540264b015808b03e81c40780300148016e20d705b82a012e08b0340104060005,0x1cef1cb31c5d1b921b2e1aff1a4119eb19a2193f1910189318091723168b165c15d21554151814cf145113ac1314126f120c11d01160110910a510340fd00f5f0ee10e490da40d1a0cd10c2c0bf00aaf0a3e09db0992091408d8088207c306f706bb064a060105ab052004d704660403035e02ed023b020c01d0015f00ef007e0000) else (0x2500b1054022c0d003801800b8052008002f4835815008b03881840b0018b883e01c00d006482a011607d03881a00b15a010c084022805400d7c0b004a01f80d1064822c0f2071034748320116071bc03e010007d03c81a00b003701ad802900d006402a411608003e81a00b0050026f603a41a00c80458132e00e904581c7b01a00c40458133c41d20c904581c40a3d20ac0540294117d20e5068022c0997007e03c016208b04001c40d0050c1058822c059fa0e904581c68813c09c043021005e0290138012e00f005e029011608003881a00a004d0187f82c014c08b01768030413208b0147e83541a00c90458132900fd068032011606802c014009ffa0e906882a411607903b810005d160790308166e20ff07e82a011608003c81a00c20500187e830411607902cf702c014c08b01752019008b03401600ae050026ff834018c08b0275102781380860420134092047022803ec00ff077034011608003c814009c020fe07703801a008b0275f81fc0fd07c03c01c20d8068030014008b03881a00ae05002080bffc1e60ea07202f81700b705a8298144036a403f41c20c804581e40d0050,0xd3a0caf0c4c0bc10b750af70ac80a5709bf09760946090a08c10885084907d807a9077a070a067f0643060705be054d04dd04ae042303e703ab0347030b028e021001c700ee00640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2020 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (6319+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 6319 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 6319 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 6319 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 6319 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 6319 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 6319 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 6319 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 6319 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 6319 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 6319 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 6319 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 6319 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 6319 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 6319 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 6319 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 6319 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 6319 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 6319 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 6319 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 6319 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 6319 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 6319 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 6319 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 6319 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 6319 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 6319 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 6319 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 6319 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 6319 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 6319 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 6319 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 36, refAt (1984+i.val) < 6319 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2020) : refAt (i) < 6319 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_16 : i < 1024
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
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases hp16_24 : i < 1536
    · by_cases hp16_20 : i < 1280
      · by_cases hp16_18 : i < 1152
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases hp24_28 : i < 1792
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6319, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2020) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6319, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2020
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5f03458380405f60cc503da833540ce60ea9013b8246406d50233801b81a1401ee075d03b5813a40d0e08e3027681394020e0f4b010e819bc1d0a0505033e806ac0e9207c70216810c41cb2066703358137c09ee0b19029883a040a120501003381c840e3e066d069f81cfc0e86073d041c800cc0062023306b58297c096e04ef0148823b41eba080d037e81ac40fce0c930287c006418cd04ef8343820e40e42071f01518248c0f320279033980f8c065a0457022581e540fce03910145829aa046700370342803dc0eba076b027481a1c0cde04ed027283a140a0a067d00d581d240f8e0429072c8199c0cd604df027b82c640cda08e3039081c7c061e070700ed8248c1d7a0219068581f54041201f504768280c0d0101ab834183e5c0327030f03fa4041e0cda0037034281bbc0dd20e85029883a0201ef00370342813b40cda04e90343819dc1a7a0dd9018881bd409de01310156808740a1e08350092819bc01f20757049f814140cfa00f703fa81a0a01ef0743033c81d04006e06850276819b40cee06f5027481a1c1bb203110277804c4055a050f06fb819a40cd6073d057c8049401ee08a9039f8049c106a066f03ab803e4127e053107408041c115608ad034682254114a0b1d044c822741142086f068c81c840e3e08ed02a18238c1a7a083902728137c1776067306ff82c64020607b502c8817640a0a067d00cb8019c1a7e0233072c83d7409820b9902618199c0d62016503f3800cc035601928277c00dc0d0a04ed0336819dc0dea04e90343837640e42071f0335834fc0cf2073d039f81d040cd2074305bf82be41bce04ef015780c340dca06e103ef8229c1ca60e59001d81aee0eae066e8277c1c840e3e066b001b81a1409da066d069f819dc0dea04e90343837641bce050f027780c320a1f071f0390800dc0d0a04e90343819dc1bb20d3d047180c440546027503ea813b40cda0bbb03b5819e40e7a073f033581d040cd2074305bf82be40cca06c9037281b840fbe08a7024281c9418ba0c8f051b413be02f2012f038f81c84006e0685027481a1c0cee0dd9069e8238c062202a3013a81f5409da066d0335834fc0dea0de705dd819cc125a0b010277813940cca0bf3033c819a40cc607310287819bc0eae0e8502988150c0a1205050740819f4161e0887048582a4c0d3a016b00f58076c0fbe0d9100188199a0a1f04ef001b81a1409da066d033b81bd409d206870188837640ed608e3039f81c840e3e073d0335832941d260c6703da82c3c1a420671073c81d440a620e428277c1c840e3e066b001b81a1409da066d069f819dc0dea04e90343837641bce0311069e81dac11c6073f039e81aec0d8a030d00998088c055e02a30119809d40d0607d503fa839e40cfa05470283814c40a0a0e81077e82c3c18cd030d833b81bd406220dd9039681ca40e42071f041a804941b62066f007c819cc0eae076e8119c00dc0d0a04e90343819dc06220dd9069e81dac11c60721038f820e405460275077781bf40fc20cd903f380a1411da022b828f83d72006f0729039081c7c0e5e0f6d0343808ac1f4e0689018683ed405be02b501388098c1f7a0fbf001b81c340e06070907d881f7c0fc20f7f066c819f41f5a0eef03f3813bc04ea091f047683e34098204250213836741f66043f033b808cc1a3a0231879080b2a006f0f6d0343808ac1f4e0fb5016f809c404c60fbd07df809a40d12030d039681ca40e42071f0335808c419960f97033381f7c1a5601c9001b83bbc0a1e06c9039b81d240cee0d3d037c8358c024a0c49078a819bc01f2067303368017c0edf092d01b54143e1f4e068907b681a1c1996066700e483ef404560fb5016f809c404c60fbf039081c7c1f2e07df0777808bc0faa003700e7819ac1a560af9033c81cf40e7e0741033481d0c16fe0df90340809a4061a072d02a8819b40dee0f4b002f819dc1a4e0a0b03708358c024a04a9064c819bc01f20673064e8327c125a076f0287829ca0aa3072703e381b2c0eb20f150370819da04630f6d0343808ac1f4e0fb5016f809c404c60fbd07df809a40d1205510393808c4085607c703ac81d4c0cee066f063bc1b8401ae0c3e8215c0c340d920ec903a4819dc0df200d7078a408c60aa20f6d0343808ac1f4e0fb5016f809c404c60fbd07df80ad40d12030d033c81cf40e7e066b03a0819a40e860b7f057c8229c180e0673049a808c40d9207470764408c61eda068707d381a2404ea0fbd0393813b404560fb5016f809c404c60fbf018681ca40e42071f039781f1c0eb20753033b819bc1e420dc10118831dc0cfa07f900f4810fc0fbe042b06414301e0d0e0721038f81e6404ee02a3006382b161f3e07ce84e0c1a1c061a0861049a83eec0ce50935838f81c840faa0679039e81cfc0cd60741033481d0c16fe0af904538374c181206c9076442186061a02750562415461eda0687011583e9c1f6a02df01388098c1f7a0fbf015a81a24061a0679039e81cfc0cd60741033481d0c16fe0af9039081c7c0cda0d3f037b81e640ce60fc3043080294114e0c070735839640e4a049502a883f1c0bdf0679039e81cfc0cd60741033481d0c16fe0af9045381d1c0e3e0e6b034380c340f320673039080ecc065e07e7062e8270404ea0935047680a8c01a60c8b02f78202c1d6900a5834380c34056a066d03cc819cc0dee0721038f819ac1a7e02630130809a4124600dd03ea83d2c00be0061041c80a8c0cee092d047381b840149086187b681a1c04560fa7034483ed41f7a02df01388098c1f7e0fc3018680ad40cda0799033981bdc0e42071f0335834fc04c2026907e281b8c124600dd03ea83d2c00be0061041c80a8c0cee092d047380296024e0d630092802940cde03f103da83c34129a0e6b043043f161eda0687011583e9c0d120fb507de80b7c04e2026307df83f0c061a02b5033681e640ce606f7039081c7c0cd60d3f033c81cf40e7e0741033481d0c16fe0af904538301c1cd60e5907e280cbc1f8f0675052b802f41f8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb19066a819d4108e0287041f80dea0467003703428238c01ee04ed027281d74020e0f4b010e80b540e42071f0335819b41a7e04e903438137c0ed60679039e81cfc0e82066903a182dfc15f2072d0394819bc1d0a05310280813dc0a120505074082c640cfa01ab072c81d240cce07c70218808cc1bf20f9700e481a04105a0d6b03ea83364101a) (ReplayFast.packedGroup 0 0x2df07e900b781a2c1c0206b100c380bec0ce20e8106608145c0ce6))))
def a0 : List (Nat × Nat) := [(27,0x3a4116071), (82,0x5c41f00e1054022c0fa07103401600a0019), (123,0xe9064830011607d), (131,0x1d20e405802a0116031), (183,0x5f82f814c09483f81f80f107483981c80d706a83301820b005502a014408e04582180fa07903601780b8050027813406002d0148080018008), (201,0xb003800fa079030816009a020), (213,0x5801c008b03e81e409a020), (277,0x1fe0f1070833c11604e), (280,0x2f80fc054822c10007d03a01b00b8041), (281,0xbc03a419208b03e80e0058020), (390,0x140078830011607d03c80a404a020), (533,0x5802800c9054828411607d03c81c40b0019), (647,0xa204f027010c08402b806402e004), (680,0x2800d006482a414008b04001f4070019), (759,0x2f00f807803841b00d005b825c11608803e81c40d006002c0140052018), (861,0x7882c411602c), (951,0x2f016a0b005682a811808604200b0052025), (1072,0x17807c01f40f207103401600aa037), (1178,0x5801920b5054822c10007d03881600a8018), (1248,0xbc05801f00c9054822c0fa071034016006e018), (1378,0x34013208b0430210080028), (1539,0x2f00f8068026411608003e81a00b0035), (1595,0x50018007d03c810405a019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f810d83b8a00d706830337800840cf6003703428238c0e7a0721038f81cfc0cd60cc707bb81bfc02a6066505f98387c110e069d034b81d7415f20679033482bd40e46085d014881bbc1d020675010e801fc15ee007704a480a0c0fe20b7b00358375c0d1d00038010819ec1eee073d039081c7c0e7e066b0663800dc0d0a08e3039481cbc061e0311013e80bec11ca07df047681db4000601cf0298839fc0dfe016f003483a3c02a60eeb03ea819f40836045b021f405be006e068503ae81db40f8e067b07bb81cf40e42071f039f819ac198e08e301588057405220cef0680805ba05230037034281d7411c60af50391821741d02028d852b819d2039f0037034281c840e3e07df03b6819ec1eee075d039e81cfc0cd60cc7047183edc10e6055705ed81c140cfe052303f281ac41d1e02b100cd8073c0fce0a7b010282fb40b3602a707b981ed41b120b6302534073e006e068503ae81c840e3e07df03b681f1c0cf60f770471820341596059b0677805be054e0add007bc3dcc0ce90003801b81a140eba0721038f80c3c0fbe076d03e380bec11da08e5013e80c440042067b07bb81d0c0e7a0299007b81a04101a04bd02c982b2c08e604d70333833bc14be04e1027382b74069e0359033a83e840822040f014182acc0b8604b700b7819bc0006023900b3c08f41f6d0003801081c7c0e4207d5003480b64000602cc8034c1cf40e42071f039f819ac0cf60cc7001b81a1411c6066505f98209c1f6e0531073f81bfc1b850003839081c7c11da00370342819ac00060531027a831fc0bbd0003833781b9c0e3e072103ea8199c11da073d039f819ac0042067b0663800dc0d0a08e3033181cc41f6e087302ab8209c0d5601390382837bc0cfe05cd00ad805ec02be007500b98000c02ca016706f6801a41085016f838f81c840faa073d039f819ac0042067b0663800dc0d0a08e30681814140ce60fb70005c002c1bdd00f7801b81a140eba0721038f819ac1016028b06b381ed406b203b7067740086006e06850471819e40e7a073f033581d040cd2074305bf82be40e42071f027481dac09da04df027281a1c0cda00f703ae8041c03520667006e83d2c055a02d500b781b240dc606e103e381f7c0862060506b58297c0042066f0742814c40a0204f7028482c64039e027d017d823b4156a07e706fc820e40b1e080b020981774156605b101664073e006e068503b5803dc0eba01a90333813a40d0e04ed03368037411c604e5008383d2c055a016f037181c840e3e07df036481f1c08620d6b03a1800840cde0e85028081cf414be0505025b819ac09be04f7058c814c41d020509033482be40e7e0917045681a34112a082d0302810b40dc202ed016a81cb40e52092300e7820e405460799013c819cc134603e3040580dac081e068101c4808ce0896045680e7c1c840e3e07df033c81cf40e7e066b03a0819a40e860b7f057c837e40d02080d025f81a2c160602d3014a8218a00430721038f800dc0d0a076b007b81d7403520667027481a1c09da066d006e8238c09ca010707a580ab402de06e303ef81b240f8e043106b58297c0cd2066b057c81cf40e7e0917045681a34112a0605021481b8405da02d5033c81d040e860b7f00108248c1dde0c47011c833040ce609a300e7837e40d02080d066c81a2c16060d1f016980a54197901cf801b81a140ed600f703ae806a40cce04e90343813b40cda00dd047181394020e0f4b0156805bc0dc20721038f81b8c0fbe0605036480b540f8e04290010810c41ad60a5f04918311c1dde0cc103398268c047207d504bd81b540db606c5035c805d40cf20669033181cc40cd60839015182c041016071d03408203419b2068b06b8830f412a209ef0409400860e42071f00d48199c0dc607df037081ad40d9206870336803741e96009f0156819e40e7a073f033581d040cd2074305bf82be404fa02fb047682ad41f1a07e706fc820e4101609a30339829a4000a0021063383b2c029e0c7880d4c1c941dbd016f801b81a1409da04e5007b81d74020e0721038f819ac0cda0d3f027481a1c11c6066505f983d2c00ce023300b7820e40352030f018880a4411ca07df0476839640e9206670019800c4156a07e70405800641346088700e4c00140ce501a9801b81a1409d206870471803dc09da04e503ae8041c1e96023300b7820e40cda0679039e81cfc0cd60741033481d0c16fe0af9039081c7c05460799013a809e40ce607d5076981c7c0e4207d5001b81a1411c600f70276813940eba010707a5805bc043a00670335819b41a7e04e9034381dac0cca073f00e781f9c050a028b01468202c11da07b502f680ebc08ea0eef072c81d240472003303cd82b9c157e01a906dc81214006e06850471803dc09da04e503ae8041c1e96021d039081c7c0fce0475016a81d0c039204ef0167816c419c10475838f81c840faa00370342813a40d0e076b039581ca40e5e068300d5827540cfa0e7903f0827c40a620443021f8131c096207f080e7c1c7c0e4207d5001b81a1411c600f70276813940eba010707a58087409d2068703b581ca40e5e047500e7813bc0d0601ab00f183c140cf904ef838f81c840faa076b0777812b403b60d6a80e7c1c7c0e4207d5023a800dc0d0a08e3007b813b409ca075d008383d2c02de021d00ba8019c0cd6066d069f81dac0cca0bf300e783bbc1cb20749030283364047206ab001881bf40fd20d970357812a41f82091c80e7c00dc0d0a04e9034381dac0e560721038f81cbc0d0601ab0108839e40e02053105ac407260e3e072103ea800dc0d0a08e30276813940eba010707a58019c0cd6066d069f81dac1cb20749001881f1c065a042d022b405be02ea02ed016a800dc0d0a04ed0272803dc0eba0107039081c7c0cd6066d069f813a40d0e04df03b5819e40e7a073f03a0819a40e860b7f057c81cb40e560ccb06fc83e4c1f2e0667034081f7c039201cf066c83bbc0e92060503ea820b41ad606fd070a808e40d56080d04bd8297c02dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67b07bb801a40faa00370342817b40eba07c7000181cf40e7e066b06638238c0cca0bf3039481cbc0a620e7f037f83a3c1c3e01530795819f4110e043f0258814140a0e098d034b81a740952066f00e782bd40e46085d0148801ac0dde0e81033a801fc14ba0ac300394073e0d06073d039081c7c0e7e066b033d8331c0cce0cef076181b8c1336) (ReplayFast.packedGroup 0 0x5070705013ec3a3c0cfd006b838f81c840042))))
def a1 : List (Nat × Nat) := [(1,0x3a41820a004582040fa079), (5,0x6a03200fa07403401600aa04d02480d4032008), (16,0x74832411607d), (52,0x5201d20d0064022c0b0055), (53,0x5201fe0ed07483401820a004581f40f2040), (123,0x3401820b6050022c0f2039), (179,0x74834019008b03e81b409802d), (183,0x16105b02601160580100064028008), (212,0x1a00c906082c013208b), (228,0xb4045806402a005), (231,0x4001fe0e00640304140098045822410005c02c0140080014), (281,0x7a03cc1b00d706a8310128054), (318,0x148067032011606802c014009a008), (321,0x148067032011606802c0134092008), (326,0x12805b02a011607903400bc052008), (328,0x4a01fe0ee074830413208b04481e4080008), (631,0xf107083601920c104581f40ba054)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf730336833bc081e07b500668037412b2032f033981f9410ae03370148c0e04074901958010819ec1eee071f0390803dc0faa006900af80ac404ea006b0345800dc0d0a075d03e38000c11c60285048f80654055604eb0271813c40b3a09bb07b9819b419de0107055981ed4019a0e6b033983bc412ce066f043481a9c0cfa0fb70101c141c00e500f7803581a2c006e068503ae81f1c00060021033d83ddc0e42071f007b81f9c050a01950302801ac0d160721038f803dc0fce0285001b81a140eba07c70001800840cf60f77039e81cfc0cd60cc7047180eac1cfe06ff01018051402aa02f3015880a441a3e02e50129811d41d0103ab801b81a140eba0021033d83ddc000607c7003581c840e3e00f703f381a2c050a01950471814c417ee0fb7038283e3c05e602b101488347c1a1202e5049e80a3205230003001b81a140eba08e304d1810440ce6059d0492406560d160021001b81a1411c60721038f81a0c1b9a0195029883edc1f1e01db011282772032b068b0341807dc0e3e00210390837340e7a073f0335819ec198e003703428238c0cf206630397839fc028a09a900aa81ad40dc606df036c80bcc0336022504c081fc41d0201db012983454032900f7803581a2c006e068503ae81f1c00060021033d83ddc0e7a0721038f81cfc0cd60cc70471803dc1cfe06ff022d80eac0522067d0253807ec095204bb057a81c8c1b360e81033a80a1c14ae02ed0611412ee0cf60f77001b81a1411c60721038f8199c19de0797027580d64056604ba8254c00dc0d0a075d02ab819f40a0a066f033d839fc0dfe07c707bb81cf40e42071f039f819ac198e08e3039481cbc0952043f05b080ac402ba04b10333833bc09d60359025dc2424148504b1801b81a140eba08e3057a81c8c1b3606ef074083a2c0ce904a7839081c7c0fbe04798239825ea05230021033d83ddc00060e7f022d81bfc006e068503ae81f1c0e7a0721038f81cfc0cd60cc70471832441d1e017b00cd80a440fbe028d0239825ec1c2a04bb06b58297c173a0c6707358052419de0941023ac0d3c1f210291801b81a1411c60021033d83ddc0e7a0721038f81cfc0cd60cc7037f83a3c02ba0225000181d740cf20741033481d0c16fe0af900ed80a441a1606e304538260415ea038907404116e0042067b037f81cf40e42071f039f819ac198e003703428238c0c0a0543034183edc03b601fb052583a3a07570021007b839fc00d6068b038f81c840fca0253001b81a140eba07c7000181cf40e82055701d58104c1346041102e08321406b205050677802f40cf903ab801b81a140eba00f702ab81dc400420e7f003581a2c0e3e072103f28094c0d62067b037f81f1c00060f77039e81cfc0cd60cc70471819e40cd20663039881d041a3e0401048682acc0b820e0101d58259c19aa066f011e81b9c08b6066706778138416320717027a819f41d1e06ab016c80bcc02f6019b00b0821fc13120093037181f7c051a0473070a812ec1ad60afd04a9829541239045b838f81c840fca0967033781b9c047a0037034281d74121a05c10700833541566068b0001800840cf60f770471819ac0cca0bf3033c819a40cc60731057a81c8c08f200bd019781e9401ba067d07a58320409ea02d5017680ab400fe0097044382ca4131209870353827bc158103ab801b81a140eba0741039f81a2c1a3e0401048681704156603ab038f81c840fca02530010819ec0dfe000307bb81cf40cd60cc70471819cc10ea0505033e83a3c017a02b10333833bc09d6085a807bc01ac0d160037034281d740f8e00030010819ec1eee08e3039f81c840e3e0741033581df40a6e053105fb83edc0e0a00f703f0839040a2a00bd0333833bc09d604e701ac82c640822040f068f8100408ae0673042d80ac405660fb8822bc0f941c020cd4805ec1c7c0e4207e50345819ec1eee0037034281d740e7a073f03358331c11c60af50391811e40dd20389005e80edc08220d1f022583d2c019a00dd07114112e0e3e072103f281ba40cf60705039e81cfc0cd60cc7033282fcc012e015d04b88106e1d1a015281d7c1a2c1eee073d039081c7c0e7e066b066380a1c14ae02ed00ae83cdc127500bd838f81c840fca06e90345800dc0d0a08e3039f81d040cea010b005e8100414b60c0e81c4c1c7c065e08e9033a80a06017a0a8a807bc00840cf600370342814c41f6e0705003581a2c0eba07c7000183ddc0e7a0721038f81cfc0cd60cc70471819e40e82066903a182dfc15f20e8f011280574050201db01488342c0d8606e3045382604065e00f707a540a06006e06850471800840cf60f77039e81c840e3e073f03358331c0a620fb7038283a3c0336017b015880bcc00d6068b05fb814dc0eba07c70001819e40cd20663039881f7c051a0473070a812ec1ad6097b052f80bec0cce0cef027580d6410b609090208819cc0f6a0d1f072682c1c05ca0afd0582808e411ea094101408052414a902fb8010819ec0e0a071f0391839ac173a02390756819ba05230679039e81cfc0cd60741033481d0c16fe0af9038f8076c03f60d0b03f881b0c0dc6047304538260415ea0e6b07a580384153e0f4f019b40a360e42071f06c481f7a00d70037034281d740f8e0003039e81c840e3e073f0335800840cf60cc70471819940bda006b0158805740506029102908146c0fca028d0333833bc09d6099b01ac819d4142e04110498824cc0b9e05d3034081f5413da051f014cc052c1629028d801b81a1411c60af5039182174051902918010819ec050606ff0035805740562015b001b81a140bda075d03e38000c1eee073d039081c7c0e7e066b06638238c0cca0bf301488199c19de0d0104cd80d3c06b2085b033a83e84081e0673049883dcc126606b101f181a040faa066f037380a540dc609ab06d28221a052b0721038f81f7c097a0d888141c00dc0d0a0721038f81f840a3e0e7e8035c00dc0d0a05ed0010819ec1eee075d039e81c840e3e073f03358331c11c6006b07db821cc0505) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab300ae80b640f8e073d039f819ac198e08e30336833bc1b3603b7019781f940dd20f4b0066803740ce60b7304b3819bc047a0e6b023f83bc4027e06a7019b800441189023d838f81c840faa027503a181cf40d06082503fc821dc047a0c4481c0c00dc0d0a075d03e3819ec1eee08e3039081c7c0cd602a90155813ac09ba04f102cd816640b3a) (ReplayFast.packedGroup 1 0xeae0e3e006b034580084000600f703ea809d40cf60f77003480ac4032a068101c080a1c0f6a0037034281d74121a))))
def a2 : List (Nat × Nat) := [(53,0xff07483401820a004581f40f2040), (94,0x10007f03a41ae0d5064030415c0a004c822c11208003c81b809a040), (123,0xe906a83401820a004581f40f2040), (202,0xe9068030414008b03e81e40ae040), (257,0x2580f1076833415803c01800b404800c), (286,0x5f01f80e006a034011608003e81e407802d), (320,0x16c0a803f81e40d003701780a402c008), (321,0x1fe0e9068032011604e), (326,0x4001bc0d50680280116060), (328,0xf605e82e016e0b5053025812a036), (330,0x8003fc1ae0d50680280116060), (332,0x39819c0c8063821809e049), (381,0xa603b01d20e106602c013208b04481f40b804d), (448,0x178074835c1a00c8060828011608003c81d80e8040), (452,0x35c15009904b822c0fe07903400bc052008), (469,0x4001d20d006082a014008b04301f40f2040), (471,0x7f03bc1ae0d0054022c10007903401840a004e02480dc05e029), (525,0x2b4052019008604201a00b00500268124010006), (549,0x2520c8057022c0dc06802c013407c029), (555,0xfe079835c1aa0c105e82dc16a08b), (557,0x2020e9068030411608003f81f40b004f), (572,0x4001c20d706a8334140060), (595,0x4001ae0d50668280116060), (600,0x9404001dc0e9070830415e099045822408002d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b000e8057c0cda073d039081c7c0e7e066b066383bc4122a06a7003780f8c12ce0abd008f82aa40fca0b83004081f8400f60763003e808e41f6d006f801b801bc0d09004b80388000c006e0685047181a1c09d6075d02718041c02ba0f4b068d8057c02f6066d027881cf40e42071f039f819ac0042067b066383d24130a004b020783b2c156600a10353802a400df086900378059e0ece067c8054c00dc0d0a0021033d81d740006068702758138c02f600710336805740e7a0721038f81cfc0cd60cc700838238c130a0ecb005083d2c1a3604f107a48103c1566004b001e81a2c05fe09b301b2802a40243067d03b383eda015306a7016c821dc027600990462402860e16066f0742814140a12009585cf819f200e30003001b81a1411c60687027581d7409c6010700ae83d2c1a36017b0278800840cf60721038f81cf40e8207df03b681f1c19de0e6b04be8297c00e2067307a48103c0b860c85004a83a140a620505028483d6c0cfa06ff05ce402560e42071f03ef800dc0d0a04f103b68008409d607c70677825f414be0e6b00bd819b40e7a073f0335819ec198e06a701b283edc05f6013b054c82a9c0fa90071839081c7c0fbe003703428000c0d0e04f103b68008409d6075d03e3833bc12fa0a5f024c839ac003a08e302718041c02ba0f4b068d8057c02f6066d033583bc41c660b2906ff82afc0d4e006f027b83edc05f6063b06d6401be0042086900b3801ca007b001d0001800dc0d0a08e30343813ac0eba04e30083805741e960d1b00af808940cda04f10010819ec0cf2073d039f819ac0e82066903a182dfc15f20721038f82bac07f208f702c28030c01a20673045380f8c07ca0cff033781f54165e003d03ef81db41cd60f5904be83bc40abe01e9025b832e4165204f507d9400f60cda0f4b0061819cc07c6066f033c81cf40e7e066b03a0819a40e860b7f057c80344114e011f0059804840e3e0de1073583d64122a0383031380ea2003b0003001b81a1411c60687027581d7409c6010700ae83d2c1a360161016c819b409e204dd039e81c840e3e073f0335800840cf60cc7033c81d040cd2074305bf82be40cea0847005983d1400ae00af02088103c114e00630339831cc15660ef105b9836b418ce0e6b033781a0c1b9a003d005080bfc03da08ed07d082adc12e206ad004a8276c142a00710037821fc13e6020f045681a34112a08a5058e82264113a089f045081a3c003a07e103b180a0a003b06ad0343819ec0e4201490128836d41762001d015c81a04059a048302b983b120143071f033c81cf40e7e066b03a0819a40e860b7f057c800dc0d0a08e3000181a1c09d6015d03ae8138c020e067507a28229c1e96066d0057819cc0e420021033d8331c00ae00630778839ac0d060c6700b080bcc09e200a100de812940386068103ea837f40fda0f4d07018160c0b160e8107c38308c0d1500a1838f800840e420679039e81cfc0cd60741033481d0c16fe0af9001b81a1411c600030343813ac02ba075d02718041c0cea0f45045383d2c0cda00af0339819ec198e0057003183bc41cd60dcd0341802cc09e20dad03378319c16e60d1b0208831cc09ba08470179802a40d160401005881abc029201fb06da80284127202e5029483a0201630685039081c7c0fc207630720402a60d06040f055980584044a02d9057c819e40cd2073f03a181cf40e82066b07d082adc0d5a0095050a801c400de087f04f9822b40d1a0895045282c741132089d04508074c0fe2006b838880b3a00070037034281d740e7a0721038f81cfc0cd60021033d8331c11c6067903a0819a40e860b7f057c83ddc0006006b036681cd40a72076303b681d9c0a9a067f0341819f403b60e8f016c80ac4044a015d055783b0c035607f10453827cc0db201f500f8807ec03fe08ad073681a04114208ed034682c6c113a085d044a8225c11320675044d82c74114608a503478065409d603d1020782dd4156603810054802c405520a35033940e0609d608e30400820e4161205df0144832ec16b602bb815d80b3a032b003703428238c0cda0a570740401ae00060021033d83ddc006e068503ae81cf40e42071f039f819ac198e08e3033282fcc0f8e006b06ec80e0411da0283037f806540cda06f507a5801fc02ba0e8f00a98387c0cfa03ab07db406560042067b039081c7c1eee0003001b81a140eba07c7003583764070208ed014181bfc01ee073d039f819ac198e08e3033282fcc09d604e1027382604069e0359079081b841f4206eb0358812a40cfa0fb7027f8141409ea0b1900ca83e840e42071f039e81d040cd603ff0081810540f6a0f830642412a60dd606e10790819ec0dfe0f77039e81c840e3e073f03358331c1d1e0475015882e0c025a085b035580ffc0ce60d05033740e0601ee0037034281d74004208e3039681ca40702053105fb83edc08b6098101aa83c5c1e4206e1023a804b40de20e56823ac19ec0e0a0163011183ee208b7067b0382800dc0d0a075d039e81c840e3e073f03358331c11c6066d037a83d2c02ba0e8f03f0839040fca0109022540e0601ee0037034281d740e7a0721038f81cfc0cd60021033d8331c11c6066505f9839fc0aae06ff03b880e040cda010707a5801fc02ba0e8f00a98387c0cfa03ab8443814140a0e0697077e40e060042067b037f81cf40e42071f039f819ac198e003703428238c0cca0bf304c080d3c1e2e0f21037083e440dd606b100cac04b402c60a4100a98387c1d8100f78010800dc0d0a05ed029b806540d15006b8001800840cf60f77001b81a1400d6068b007b814dc032b045b073f403de0e42071f003581a2c00420003007b81f5404ea067b07bb801a405620195034080e04050e07b5016c800dc0d0a075d03e38238c0e52072f048682acc075604eb02738260410b60b2f03398259c07ca066f011e80edc0cfa0fb7021f8141c1c7d03b780f2821320347071f039081f5404ea0f77039481cbc027e000706e88068c126e067c81d5c1c840755) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf9063383b2c00c6092d00ca807b401a2011f07798229c1bc207d5067f80c9c091e0e5102b7807c60736038e80f6c00dc0d0a075d039081c7c0822095901fd81f9401260bf70129839fc03d3076303f0406560d5e06ad0054c02c40ce1007d8001800dc0d0a08e30343813ac0eba04e30083805741e960d1b027882afc009606730010819ec00e2) (ReplayFast.packedGroup 1 0x25183ae8138c020e015d07a58346c02c202250336813c40e7a0721038f81cfc0cd60021033d8331c0cf20741033481d0c16fe))))
def a3 : List (Nat × Nat) := [(1,0x1d20c1050022c0fa079), (14,0x5241d20c105b028011607d), (30,0x5241fe0e9060828011607d), (37,0x5241d20c1050022c0fa035), (53,0x17c07e02000fa06c02f81700b603c), (55,0x2580e9056022c0fa03c01800b404800c), (56,0x5241d20c1050022c0fa060), (62,0xa483a41820a004581f405a005), (74,0x14c066022c0fa06c0308140092005), (80,0x5301e20e405802a011607d0308124058005), (84,0x4001900b004581c009c02e), (88,0x4001900b0057822c0e004e), (123,0x8083a41a00c104582000fa058), (144,0x1e20ec074832011604c), (179,0x78834411604c), (202,0x4001900b004581c001e007), (209,0x2a80d4068031011607d03c8124032005), (244,0xf1068821810804e), (246,0x25c10007483201820b805b828011607f02000c004c00e), (248,0xf707a02e016e0b5052025c128034), (296,0x5241f20f1074830416e0b5054028011608003f81f40f00700340184068004), (349,0x17c07e03ec10007d036017007803b), (475,0x17c07e02000fa07402a813407802d), (557,0x10007483401900c1054022c0fe06e02c0134082038), (570,0x2820d006402a411608003e81a00b004d), (596,0x4001fe0f806803201820a9050022c10007d03c81a009e04d02080e005e019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b03ea8221c0d020f2b023b81a9c087e0d6f04678078c1101006f801b81a1409d6066d02788138c0042067b000181d140cce074903418072c0e3e072106e681ce40d92075d039e81cfc0cd60cc704718199417e6006f0141802c41cfe068b03f2814c405fe0e8503fa8089413c20153035683a3200df000303a481a0c03b600370342813ac0eba04e30083819b409e204dd0010819ec0e8a066700e581c7c0e420dcd036481cf40e7e066b06638238c1d1e022500ae81fd4042e01ab07a583d1405fe01ff00fa8346c0f6a08ed034080fe40b0a05d902ed82cac0a42079303f28007610ae08708001c00dc0d0a075d039e81c840e3e073f0335800840cf60cc704718000c0d0e04eb000e801bc0cce0cef03e381b340ec6054503b6819fc00e2068300e583a3a00df0037001081a140eba00030343813c40e42066b039e81c7c0e7e006f06338065409d6066d07658007409c60107033d8331c11c603d5073581a0c1b9a013f00ed834340faa019f0340801f416520181015e8052403320c9102ab813dc0cde0abf009e40606006e06850471819ec033e0681038f81c840e7a073f03358331c1a1a07d50247813ac0cda073503b1819fc02920e8f00e58205c1e9a0c78809ec1aac006e0685033582ca40e3e0721033d8238c0d06073d039f8331c1a1a07d506e680f5409d6075d02718041c09e204dd03a180604057a01490747832fc027a019902ab82cdc09ee04b9073880caa06cb056f06ed40cae0cda073d03398356c10e90199801b81a140cd60b290275819b409e204e3039081c7c1c060b2b028b814540332068b016bc2a5c0fc902bd801b81a140e42071f03f0814541cfd019f80de8262a030300370342813ac09c601070336813c40e42071f033582ca409ea0a9b070182cac0a2e051500cc81a2c0fca067f00b9c0524152d013f801b81a140d0e04f1026e8138c0cf608e3039081c7c0cd6067d003881d9c09ea0531058c839fc1c3e01bd00e181a040faa007d82ae827ea00df001d001b81a1400060687027581d7409c601070336813c409ba073d039081c7c0e7e066b0010819ec198e007d03ef81db40f8e0cef01ea825f414be017d0353800ec157e0173033e801c40a0a0a99027a801bc0faa0b190034804fc037608c30340800341bfa067280b9c000c0d0e0721038f80084006e0685027581d7400fa07df03b681f1c19de03d502788007412fa0a5f00be82afc0cda003b0353812641be604e30083813740e7a073f0335819ec198e08e30382808e40276015300ab805440d0204bd04ab83bfc0d160299019582e7411fe0173054c806040faa0365003780b5c11a208c300cf82664057a03b681b2c1c7c0e4207d50336800ec0d4e073d030a818ec1b5a0673054082ed41af60a39019b40cae0d02066d001d81a9c0e42071f03ef81a1c093203d500ba822f41e96091500138015c0f6a032f02c480cdc08da05a5051880ca4065602db868b80ae60f22057680bec00dc0d0a068702788137409c604eb039e81c840e3e073f0335819ec198e08e303a1819bc1d0a0531027b814140a020e7f058c819f4096e06ff074781574027609fb00ab805440fcd007d800e800dc0d0a00030343813c409ba04e3027581d740e7a0721038f81cfc0cd60021033d8331c11c6070b076e81f5402fa03d5003e819bc1d0a053102a2813dc0a0a0e7f058c819f41d1e055d00de8026613f60680803ec000c0d0e0021001b81a140eba04eb000e805f407aa071f03908238c0e7a073f0335819ec198e070b076e81f5409c601070336813c40d4e003b003e82afc05b6017500bb83d2c122a006f001e8015c12d20dad052c81ed40ce603650575801c40d16023900ed804ec05fe02cb004c822f202fb067b038581cf40e42071f039f819ac198e003703428238c0cce0cef00e581f1c02a60545009d801c200fb0721038f800dc0d0a08e3000181a1c09d6075d02718041c02fa0f4b03368245400ae07b5003e813c41dae040f055f800ec0d4e0021000e81cf40e7e066b033d8331c0e160edd03ea81374091e02b9003780eac0276067d00388170409ea0f19043a40eae0e3e0721039e81cfc0cd6067b066381c2c1dba07d500a98230c005e01bd019580e060d0202cd819780cda05730003034381c7c0e42003703428238c0042001d039e81cfc0cd6067b066381c2c1dba07d50247813ac0eba04e30083805f41e96066d048a8015c0f6a007d027883b5c081e096701b2819cc00e2094f011c8076c02760b9d00a98055c037a063d034080cbc0b12033702368113c0b49017d803e800dc0d0a00030343813ac0cda003b035381c7c0e4208e30010800740e7a073f0335819ec198e070b076e81f540eba04e30083813c409ba067903a0819a40e860b7f057c8019c00fe0097012882afc0822040f003780f8c06ca06730038808e403b6013b05f782e7402a6015700b980014001e07670320818e40c8601bd031e8229c066e0a9b034081914065e06750154818fc144a017d05ed826f409920ece8154c00dc0e7e07410141802c408010251839e81c840e3e073f03358331c07aa03b901e28199c0cea067303718094200fb003703428000c0d0e04eb03ae8138c020e073d039081c7c0e7e066b0010819ec198e08e30372801f407aa03b901e283b5c0cce067503398019c04a301cb0090c00141dc1007d8079800dc0d0a00030343813ac0cda003b035381c7c0e4208e30010800740e7a073f0335819ec198e070b076e81f540eba04e30083813c4007a0f4b0098801fc13b2006f068c8105406ca0071011c8076c0c760b9c8038c00dc024206848025c1c2c0e42071f02c4816140fce068b00fb806f40425003d833681a1c0cf2073d039f819ac0e82066903a182dfc15f20721038f8030c01a200b303398229c0f6a032702b7833fc091e033701cd80e44071e03e3067640076006e0685000181a1c09c604eb03ae800840cf6017b00388007400fa00a0800ec012c0ce6003d0345801c405fe001d0001800dc0d0a08e30343813ac04a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf4504a781a9c01ba0d1b03da819cc18ce0ecb02bf80dfc0abe039300a4810241b6a0181800d80e9a027b0021000181ce4006e06850037801c40a620e7f027581d741d0206b103358138c09ba067d027a82c640a0a066f0083819ec0e8a066703a481a0c0396071f0390837340d92073d039f8331c11c6066505f981ca40e5e015500348387c028a) (ReplayFast.packedGroup 1 0x6f826e819b4020e006f033e801c40a620505027a83a041cfe066f07d782c640d62013d00ae821fc1e96))))
def a4 : List (Nat × Nat) := [(1,0xe9060828011607d), (14,0xe606b82f81700b705902b81500a204300d805e029), (30,0x8003901aa0c105c02a014008b03c0104072024), (37,0x2c00f907b838016e08b0400184092020), (55,0x7c83c41d20e406803201820b0054028814209e04e022c10c08403e81a00b00500248080032008), (56,0xec074832011604c), (62,0x8003e41e60d706a82e0132078), (76,0x10007c83d01e60b804c822c0f0056), (144,0x11804c016006e0350100064010005), (159,0x2900e906402e013208b03c0184098007), (185,0x14e06701fc0c2050027812405e007), (190,0x14807483741a00c805c02c013208b03c0170058005), (192,0xf605f02e016e0b201b006402e007), (207,0xa403200d006102b8140092007), (296,0x8c03e41820b90458184092005), (340,0x2000e9068032017e0b6058022c09c03e), (348,0x3f01ea0e406a034c168074), (350,0x1d60e9068032011604e), (358,0x6c035c1700b70500264128018), (363,0x29c0ce057021810807f030814009e046), (365,0x7e03e41ea0e406a034c16807d), (405,0x8003f01820b805a02c01580a8050022c0d806801e00b4018008), (434,0xf906e03541880b504a01840b2054), (448,0xd805c02dc14009904a022c0ac018), (469,0xa404b41b00c805c02dc14009904581a00c204401c8090018005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb30068819cc0f6a08a7078d8161412fa0a31052f810ec096d008d8358819dc0cda06f5039081c7c11da073d039f819ac198e012b069183464011a009103da8269400c2058503f38065c0bb2014501028240a03a700370342819c40ea2052107404066600de0021033d81c1400060677039e81c840e3e073f03358331c006e0685047181cb40e56019904768074c0ce20751029083a041c860377027583c840cea0d190343802dc1eee080f00b183a3a03a70721038f8066411da0003033b81bac009e01e30139819b403a606728139c19dc0e42071f06a7820f203a70003033b81bac0e42071f00cc823b4009e01e3003781ac40042067b038281cf40e7e066b0663800dc0d0a08e3033c81d040cd2074305bf82be403a606ab0079820d4170608c904828376401a200d5074781ed40d0e08a702c2813c401ee0cff02d281f540ad20d1701db4078e00060677001b81a1409d60f1506ec81a1a03a7066f001b81a140eae0e4d0282814240ee20003033b81bac00de06b1039081c7c033208ed0010819ec0e0a073d039f819ac198e08e300e981aa402760b8304668054c14ca015700508079403d6015103ef81f5419be068080e9c00dc0d0a066f03ab839340ee2054306ff81c840e3e019904768013c000606770375801bc0042067b038281cf40e7e066b06638238c18ce01d300ae83a3c197e0f77009c81a1c0faa0b23007b833fc1396066704e8819d203a70721033581cf40e3e073f0633800dc0d0a066f03ab839340a8a054306ff8066411da006f0010819ec0e0a0003033b8331c11c6067903a0819a40e860b7f057c823c4161e07b506ec803440d0e08a70594838d41cd60dfd02528074a03c309a903f34013e000606770375801bc0042067b038281cf40e42071f039f819ac198e003703428238c0262016304e483a3c0d5606a907bb819bc18ce068703ab832fc09d604e30278803dc0272066d056683a140faa004f03da813dc130a0b2504e5819ca0333006f0001819dc0e7a0721038f81cfc0cd60021033d8331c006e0685047181cb40e5201990790803cc01da00f90336819bc0ce606f503ab8393406d60531049683a0403c2013104e48018c0d520fa480f0c000c0cee01990790800dc0d0a00f3033781d5c01da06730726814c41d02010902a1837fc0cda06f50037800840cf60705039e81c840e3e073f03358331c11c6067903a0819a40e860b7f057c821bc1c320dd9005980354114e068703da82ca41c660dfd02528126403a707e704d481a0a0333006f0010819ec0e0a0003033b81cf40e42071f039f819ac198e003703428238c03320e8f00b18219c0ce2075100e9807840dea066d027583c5c0d0e0dd9040740786006e0685033b8219c0ce20751039081c7c1e3e012507408353c0a620e4d03394074e0cee01630433819c402ba071f0390819ac0cca0bf3035581bc410fe0f1f0094824140d5e066d068c81ed4110e0ee701a4824520333006f0001819dc0e7a0721038f81cfc0cd60021033d8331c006e068507bb81a1c09d604e3033681bd403a60199029c815141d0201e107424074e0cee073d039081c7c0e7e066b066381d5c0ea201e303374066600060677001b81a140042067b07bb81a1c09d6066d037a8138c00de073d039081c7c0e7e066b06638074c0a62019907428078e0fca01e18355801ea03a70021033d83ddc0d0e00f70001819dc006e06850275819b40dea04f1003781cf40e42071f039f819ac198e08e302ab83a0410ce007b009881aac0d5208f103378319c0f6a04f7065880f0c16520d4f0719819ca03330021033d83ddc0d0e00f70001819dc006e06850275819b40dea04f10271801bc0e7a0721038f81cfc0cd60cc70471814c40a420e85073d81aac0ce6007b066b804d6076a0e30807bc1c840e3e0491055881f5200f709c90433401be0042067b03828000c0cee073d039081c7c0e7e066b0663800dc0d0a08e3033282fcc0fc20763071e80a0c0a6e0531029d814940d1607e50180804240dd6006d003783ddc0d0e04eb0271819b41d0a02390355803dc02520d330098804cc0d5a0887001d824540102007a807bc3ddc0d0e030103b181c140cf2073d039f819ac0e82066903a182dfc15f20721038f81b240dca06e1036e81b5c0fbe08a704548126c1cd6097d04558255c027608ad03f381a340376089503ea82c0c1c5a0a990692401be00060677001b81a140e3e0021039081f840ec60e3d0298814ec00da052503f281bac0506068b008480c040a4e0537015e81cf40e7e066b033d8331c11c6067903a0819a40e860b7f057c801bc10ce080f036481b940dc20dd903e381f7c114e0981034382bd407c2049906a782ca4089608f10339838cc0f69006f838f81c840fca067b038281cf40e7e066b0663804d402c6047500a9819b402760f568036c1cb40e520721038f803cc14410003839e81c840e3e073f0335800840cf60cc7001b81a1411c6075d000181b240e72074903a281a0c1b9a066700e5801bc0d0e030f007b801b4035602b301128216c02a60e8f0339804ec01620e7f063381f940a6201950726803a60d5600a28036c00840cf6000303a28199c0e92068300e581ce400de06870187803dc0e3e072106e681b24006e068503ae81cf40e7e066b06638238c0cca0bf3039481cbc0cfa0fad0038814c40a0a04f5073f819bc00da0069070f81f54110e0f2b04c681a9c087e01e306f28086c1dc2003103da803740cda0b070053c1ac4014706e70467401b60e920683034380c3c0e8a066700e581b240e7a0721038f81cfc0cd60cc7057c819e40cd2074303a08056c0562022506f281e5c14c201d300f0807f403fe08ed0450839b415fe089d058d822b411320897034682c74113608950451822940d1e00e9009e819d4018202a3041c82c2400660273015f80a24014600a705d8801b411b1013d85928267200df0021033d8000c0e8a066703a481a0c0396071f0390837340e7206c9001b81a140eba073d039f819ac198e08e302758138c00dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3010476800dc0d0a03110343813ac03a6004f033681bd4062a07df03b68137401f603170037800840cf60705039e81cfc0cd60cc70471819940aae009100958348c011a0d1903da8215c134a058503f3817741d560b2903c980ea4074203c103cd8199a0123066d039081c7c0fbe0687033b819e40e7a073f033581d040cd2074305bf82be41a9e) (ReplayFast.packedGroup 1 0x2460d560b8303f483a6411e20e2703da819cc011b03b507194013e0e42071f0001819dc0332))))
def a5 : List (Nat × Nat) := [(1,0x74830411607d), (39,0x3b81d20b004581f409a020), (54,0x1d80b004581f408203d), (55,0xe904581f409c04d), (61,0x6002000fe04f02481040780300178080018008), (70,0x4001f20f306c02dc16a078), (72,0x4001f20f307083201800a80458218108078034014009e04d02080c005e02d014808001c008), (81,0xb0814005e02d0100038018008), (83,0xb0814009e02f0168080018008), (116,0xb0814009a02f016808001c008), (123,0x7c8364116059), (154,0x4001f20f107783a41b00b705a82bc144078), (158,0x2000ff07703a81c80de06082dc14407e), (204,0x1d208b04001f409a020), (233,0xff07482a011602e), (240,0x1c00d6064021810808003401840b00500278124040008), (241,0xa003a415208b04001f4060020), (313,0x14006002a011608003e80d4060020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3f039f81cf403c500fb839081c7c0cd60d3f00278058c026200030477800dc0d0a08e3039f81cf40dfe019107bb82a8c1f36042f07d9803ec1d4a01e38355800ec19b6087a80c8c1bfc0e42071f0335834fc009e016300988000c11de003703428238c0d0e04e90278801c41f3600f7007d8155c1d4a06ab07498389c139207b50339804d40ce100fb839081c7c0eae0751033782cfc0fc9004f80b1804c40e3e07210001823bc006e06850471819ac0a8e053102a28140409fe066f033e81aac0042066d0740834fc02020dd90343813a40cf609c9073f400860e3e07210001823bc006e0685027f819f40a8a05310471813ac09da0687033d839fc1eee070507cd4000e006e0685047181cfc0e42071f039e819ac0042067b06638000c0cee004f033e801c40ece050702a3814c40a0a0e7f033781bfc01e606f1007d819b409d6068707bb8376402fa0c3f00b1804fc1c3e0c6680bec19e40e7a073f033581d040cd2074305bf82be40d9206e105798229a027f06a700998058c136a0072807dc000c0cee004f033e800dc0d0a00210038814140cde06f1033d81d9c0a620e7f037f8151c0a0e073d039081c7c0e7e066b06638199417e600fb034181b9402fa0e810358804fc110e06a7046883bf2027f0021001b81a14009e067d03b3801c40a620e7f02a3805f41d0206b10001819dc01f60683037280c540cf606ff0282819bc0a8604f5039e81c840e3e073f03358331c11c6067903a0819a40e860b7f057c805240322068705948078c02aa019f00e58070c039a0681045381f541bfa013f07a880f04190d01e38343819dc0d0606e5018a81bc401e6073d039081c7c0e7e066b0663819e40e82066903a182dfc15f20163011283664120a027306f08034401aa07b5033981f54114e048f0719406460042003703428013c0cfa07670038814c41cfe054700be83a040d620003033b803ec0d0606e5018a814140cde06f1033d81bfc0e7a0721038f81cfc0cd60cc7047183ddc1bb20d99070f405f600060677007d81a0c0dca03150027819f4006e06850010801c40a0a066f037881d9c0a620e7f02a381cf40e42071f039f819ac0cf60cc704718199417e604eb01a88078c0d0e0f9100b1827241eee0190807dc000c0cee004f033e800dc0d0a00210038814140cde06f103b3814c41cfe0547039e81c840e3e073f0335819ec198e08e3033282fcc01f6066703708034402fa04eb01a881a1c1f220f77061f8058c13920191870f83a5a02fb0003033b803ec0cce00d103708013c0cfa003703428008400e20505033781bc40cf607670298839fc0dfe054302a381cf40e42071f039f819ac198e08e3074081ac40202013103f483864187e06a7068c804240d0e0c6704768052412da09a50340404060e3e072103358199417e60c8c807dc000c0cee004f033e800dc0d0a00210038814140cde06f100798150c0a620547027a8141c0ece073d039081c7c0e7e066b033d8331c11c607470735837ec0d4e0efd001d83a041ab6007f055182a94161a0673034381ed401aa04990037c38cc1651004f8001819dc0e7a0721038f81cfc0cd60021033d8331c006e06850471819e40e82066903a182dfc15f2070500378013c0d9206b5036181b940dc206dd036b81f7c114e08a903b6837ec1156066d045681a34112a00fb03388074c0ea2068b066b83a040a6e0bf702928386c02fa0d190088804041dce08a504d382c74032e089904af8064202fb0003033b800dc0d0a00fb033881d440e42071f002781b940fbe076d0364819e40e7a073f033581d040cd2074305bf82be40dc208a706fd83a040a62006d00e981a2c00de0537070d82fdc0dae06dd0454822ac115a068d044a82c0c06020cd7033681b0c0042067b03828331c11c602e7017880bb405e60e25040783a3c0ce60dd9006a812741c620686807dc19a40cd60003033b8013c0dae073f039e82be40dba08a90455822b40d1a0895001b81a140e42071f037281f7c0eda06c9033c81d040e860b7f03708229c1bf6066d073581b0c0d72006f007d81a2c06020b0300848094c02fa054f03ab8386c01220199817780b9a02fb006f007d81a2c04a60003033b804240e8207430334819ac009e06d7039f81cf415f206dd0454822ac115a068d044a819e4160603010010819ec0e3e0721037281f7c16fe06e10453839ac02760037034281db40d920dfb033681b0c0e0a0cc70471806641d1e015707bb8127402a206870340813c412fa0e1b052f80b9c05e202f901768389411e2067303da80ecc1b26017d02b48345c0fe50199802781b24006e0685039081c7c00060677037281f7c0eda07c70037803ec0d160253008481d040e860669033581b5c0e7e073d057c81b74115208ab045681a34112a0679058180c0416fe06e10453837ec0cda0e6b036181ae40042067b06638238c02c602f300bd8057402be0e25065e825cc05ce08f10048819cc0d02093d070d81ed408fe032f02ca8136408d60543052f81dfc02960b150726818fc05f500fb8010819ec0e3e07210001819dc009e06e503ef819e40e7a073f033581d040cd2074305bf82be40dc208a70735804ec006e068503b681b241bf6066d036181ae400de070506638238c0bd60b8d03f38051402ae02b100bd8066c02ba015f004881d5c01f6068707bb8376406220aa3054f80a8c0086003b0339809d404f20b4f03ea81dc40a120505024480c9c02d60b130414403ee0eae014502f581db40e0a049904be8273c17da0a5f06b9835b40aae043b05ce402460cde0239077e4013e00de0021033d81c1400060677039e81c840e3e073f03358331c006e068504718066406220301018a81a1c11da07df0275819b40dea01d303588013c0e6e07570337808e40d560b83046883a3c1d320efd0406839ac1d7207e68027c01bc0e42071f0001819dc033203010476800dc0d0a03110343813ac03a606b1033681bd409c6031503ef80c5c0042067b038281cf40e7e066b06638238c009e05310595802441d09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa85027481f54084a068300ec81a1c088e0f8d05fe83e5c1d9900fb839081c7c0cd60d3f00278088c026200030477800dc0d0a08e3039481cbc01f607b3027481a1c1a7a0dd907af8017c125a020500808064403a60f9d05c782a140d1607d50341807641a150205838f81c84000608ef001b81a140e5201e38619819ba032306fd039081c7c0cd6) (ReplayFast.packedGroup 0 0x129c10f4171e))))
def a6 : List (Nat × Nat) := [(1,0x3a411607d), (16,0x14807683a415208b), (39,0x5041da0e90458104060020), (55,0x4001f20f107503a41b00b805b82d4144078), (72,0x2580ac04581f409a04101800a4018005), (125,0x5041d20d006002a011604f02080c0052020), (128,0x2500a804581a007003001780b4052008), (159,0x14106402b00d806802c014009203c01800b4010005), (190,0x1a00b00458104050021), (200,0x141045813c09a03001680a404a020), (204,0x9683f810007f03d01b80bc03e), (241,0x3f41e20b5052023011602c), (258,0xe905a829011602c), (297,0x5801fa0f107603a41a80d006783341940c9060023811808b043021009c04c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68b078b8055402c602b1009680a94054600fd051080a1c0ac60b2702e4803ac0f6a01df03c9819cc07620aaf01c981d2406aa07c680aac19ec0e0a073d039081c7c0e7e066b06638000c11de003703428238c1f1e0f79034083cdc04250139838f81c84000608ef07c9800dc0d0a0dd902fc81d7411c6073f039581cf40e5e066b010e80884044a0f4b0276819ec00e20cc7038283a3c02a6015503f0802c402760763043983714088a07e5063381a2c0a4e06a103518013e1e2e0092800dc1c7c0e4200030477800dc0d0a08e300278006c0cda030f01d4804e40cfa007103b3813a4171e0687034183764063a0253010e83a4c057a07b48129c00dc0d0a0071027481a1c1a7a071f03908000c11de067d03b382e3c0d060729039782a1404a6070105a540af60e42071f0335819b41a7e003703428238c0202067103a883c420273001b018780ea40e42071f0335819b41a7e00030477800dc0d0a08e3033c81cf40e7e0741033481d0c16fe0af90355804e41bb20d4f00598034401aa0687033981ed4114e04e90278815a40cf6070501e18113c1c660d93021f82ca40fce073b03a883e3c057a0af103f24113e006e06850274819ec0e0a08e3039081c7c0906048f024c81f9c0faa068307c78075c044a021700fb807d406a608ec821fc0f0c006e06850343813a40cf60705038f81c84000608ef02b4813c409ba04e30471819ac1c660d9302d282ca40fce058507c781a2c044a043f0185807dc00960ad305be8077c0f1a0822821fc1a2c0e3e07210001823bc006e0685039f81d0c0cd607df03b681d1c17ae0415864b8135207870037034281a1c09d2067b038f81c84000608ef02b4813c401ee0d9303f3806f4037607df01a8c2e140fa90139800d80c3c0752004f038f81c84000608ef001b81a1411c60351009c80ecc0ce201d303a881a2c1d02053701e180874082a068301858049414c20ddf050c803d41f2e07d500ef81a1c085f056702e2410560036030f01d4819b40e42071f03358199417e60139035580d441a7e003703428238c076603c303f481abc110e003b00ae8019c0ce2075107408145c0a6e053900e98335c0d16004f0001823bc08120f810182813941cb201250333803d41b1a0a2b059341026006e0685029b81c7c0e42000304778238c0cd6068702748138c1ed60b29033d82cb40ab60bef02d280ed40782067301ffc00140ccd03c3801b81a140036067103a883a040a6e066b03908074c19ae068b038f819b41a7e004f0001823bc11c60f5f078880c140616068703ef83dac026903b3835880e820753071f03908000c11de00370342819bc0eae0ea481d0c1c840e3e066b0336834fc0d5607e9008040816006e0685033881d440a4a0e80809cc006c06a2030f039081c7c0cd6066d069f8013c006e068503f081d8c040a021d00ae804e40d060353034583e1c1c8e03578292819c206a70037034281c840e3e07e103b180a0c0a3e04e9034380c741f110139801b81a140e42071f03f081d8c000608ef0471817dc0456068b05ec81f94188206870274819ec1ef20f2f03ea804e41d6e0157077f81a0206a3066d001b81a1411c60721038f81b340e0e06fd038281f7c0fc207b3066c8081409d207e7015681a1c1a7a022b034580d26060a090e8115c1c840e3e022b03f040c3e0e42071f03358006c0cda0d3f00278000c11de003703428238c0a8e053102a28140409fe0e810337819f40d560289027481a1c1bb201010620823b4057e0707037e83d740fbd02bf810e81fa40d620f8907ae80c740d050289839081c7c0cd6066d069f800dc0d0a000304778140c0a0208e30337813fc0cfa06ab06ad819cc0a8e05310740813cc0a8a0543033d839fc0e0a06b105c181fa41d1e0101047883ddc01aa07b5034382ca401ee0e32800dc1c7c0e4200030477800dc0d0a04ed000d819f409fe0070800dc1c7c0e4200030477800dc0d0a004f03ad813ac0d0e0dd9017d823b40bc604e70270819ac1642073d039f813b40cf60cc7033282fcc0e5a072b038280a2402f6001b0298815140a020503059b839fc0cde06ab043f82e0c032a067101bb8221c1a32013b009582bb4138a00f5033981f7c0ac20161847f8171a0037004f01448058402b600370342813b40cf60705039081c7c0eb604eb03438376405f608ed039e81cfc0cd60cc7069e8139c000608ef039681ca4057e076d05be831340a260523017781f940d6606ab0354828b414420c67073580d3406a6012b05c48199c0f6a0033000d80bfe164a0878817dc3c5c05f30305009340bbe0e7a0721038f81cfc0cd6067b06638000c11de0037034280a0c189a0e9c815fc013c05120225001b81a1409da067b0382813ac0d0e0dd9069e81d6c09ce04e1038f81c84000608ef039681ca40cd60683018e82abc138a012500eb83c5c144207d50476803d405670b2102f1826e2051300370342813b40cf60705039e81c840e3e073f03358331c09d6068706ec834f40eb6000304778238c1d1e0f7903f081a0c0ec609c50141803ee1e2e068a8027c1c7c0e4200030477800dc0d0a08e3039f81cf40cd6016301118013c01f6066d0275813b40d0e067b0038834f4198e070500aa8054c1ef2013b03418319c155e02798350805a602d2087a807dc013c02c6071f03908000c11de003703428238c0e7e072d039481cf40cd60d3f007d813ac09da075b01ab81a1c0cf600710516834f40e0a06ab00aa8054c1f16087a807dc1c840e3e066b069f8013c000608ef001b81a1401f6073b029c81d8c0ece076b075283a040cfe067d059f819ea01f70131001b81a140e7e0721038f81d040cd600fb03f083dfc040a0dd906a7802cc01aa0687033981ed409d204e3073f80a0c057a0525034582ca4165a07e5042b8042406fe040301d4408160e42071f0335834fc000608ef001b81a1411c60f5f002f80184125a02050749804040f6a067101a481d440a4a0f908129c1c840e3e07e10001823bc006e0685039581ca40e5e067d0038839e404a5) (ReplayFast.packedGroup 2 0x8ef07c9837640bf2075d0471808841d1e0163015880a8c057a08ed05ad832d405de056303558172407d2066e815ec0c740e3e0721047783e4c1e2e0d0b0530804b403be06490129c03f40b890221801b81a1409da0071033d81c1409ce04e1027580c7400360139038f81c84000608ef07c9837640bf2075d047181cb40e52066b03f080d4c17ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x76d033f8084c13520a610747807fc0d0208ed015882004057b0b5b02ef40886006e06850276801c40cf60705039e81c840e3e073f03358331c09d6031d000d804e40006) (ReplayFast.packedGroup 0 0x7fe198e07050110814e40ec6))))
def a7 : List (Nat × Nat) := [(13,0x1d20c00458104060020), (39,0x9702c015c0a904581fc0dc04101800bc04c00e), (125,0x1fc0b0054822c08203f), (156,0xb083b01d20c104581e4082030), (170,0x1600a403a41a00c804582000fe06102c013809a020), (176,0x14c08003f41f40f407082f00f806c028013408800c), (180,0x14102e814009a045018008001c008), (255,0x16008003f41e20ec07483201520a204f027011608604202000f2068030816009a04902080e0060020), (258,0xe906782a011602e), (277,0xff078838411604e), (297,0x10007e83d01d80dc06081f008203d), (316,0x28205d028013408e0450180080010007), (324,0x7683a41900a80458104060020), (345,0x1fe0fd07883b01cc0e406a82f014407c), (350,0x4001fe0fd07b03c41dc0e906f02a414407e), (351,0x12907f83b81a008b03c81400820300178080018008), (375,0x5241fe0ec074834019008b028010404000c), (380,0x14006001fc0f204101f00e0060020), (381,0x5001800b0054822c0fe07902080e0060020), (383,0x1fe0ea07202e016e0a6051025807e036), (420,0x17807c01fc0f206802c015c082038), (424,0x7e83c41c209904302100c0054), (427,0xf1077833c11602e), (464,0x2a0116068028013407003001780b404000e), (468,0xec07482a011602c), (473,0x2a0116068028013c09a03801800bc05a020), (481,0x3a416e0b504c822c0f0059), (511,0x9804580d402a005), (516,0x4a41de0ea074838416e08b03c014009a0380120080010005), (522,0x8003f81c20da06c03581a00ce05002780fe060), (535,0x8003f41f20ec06e035417807c), (543,0xec07483601700b705a82c013208b03c0134082020), (551,0xf9074836413208b02c0134082020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68702748296c19dd03b9801b81a140e42071f000d81f3c0eba00030477817e40d6207e1043981a2c172201550336819ac0cca0bf303568221c007600e502ab814540d56008103e3834fc121a03e5033980fa4177207d501dd80c3c0d0e03b9020440c3e043a0721038f819ac02aa066d069f8000c11de001b03e7800dc0d0a075d05c883e4c04fa0019018180c3a08130037034281c840e3e07e1028a8000c11de08e3033581a1c081204e3059683b64153903bb838f81c84000608ef001b81a140cf2073d039f819ac0e82066903a182dfc15f203bb006580334114e068702478138c165a0a9c81f4c00dc0d0a0721038f81ac40fc2051503358199417e606ad0443819b41a7e00030477817e411c60679039e81cfc0e82066903a182dfc15f20f4b04a782a7c077608a7034381c9409c60b290596809f40ab600f702d2402060e42071f0335819b41a7e00030477800dc0d0a001b03e7817e40eba08e3033282fcc02ba015f043f83d2c083606ad0443800ec122a0057004081ed4121a03e907a04106e006e0685047181c840e3e07cf07a5819b4000608ef02fc819ac0cca0bf30338808140cfe06af04438245400ae07b501dd8256202ab071f03908000c11de001b03e7800dc0d0a075d05c881aac01ca05f902ab8238c0cd6066505f981cfc0e7a04eb027681a1c0cf60f93066381c1401fa0667020d802c40fca015503a483de40f8e0ad500ad821fc06b20673035683dbc13f2088680aac00dc0d0a04ed007281c840e3e001b03e781d74000608ef02fc8155c172206ab033d81c1408360283034581cf40e7e066b0663813ac0d0e0f93034180c0c087e027d046780552087f00370342813b401ca0721038f8006c0f9e075d0001823bc0bf2055705c881aac0cf60705020d80a0c0d1604eb034381a0c060600b103f2803f40cce073d039f819ac198e0f9302738199417e60225043f808440d5a01df044382c9c027603e50339810a6000a0b92820dc00dc0d0a0721038f8006c0f9e00e5007e8199c0e7a073f0335813b40cf60cc70001823bc09d6068707c981d7411c6066505f983e6c02b602b1043f81abc0d620887033882c1c0a420675034583b84121200050181819cc0fbe028983a482b5201fb074506fd40396006e0685039081c7c003607cf03ae8000c11de08e303358199417e6073f039e81ce40d9a076302a281db40ece076b033f81a0c0cfa067b0663803940d0e0f93074780ac401fa0ad5033982e440d56087f035781ac4110e0f99009d82e4c000a0927018182e92025b03e901b3403f6006e0685047181b340e7a0721038f81cfc0cd6076b033d8331c0ec6067f03b3819f4000608ef000d81f3c01ca068707c983a3c0a8a053903ae83a0415c603a88072c1cf40e42071f039f819ac006e068503b5819ec198e0767033e81db40d060763033f815140a7206cd039c8006c0f9e075d0001823bc11c604eb0574819b41d0203a9033980ecc0d6206ab0065821fc1d1e0d0d007b806f40faa0f4d03404006e006e0685000d81d7401fa06870275804b40a7207630740803940cfd012d801b81a1401fa06870275813a405120071033681c7c0e42000304778006c0bf2075d03358155c025a00e503388074c0a2e0529034582ca4081a00f7022783c2408b5040d801b81a140eba06870275813a40816071f03908000c11de055b033d819b40bf205a502be815fc0fce067500ff802cc08b5040b839081c7c07aa040d01a9c33bc0f8d01ff839081c7c037a01bb03ef8201c0fa900e5801b81a1401fa06870275813a40512007101d481aac0cf60705039081c7c0cd6066d069f8006c0eba08e3033c81cf40e7e0741033481d0c16fe0af905c180ecc1d1e00e500598030c01a200f703da819cc087e08a68096c00dc0d0a00fd0343813ac09d20289000d81d740e3e07210001823bc0bf2055701d4801c40cda04dd02718238c0cf2073d039f819ac0e82066903a182dfc15f207e1005880a0c040a0bd7029381a2c0ab60109009683d2c1e8e0e930072803440f6a08a7071980f0c089d012d833d81c140e42071f0335834fc0d0e066505f98019c012e015d0225825c401ee0887009d8055c02a2068102be83bfc0b4a02510341403f6006e0685000d81d740e3e07210001823bc11c6072b03978376401fa053102a28140409fe066f033e804b409d204ed00d483d2c1d02066700ff80bbe0e0e06fd03ef81f840e920445021481f1a03ff02ad039081c7c0cd6066d069f81aac0e56072f01d980afc0fc20afb034581f9c027303050489404b60e3e07210001823bc006e0685027f819f40a02066f0355815140a62001b03ae81cfc0e5a072b039e819ac0cf60289073f8331c0e0a002105c1819c41f22037701a78102c0f8d00fd838f81c84000608ef000d83e4c006e068506ec81d7411c6066b033282fcc0e5a0729009c81f7c0eda074905c781f1c0d4a0019033d81c141ef2016300ad80ac402ba0f4b0275837ec130203550018800cc145a06ab043f80bbc0d3e068b044383c5c060a0909000280024025a02a303da819cc01fa01d984738253200330037034281d740e42071f03ef81db40e9207c703528000c11de0b8f07c98238c0e7e073d0335813b4188e01a907a580ea40cce00670355800cc1b1a0c67034f800640fd20681037e833620273001b009c81c7c0e420003047783e4c006e068506ec817e40eba08e3039581ca40e5e066b018e807fc0cda0f4b01d4834fc061e067d003881d9c1742043d05c782a140aae07d5021280764169607f1038081f84088e04c5076840c3e02ba0067038f81c84000608ef07c9800dc0d0a05f903ae819ac0cca0bf3038381aac0fd20221013e81394035206670018800cc0d3e088706c6800140faa067305a480f94164d027d838f81c84000608ef001b81a140bf2075d0471819ac0cca0bf3033d8065408350221801b81a1411c6076303b5809f203ff031d000d804e40e3e07210001823bc1f2600370342837640bf208e3039f81cf40cd604ed033d807fc00e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe10521402660e42071f0335819b41a7e00030477800dc0d0a05f90343813a41652067b0677809f40ab603d5007b807fc013103b9838f81c84000608ef000d81f3c006e068503ae82e440d5601550040803940f8e066d02fc8238c0cd6066505f981cfc0e8206b1035681f84110e0bd9043981a2c0772067500268042c122a04010208802fc061e) (ReplayFast.packedGroup 0 0x998040803940f8e066d02fc8155c0772067100e98106c0a2e068b004c80c3c1ee6))))
def a8 : List (Nat × Nat) := [(12,0x1d80e9064830411607903000e0060020), (13,0xe90458104060020), (64,0x2920e9054028011605001800b404000c), (76,0x7e83c41d80e906082c01500a004582181080700280134080030016808001e00c), (114,0xe9068822c060020), (126,0x1e20d006082a413208b), (150,0x7e83b01820b005682a811802c), (156,0x17807c01fc0f206802b8104070019), (170,0x3b01d20a90458134060020), (236,0x5e02dc16a0a404a01e40ea034), (255,0x7e83601a00c104581640ae049), (272,0xa403a41a208b02c014009a008), (318,0x2900e90640304116058028013401e008), (324,0x3f41e20e106082d4152040), (375,0xee07483401940c906082c011c08b04302100a204d), (391,0x14809483b01d208b03f81e40a004d01c00c004000f), (425,0xd006402c01500a004c022c10c084), (517,0xf906803201820b905802a0116041), (518,0x3cc1d20d8068030411607f03c01b809a041), (532,0xa482100880350168064010005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3900418070c0faa0a9d003e8162416520675063980aa40a2e051905124020e003206bd035c81c7c0e420003047781f7c100e0e6b003cc2a040fa90021800d80ea40cda0019036281b0c0d7a071f03908000c11de003703428238c0cf2073d039f819ac0e82066903a182dfc15f2053903b181db40ece076b02a683a040cfe0683033e819ec0dca06e303e78229c00420687027180f541d12007901108343401ee01bd010781f540d020a9d07a683cc405da0f4a803cc1c7c0e420003047780064006e068503b681a0c0dca07cf033c81cf40e7e066b03a0819a40e860b7f057c81b8c114e002103438296407da03d5000d819b416e60673001c81dac0cf60763033f814e41d02054d036181ad40d7a06b904718066c02ba015f07a1826141d2a007903da83b2c0106068b04df82a341d210021839081c7c00320037034281db40d0606e503e78000c11de0679039e81cfc0cd60741033481d0c16fe0af903718229c16e6067303b5819ec0ece067d000d819b40d8a06c3035e8238c1eee00cd0110805741e95001b800c81b140d7a06c9038f81c84000608ef001b81a1411c60679039e81cfc0cd60741033481d0c16fe0af90275813b40eb60687033d83ddc00360071001081cd40ec6076d02a6808840cfe0683015881b940dc607cf045382b5407a20673020882e9403f6030305268249c0faa028704058200c017f0e9103da40086003600370342813b40cf604eb034383ddc0eb604e70270800640d8a06c9038f81c84000608ef047181cfc0e5a072903a1819ac0f8e0dfb04c080d5406b206e10371828b40f9e07df02fc82b5408220b7d07bc83dbc0ce602f3015883dd40faa07d10146812ac08e60b5103f381a2c192e080b05fb8347c040e0bd7015380b8c0b5a0bb2800dc00dc0d0a04ed033d813ac0d0e0f7703ad800640d8606b9036481c7c0e420003047781cfc0e7a066b02988150c0a8a05010281800841cfe07c703378057c036e098101ac81b840dc607cf03ef82b54082207bb0339816fc07da04d3026b801cc08e20e15002281f9c18ce080b04a3400660e3e07210001823bc006e0685047181cb40e56001903658006c09d604ed027081a1c0cf60f77005f814c40a8a05010010819bc056206f1037381f3c0ce20b0701bc803f406ee0675047580d3c1b3e066703e381a2c12120749018181a0a017f0037034280064003604ed033d813ac0d0e0f77027081b1c0d9606bf038f81c84000608ef047181cb40e560071005f81bc40dce07cf0338817e401620e8f0158803040e72053903b683e6415aa037901bb81a0c0ce608eb06cf8249c0606068a8060c00dc0d0a08e3000c81b1c0d7e001b0276819ec09d6068707bb801c4017e06e7033881b2c0e3e07210001823bc0de207cf02fc802c41d1e019b01588056c160e067505ec81adc0cd6066505f9803f40aae0c4d0333826ac0a52068b006082424110e0a8d0181836340d0207df03ea8033e0e9200cb823981f42017f003703428006c09da067b027581a1c1eee06c7036581c7c0e42000304778238c0e5a072b0394819bc06ce08f9051682e4407ea067301a6819dc018e06eb033883e441f42037b0292814e40d160d19033f80c141a6a0f9a800dc1b2c0e3e07210001823bc006e068503368041c0dde04fb0752400660e3e07210001823bc006e0685047181cfc0e52073d0397819ac003607cf03ae817e401ca0019033e83eb409fe0e8302ab82e3c087a0a85073c813a409da01a90341827c4082e04b50343819b40cce01c5069f803741e960d830033819cc1b560c6704d581ed4184a0ae5034580fdc07f60bf7064081f92003300e5001b81a140e42071f000d81f3c0eba000304778238c0e7e072d039581cf40cd600190298814040cde06ab005f813ac09da0021007e81a1c0cf60e7f01588199c1f260cc70382821fc0d620671058383e4406ee03fd033a80d3c0d16090903e380c0c0e9207de805fc00dc0d0a00190298803940e42071f000d81f3c0eba072b03978032c05de00e5001b81a140e42071f000d81f3c0eba00cb00d48199c0cd6066d069f8238c017e0f4b00338000c11de04e9034383e4c00620019026f82cdc02ea05310740814040cde0503027f8199417e6072b039780ecc074207e1035681114110e042502138001c0d36000903ea823d4096609b68065c02fc006e0685000c814c40e42071f000d81f3c0eba0e810001823bc0a02066f00728238c0cf60e7f038280eca017f0721038f819ac0cda0d3f001b81a14000608ef000c814041f5e0531000d81f3c0eba0e81033781aac09e605030072819e40e7a073f03a0819a40e860b7f057c802ec114e074500d482dcc07ae067b073f819cc0e0a06b105ef402ee0e3e07210001823bc006e0685033580374019600df005d81a1c0ce607b5059480f940ad2009981bf80e4a003300e5038f81c84000608ef001b81a14003607cf02fc81d740cca073d03358155c02aa066d000c81d140cce0099006e8032c01be00bb0343819cc0f6a03e504b7815a40b92078d059480dfc1c6603910228828f201330721038f8006c0f9e001903a481a0c0e0e07450333819ac02aa066d069f8000c11de0037034281d74172206ab047183d2c02ba07e9004c81a2c061e06870274819ec0396027c804cc1c7c0e4200030477800dc0d0a05f903ae8074c10e600818358819fa00330155033680394006e0685039081c7c003607cf03ae81f1c01020707038281ecc11c204e9033381a1c01ba00188040c1c840e3e066b00aa819b41a7e000304778006c0f9e0037034281d74172206ab0471802640fd20f4b0040802fc019e00df049740206006e0685047181c840e3e001b03e780554000608ef03ae82e440d56066b0336834fc013207e907a58020401ca07c7033c81cf40e7e0741033481d0c16fe0af903dd80f940ce60f43001c803340196098503da81a1c114e0ecb02748238402760153046a803dc03fe000f01c0402660e3e07210001823bc003607cf001b81a140eba0b910355805540131) (ReplayFast.packedGroup 2 0x20e0d7a06b9033580bb4010606e500898048c0fbe09950403820341cd604bf03ea81a2c00760b5f05fb8103405ce06730594816bc01bf03e50060c15a40b910083804b81c7c0e4200030477800841f260687007b800dc0d0a04e9033d807fc0d02001b000c81b240f8e0cef01ea801c40bf2055701d4819b40d86066b05748296c0ce6))
def a9 : List (Nat × Nat) := [(12,0x3a4116020), (13,0x3a415208b), (16,0xec074834416008b), (60,0x2520d4043021009a0350120030010005), (64,0x67022c05e00f), (65,0x25210007e83e41e20ef07603a41b00d706803041600a004c822c10c08403e01e00b204d02480b4052021), (76,0x7a03cc1780b805b82d4148034), (93,0x7503a41820a404580e4052019), (95,0x26412e08b04302100ac036), (96,0x8003f41f40f907602f016a07c), (101,0x3f41e20e106b8354140060), (103,0x3f41e20e106b8354182060), (111,0x8003f41f40f9076030416a07c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6850010815140a62002d033c81cf40e7e066b03a0819a40e860b7f057c800640072068303718229c03520e7f036481f1c11c2071f03908000c11de04ff033e8140c003606c503618238c012e0f4b00ba80574173a020d07cd4025e003206c9001b81a140042054503e3819e40e7a073f033581d040cd2074305bf82be40072068303718229c11c2071f03908000c11de04ff033e804ec005a007105b9819cc0a6201a9073f8005c0a02066f02818006c0cda06c5035c8238c019a03d7005781a1c17ba07b500af80eac01ee0f9a801cc005c00e2002d038f81c84000608ef001b81a14004204ff033e814040cde00190364815140f8e050302a1814c40036066d036181af40d7208e3001c8025c035208e105b9804ec0ce600ab07a5812c4153e03d706a581a1c0f760bdd024c816fc02be03ab06b5402ae003206c9001b81a140042054503e3800e4012e08e10016806a40e3e07210001823bc09fe067d028181b140d7a08e300ba80574173a0f790702808340f85002b836181af40d72002b06f44025e005a071f03908000c11de003703428008409fe067d000d814041f5e066f000c81b240a8a07c70279819b40d8608e30333833bc0dc600bb06238001c18710039800b801c4005a001b001b81a140e3e07210001823bc0042050107d7819bc003206c902a281f1c09e6050302a1819b40d8606bd035c8238c15f20669039f81cf40e82066b063383b2c1cd600630333833bc0156007f0371802ec122e04e90039801dc115a068701f681bec0d1a041304868225418e60675061480a1c012e0ba8800bc01c4005a0037034281c7c0e4200030477800840a02066f000c81b240a8a07c7000d814c41d020543033681b0c0d7a08e3039f81cf40cd6003b001c8319c1d960673057482dcc07ca09a303438199c19de090d0639803340dc609e9033a81f7c01560ab9000b81a04013f0a8b004bc2ad411d900718016800dc0d0a071f03908000c11de00210280819bc0a06001b0336800640d7a06b90471819e40e7a073f033581d040cd2074305bf82be40dca06e1008f8046c1ab607df045382c340ce60ef10735400b60e3e07210001823bc006e06850010813fc0cfa05010337800640d92054503e38140c0a86001b033681b140d720679039e81cfc0cd60741033481d0c16fe0af9033b81b940dc207df0453839641cd608e1009d800ec0106006900bd81a1c11fe097c8010c006c0cda0019036181af40d7206c9038f81c84000608ef001b81a1411c60679039e81cfc0cd60741033481d0c16fe0af901d4800840f8e002d033b81b940dc207df0453817dc16fa0b8f05c2839641cd608e103be81f540276003b003481a1c09c60499004180574154e0071002f83a4c0ce608ed006a81ed41c660bd08038c00640dca0037034281b240e42071f03ef819e40e7a073f033581d040cd2074305bf82be40dc208a70343837cc17ee05d500384020e003206770372800dc0d0a06c9039081c7c0fbe0679039e81cfc0cd60741033481d0c16fe0af903708229c0036066d0735800ec00d2068706f981264000608ef05c281f540bee06c5035e81ae411c60f79075b81a0401060bef0540800440ce6056901e68169408d203368041c19e40e7a073f033581d040cd2074305bf82be40032067703708229c0036066d036181af4006e0685047181c840e3e0e270749819cc078607b48038c1c840e3e0019037281f7c006e06850364819e40e7a073f033581d040cd2074305bf82be40dc208a70343837cc127a0499000d819b41cd6003b0001823bc170a07d502fb81b0c0d7a06b9047180bcc02ba0aa7002f83a4c0ce600d5008e804440f6a05690172816340b490069839081c7c003206e503ef8006c0cda06c5035e8000c11de003703428238c1546015d07c0400b60042071f03908000c11de00370342817e40aae002d034582fdc00d1002d800c800b40cce06e3001081b240f8e0721038f8006c19de04310001823bc0fbe07c3021683ecc1e5a00370342820b4188e04e503708025c0d0e00cd00418027c032e017502fc8155c0efa03a9033681b140cd6066505f9819e40cd2066303988074c10e6022b05e8820340ba604c306b9830f40e3207e702098268c029e014d01f6819cc110e092904f2401a6006e0685039081c7c0032002d033381b8c0fbe06c9001081f1c00360cef0218820b4000608ef0623813940dc2009703438020c055a02ed02fc8155c0efa08e3039f81d040cd60a6d02ea824f40ce603e504d1824341a3e0675020080a1c0a2e02e3058c82cc41835002d804b81a1c0106015d0016800dc0d0a0021038f81c84000608ef02fc8155c003206c903e381b1411c601a9003883e6c1f1e006907bc81f8401620283034081f540d060527034581b94060600bc804bc020c02ba00970016800dc0d0a0021038f81c84000608ef02fc8155c003206c903e38006c0cda06c5036181ad40d7a08e30274819ec00e20cef07cd8054c1ef203d503f0802c40506013b0341808140a4e068b071081b941be201ed03da4020e005a071f03908000c11de00370342817e4003206c9001081f1c003603a9033681b140d8606bd035c8238c1e96011f006681a1c1a3604e905748020c0822067b0038833bc0ce60f4303f3800ac0072098503da83e3c1d96013b046282a9c001e07d502478294c153900cd800c8047c0036066d038f81c84000608ef001b81a140cf2073d039f819ac0e82066903a182dfc15f200cd006e819cc01c30b7304534020e0032003703428238c003606c307a58047c0cda06c9038f81c84000608ef039e813a407b20ae90677819cc1e86002b02418033401c1002d800c81b24004207c7000d81b0c0e3e07210001823bc006e0685047181cf41f2606870274803dc0cf60cef00ff800b407aa0681004183d2c023e0ae9033983d0c01c307b5019781624066e0a9d05da4020e0e3e07210001823bc00420f930343803dc006e06850274819ec03fe0681000d800640d9207c70677801c40bf2055701d48020c0cd9) (ReplayFast.packedGroup 2 0x5e0036066d000c81b140d8606bd036481c7c0e4200030477800dc0d0a08e3033c81cf40e7e066b03a0819a40e860b7f057c800840a6205450280813fc0a0607c70337819f4005a0071000b800e40d0606e30453806a411c20b73073f819cc012e0c6707658052400c6007f00ae82f741c7203d503434025e006e))
def a10 : List (Nat × Nat) := [(11,0x3a416008b), (21,0x15009904201a00880350148084032005), (52,0x3a419008b03c8124082024), (65,0xa403a41900c0045813409202d), (79,0x2000e106b832416c0a80500218108079034018007003701780a402c008), (112,0x2c915f41fa0f106082d4080018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69812d809a411a6008b04e2400960cee0683018e81b940cde072d039481c840e3e0a2d01b581a2401f20ac700d54004e0cee066d037a81c840e3e066b069f81aa40076001303a3800940d0e0ccb00698008400bd002580128004c0e8e0683039c81cdc0d92066d001d81c940cee06f5039081c7c0cd60d3f03548000c093e00af0339801a401a2005f001b800a4000e002103ea835340bfe05f3004f402be0cda003b039081c7c0cd60d3f033b8000c1a9e0e2705dc82d0c0faa0321018580c54063a08ed0477820140157057b05a0401a60e42071f00558353c00d100ab81e68127c004a001303a381a0c0e0e07390364819b400760725033b81bd40e42071f0335834fc0006005f001b8003c066a08e9005581f5403ae00af018580c94063a08ed005dc3a840b4100af833b819b40dea003b039081c7c0cd60d3f002f808740d060ca50108823bc1f2e07ca8055c19dc0cda06f5001d81c840e3e066b069f8017c0d52000306ac815bc0042059f03e4817fc013f0ca50344401a6079a049f00128004c0e8e0683038381b240cda003b033b81bd400060721038f802cc1b9e07b5073781a2c0616006903ea831bc1ea20d5902b780c9c1cee07e703e480e6c03ee068901c880e3c0426021f04b1401a60cee001303a381a0c093e03cd00128373c0e42071f0336802cc0f6a0e6f034580c2c0e0e06c9001d819ac1a7e06a900a08075c00d20d5902b7808440f9202dd045f81a2403420d108034c004c0e8e068300eb805040cee049f01e6800941b9e0721038f819b4016607b5073781a2c06160707039c81b240076066b069f81aa40e56072f004f80ca400d208bf0340830bc0429009f800981d1c0d0601d700a0819dc093e03cd00128373c0e42071f0336802cc0f6a0e6f034580c2c0e0e0739039b81b240e4a06f50001819ac0f620d8f03f3807dc03720de300348088c05ba0227010e808a404e20915004f838ec0be606890688808e401e6019d0167804a405c201ac804fc08d404be094b04ba809540c520f908012c004c0e8e0683038381ce40e6e06c90336800ec0e4a0677037a81c840e3e066b069f81f8c00e2032101388098c189e0e2707498034401aa00d3033981ed40d0e049f000c8003c066a07b103f3800940faa009780eb8020e037202108012c1a1c093e0721038f81f8c0642000306a6839dc0b2e058d01cf80e740d160ee700fb829fa003306a9000181c7c16de0bf904634004e0cda003b0392819dc0dea0721038f819ac1a7e06a9000181cfc00260687024f8009400be0e2707498034401aa067303da80ccc1e260329019381f9c18ba014104638230c00d207df06508398410a2068903458024406020757000c401a60e3e07210335834fc007606a900a08231c117e0687037281c1c00e201b900eb839bc1aea068b02b980c2c13ee02108012c004c0d0e049f0336800ec0e4a0677037a81c840e3e066b069f81aa40006007f0131800940d06007103b581f1c006e006903ab81a6c01a20de90003802440ce607d50477817cc1a990071839081c7c0fc603210601401a60cee0025034181b940262001303438127c0cda003b039281c840e3e066b069f81f1c006e000f019980354079a0e2f0339819c416860751001cc0c840fc500258131804c400260687024f819b400760725039081c7c0cd60d3f033b82dc40ed200370007800e4184e0025006a80f340dca0673071782d0c0ce2032103a881a120073069b03438127c0cda06f5039081c7c0cd60d3f03548000c01a20de90003819cc0faa03cd02b78353413ee0603000c400960e42071f0335819b41a7e0725001d8004c0d0e049f03b4800dc001e026300988000c0e7e00390613833c40f52060301e6823a419ca04d50269819cc08d2046705dc816a4086e001b822981f520027066d001d81c940cee06f5039081c7c0cd60d3f035481cfc199600d3002f804c404c6002103b48125400260037000d8003c004a0039067881ea4060a08e906728005c11d90025833b81c840e3e00250003830fc1c8a07d4801cc12540e4a0677039f81c840e3e0c27067881ea4079a08e90672819d40ce6001707148008e020a068a800dc1c840e3e061103128006c1aa10021810e804c40cee00d3037a81c840e3e066b069f82be40cf20669039f81d0c0e7a0741034181b940e0e031d0557827140fd20df700e8807740da20bac8009c19dc0cda06f5001d81c840e3e066b069f8034c00be01b50156804c40e4a06a9000181da4092a0037034d80084004a00130011837a4000e0c3f033981f5411de05750255811640072043503828187c0fa20be303f18318c1ed100398255812540ed200d3066581c840e3e0039063d8117c0cea04db00088179411d90039866581c840e3e07e7001c804e40d150039825582f8c0bca0623030e8136c041201ae801bc1aa40006071f046082fbc17f10021824a819dc0cda06f5001d81c840e3e066b069f8034c00be026300da80ab40e4a00210016c1ed40f52000f81948003c0ce50021824a81da40cda067700698332c0e4a0721038f8004411da001b000b81f9c0fb6028b018880c6c063e02a7047781a1409aa0bff05c38300404560e1503ea830ec033a01b0800bc1da419b206fd000b4006e0cee0721038f819ac063a0c69000cc300c0fc50017824a81c9416e20721038f82034156a0bc503f1817c41f55001181828304200070679039e81cfc0cd60741033481d0c16fe0af9039081c7c006e068504718000c11de0019036481af40d86001b03368005c0e76073302a781d5c0eba054703a8819bc0cee07e5037281b840fbe08a705c7839ac170a003b03ea80504004204e9024a81a1c19160d790008833c40f5208e9033a8027c19c90021800b81cec006e068502a381c7c0e4200030477800640eba0677037281f7c171e0679039e81cfc0cd60741033481d0c16fe0af903708229c1cd60b8503ea805040eae066f000d819b400760733036181af40d7206c90471819ec0106006900ae823140d0e0e930008812641aa1) (ReplayFast.packedGroup 2 0x709075d80c6c04b602f7015a809b404c6005f03d58018414ae0043034e819cc0f6a00af037281b84183205ef0197823bc0fce0be101f783e14099a0a730269802f60a1a08fe8057c09a41ea5008b80458049a013f066d033b8034c0cde06f5039081c7c0cd60d3f035481a0c004206e5038380c7400be00610021800940eae074b03f181f941eaa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc5d062d8374411de0f6501f7829f2019b0013033781c940cee066d037a81c840e3e066b069f81aa40e5a068706658034c013e074705b881da4092a075703a581f8c0fca) (ReplayFast.packedGroup 0 0x72c295c00860699034e819cc015e07b5037281b841e26))))
def a11 : List (Nat × Nat) := [(1,0x1d208b), (7,0x9904a822c02a005), (8,0x17807c01fc0f206802c010406e029), (9,0xc906002a013208b034013405a005), (11,0x5c01fe0e106b832414009904581a00c004d), (12,0x5c41b00d0064822c11004d0120050010005), (13,0x1ea0dd0628218108054), (16,0x129070030011607902c013405200c), (17,0xfe045810407e037), (18,0x1c00c0058029011607902680e006002c), (22,0x360140099045822010c08401b006002a005), (27,0x4a41b00d0064822c11004d0120050010005), (28,0x1e008604202040c2041), (52,0xf006002000f207103701a00c205002080e006002f0138080018008), (56,0xb803c0116068030813408202d), (65,0x16007002000c205c02b81540a0020), (69,0x2800c00400104070030017809c04000f), (75,0x16007002000c205702a814009a020), (79,0x1c00c0054022c0f206802c0134058005), (85,0x1fe0fd07c83dc1e20e806802c0144070), (87,0xb8830010005002080e006002f0138080018008), (93,0x2000ff07c83a01b00b804b822c0f0016), (94,0x2980fd07683841ba0ad028013408800c), (102,0xf8064830015009904581a009a005), (114,0x1710aa05302500f906c03001620ad05502a014009e04c822c11008604202000f207103401600a004d02080e006803001780b00520270128030010005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f03d5800ec008606990339819bc1866075703448154c06d603f10092804bc00620035069e8007c019a068101da833641bba0675066b81bf4182d020f839081c7c036e07df0342819dc0cda00130333803440dc206f50335834fc00060687069e8081c17aa068901078017c0d320a8301864083e0d0a0687069e8081c0cee066d00098199c01a206e1039081c7c036e07df000182f540d120ca503ab8350c0ce60e4d0284814140ed606f50335834fc0d520131003380ab402ea0125001880a8c0592069b00b581bf404560cd903458244c0fcd01b78342819dc0cda00130333803440dc20721038f819ac1a7e06a9000181c1c036e0687069e8081c0eae020d04d881a2403b60ca506a1819cc1c9a050502848083c00ce0175010cc05240061020f869e819dc0cda0667006881b840dea0721038f819ac1a7e005f06d4804bc0619020d833b819b40dea0721038f819ac1a7e06a9004f8008412a902078343819dc0cda00130333803440dc206f5039081c7c0cd60d3f0354819bc00760ca505a18017c11de067300988019c055a002103fb804941b1a0031007a81f54065a0a1b0242812ac08aa04190676406de0e0e068503b5819dc0cda00130333803440dc206f5039081c7c0cd60d3f03548000c15f20679033481cfc0e86073d03a0806dc11de05f300f6819bc00760b4300ff8017c0ce607b50098808740fd2056901da8049c1bee01250368803c4115208ab045681a34112a08a5058e82264113a08a100e8806e40f9205ab069e816140b12021903458081603ee07e680ffc1a140cee066d037a8000c0e42071f0749804c4024e01030082819c4109608ec80f6c1d5c0a020cfc80dbc1c1c0d0a076b033b819b400260667006881b840e42071f0335834fc000601db06528350c0cde067303ab806e4036e03b5033a8348c0ce20cd700e9c179c109501b9833381c840e3e048102508124c091607e7010881f5404360d6080dbc19b40e42071f0335834fc0cee06f500098199c01a206e10652819bc0d0a0d43033981d5c1c9a050503838076c0a120c93027e837fc0ed606a90001803341a7a009f02fe8155401ca0e070596819fc0b5606b102af806d60ce2014d828e8352201cb0677033681bd40e42071f0335834fc0cea0c0b03388148419ad00cd834281dac0e42071f0335819b41a7e06770001803340cea0d2303388335c0bce0e368066c1a140ed606770001819ac1cde0e3b0345817f40a660f87069b8016e1c8606708009c19b40cee06a9000181c840e3e066b03928004c0cde00cd024f8053401ca0d4f00598035401a6067303da806d400b6068503b581d5c1cde07c7072c832841c9a0e3b034581b240a0204fd0282814240a66068907c38076c14320227005082fe402d5005b8009819bc019a00e500da81c840e3e066d033b802cc0f6a0d4f03398034c01aa014d024f81bd40006066b002d806dc0ad207c902cf8168c0bc2058d02c481a2c0fce01f7053f819c40e960e43072681e2c0a160b2c80dbc004c0cde00cd00728016c036e01b5039081c7c0cda0677005981ed401a600d500a68127c0dea06890117806e40f3e025f03b5839bc04aa068b00e2c09141f0d01b983448076c0cee06e50337806d40e42071f0336802cc0f6a0d4f03398034c01aa00d100a68127c0e4a06a9000181cb40e5202df0136809c41936021100d981a041ea20f130616816240faa073702d1805041a2e038d063a81f5a036f06770372806d40e42071f0336802cc0f6a0d4f03398034c01aa00d100a68127c0e4a0003039f81d1c16e20e61042883c4c0eae068907d581a2c0fce0c5d00ed809c403ee0f06802dc004c0cde00cd0072806d40e42071f0336819dc016607b506a7819cc01a600d5006880534093e0725037a819ac1a7e0003039f81f7c1942074703b48309c1cc2085103ab81d2c1e260329019381a241f56068b03f281f9c18ba001900f280bdc04de024700848050400b60ef704b980b041de901b58336819dc01aa0725000181c840e3e019d03f180c84062607df0091c398411dd00e58009819bc029a00cd024f81c940e42071f0335819b41a7e06770001803940246019d03f180c8406260309019181f7c11de08ed03a382dc40ed20e2d05e28300409aa04d303a581f540fce067f026181f940282024b0358806bc03620581058f83a9c086901b183378000c0e5a05a102d480f340aca05bd0754829ca035f00030335813e40a1601ad82dd80686164605a880cec000c0e42071f03b581d5c0bfe0e59034180c84062a055300cbc140411dd014d839281c840e3e0709038381a1417e207de8091c19dc0cda06f50009819bc019a00e500208048c0262012500938098c0e42071f0335834fc0d52072d039481fa4029a067306a1803bc11de014f03ab805560a020a2080a7c19bc0e5a0729039081c7c0fc60841012d8287c011e0f0b01b34053604c6049f033781bd40e42071f01e680fc4029a07e304208096c143e008f078583932029b0175033781c940e42071f0335834fc0d52072d039481dac0eae0e4d01b5832840a0205050284824b40d12003700ed805260d36016a8091c19dc0026066f0066803940082066d037a81c840e3e066b069f81aa40e5a0729002f81eac0086069d033980f340226075706198393406d60ca10344808ec0a0a03f103838076c02d6011b80bc804920227066d033b81bd40f560673039081c7c0cd60d3f002f8010c0cde07e303848041c1e1e03ef07d14041e0cde0677033681bd404d20f0d0028c0fc402490041824f81c940cda06f5039081c7c0cd60d3f0001819e40cd20663039881b240d8a06e5037081b740dae07df05b881da40eae074b03f181f941d76025b017b8098c00be07ab0030823c400820673002881ed4079a085107898383c0d1607e703448042414cd00e580668127c0026066f0392819dc0cda06f5039081c7c0cd60d3f035481cfc0e5a0ccb004f81d1c16e2076903ab81d2c0fc607e5038483aec0636025b0137809b404c6005f03d58039400c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f500098199c0dc200d1001a804c4024a0127003f81a140e42071f00db81f7c041e05fd024981dac0d520003039681ca40cd60ca506a18024401f2067303ab8351c1386093f01b580334071603b502d4819d416460022801ac1a140e42071f00db81f7c041e05fd024981dac0cee066d00098199c01a206e1037a819ac1a7e06a9000181cb40e52) (ReplayFast.packedGroup 1 0x8e036e07df0107817f40926076b033b819b400260667006881b840cd60d3f00018008c11de01ed033782d0c03fe067303da80336076a0e0e8011c19dc0cda))))
def a12 : List (Nat × Nat) := [(9,0x64830015009904581a009a005), (17,0xf1064830015008b043021010007803801a009a005), (26,0x2500c906002a011608003801a009a005), (32,0xf906482b415009904582000f006802080e0042005), (40,0x2800c005e82d415a08002080e0060020), (45,0xee05b82c011602e), (102,0x7e83e41d00e106c02dc16a078), (114,0x1e20ef06002d81600a804581e40d0061), (131,0xb8830016a0a804582000d005001c00b0040005), (137,0x9403c01800a804582000d004d01c00b0040005), (141,0xa6830010004101e00e0060020), (145,0x1f20e807083001700a804c822c11008604201f0072029), (164,0x14c06601b00b80500268054018005), (166,0x4001f20f207883bc1d00d005782b4144070), (167,0xb803c017808b04001a00a004101f80c005800f), (170,0x3f41e20b005682a8118086042010407a02c), (203,0x1e20ed056821810807c), (206,0x7c83c41920ad04c822c102041), (208,0x2000ff07c83d01d40e80720360144078), (214,0x8003fc1fa0f907683a81d00e406e8360144078), (215,0x2000ff07e83e41da0dd06c02b4116078), (216,0x8003f41f20f607603741b00a804c822c0f002c), (218,0x8003e41e40f107783a01a00ad051022c0e002e), (219,0x1920c0054022c100070034018409a005), (220,0xf906c832413008b04001840b805001c0080010005), (226,0x7f03b81c00d004581fc0e206f), (233,0x3fc1f20f1074034015e070), (246,0x1fa0f9078832415a070), (255,0x8003401800a804582000e006801c00dc05a020), (258,0x1ac08604201fc0c205f), (259,0x3e01920c005602a0116080034016009a005), (262,0x1c00c0054022c0f206802c0134070005), (263,0x1f00c906002a011608003801a009a005), (268,0x5302300cc04c01b00b8058028013407002000c8030010005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72703e38021c0d920677039081c7c0cd6059f02d5834f4060a029304428224c112208b10459806fc0d8206c7038381bf40e0a02fb03ef8328419b209e70097837540fce0775047982cb40f6901bf800f81a2c0d0a000303ad81dac0aaa0bf702a9819dc1e2e072703e38021c0d52072b0394819ac1172088f00df81afc0d6e06f5037581bc4115e098f01ae819c41426066f044480dcc03da03630445822dc0d12088d0076822d2037f068b033b80c141a7a075b078b81c9c0ed607c7036481aa40e42071f033580bec14f2012f00bc806fc03f207df065083754127a003106c6820cc0d3607d50255810ec095a0d530344407e60e560721038f81cbc03ee0f3a80dfc000c0cf2073d039f819ac0e82066903a182dfc15f20721038f834ac198e08a7061583282003f0727034281dac0eb607c7004381b240cee06a90001819e40e7a073f033581d040cd2074305bf82be40e42071f02f38212c0f5e0d0103f281e2c0a36051f0375819fc0dfa06b1000f805d410f60d2b069f8331c114e0cab04f380f6c0eee043905de82c641646018f82ae816aa02eb0677038f81c840d0a05e700018212c0fca06eb03ad81ebc1a02078b03358049c1e2a0103047781ed4168204fb01de82cb4021b055b02d54021e0e7e073d02498127c19c5001f838f81c840d0a076b02f38000c109607e506808147c0cfe06b1033b81bac0e4e075b03e381b240cd6001f034480c44062a07df03a38124c0cce0d2b043d827440f6a002381de838ea003f071f039081a140ed605e700018212c0fca0d01028f819fc0d620677037581c9c0eb607c70364819ac1682055b02bd8007c0e8e04930333827fc0b560d2b069e80f24119601c900184007e0cee073f039e81a0c19c6031d024f827fa0027067703548000c0e560721038f81cbc0cd6066d069f81bd40026066703708034400460087034281dac02ea066f001d8017c043a007f0048823bc0bf6021b03438007c0d0607070185823b4109607e501d981f841f1a051f020e8107c12f2044303f38140c09f60b3700fc806fc161a0b2102ad8085c01ea006780ef8171a003f067700098199c0dc2066d00688008c010e068503b5805d40cde071f039081aa40dea066b069f800ec00be007f0048823bc0bf6021b03438019c0262000302498087c041e06870249817ec0ed606770336803440dc206f5039081c7c0cd60d3f000181a2c021a0aed0339815a41c1e03b502d4819d4051e022106288007c0d02018f066c408860e42066b033881d4419ad021f8343817ec0cce06e1000181c840e3e003100028001c0012067303ea815a41c1e03b50255816a40cea0459047981a041a8a0461034580c2c1511021b8342819dc0cda06f5000181c840e3e0d3d01828083411da020f8425808ac0fca018f837e80eca02eb008703428008c0cee066d00098199c01a206e1000181c840e3e01750343834f40622020d05ea823ba02eb068503ab81dac0cda06f5039081c7c0cd60d3f03548000c0bfe01ed06a38270c0d120311018a80c040fbe08ed02498212c04560b2303f281bf40d620a7102d481fa4072a0ed48043c008c0cee066d00098199c01a206e1039081c7c0cd60d3f035481c2406360321018980c240646068703ef823bc11da07690249805d4010e018f002a81cdc0e9604d3055a830040fca04ab03f3819fc16220d6103ea401560d0e067703368199c01a20003039681ca40e42071f05168083c00aa0ea88107c1ca40e3e072d0390828b40d0e00030335815a41c9a034102d48081e09f20b2280c7c1a1c0e120677033681bd40e42071f0335834fc0006072d0395800ec046a005f00988098c04ba0ebb033881d2c1f420f7d0621819d41a3208470576816040ce6056902d44021e0d0e049303b481c240cda0667006881b840dea0721038f819ac1a7e06a90001819bc00760235002f8356c00ce007f0131835940ce60077012e815a41c1e008702d480ed40ce2058302c0819d41cce07e704238063c11e601c1058f83e840e66043480bac1c840e3e06770184823b4062608ef019081f7c06360687019181c240cda0667006881b840dea066b069f8000c0e5a072b012b808ac02ea066f06ad80ecc0ce6067102b48383c0ea2052101bc816a4076a078700eac211c0ce901758343819dc0cda0667006881b840dea0003039681ca40e42071f03ab814040ab2052103f280ecc145a0e4d0742801560ef60d5e8011c19dc0cda00130333803440dc20721038f8008c0226076b00ea801540d0e08ef069e8081c041a05f700ba4044e0e120677033681bd40e42071f0335834fc0d520c4f03378044c0262026303f48049c024a0f0f00ffc0fd4029d01d58011819dc0cda00130333803440dc206f5039081c7c0cd60d3f039681cac0ed600550477817cc02ea066f001d808d402da005f06c38095402620671009381d44036f0d1901bb405d60e3e0721002a823bc0cee066d037a819ac1a7e0003039681ca40eae050102ac8095402da0a2d05108010c17e9016d8384800ec046a0bd3002f401560e120677033681bd40e42071f0335834fc0e5a072b0652808bc1a86066f033981d5c020e0e4d012f814140a6a003503418076c19260055009383464011e016581bb819c200ab07090354804c402f20ec7002f400d60cee066d037a81c840e3e066b069f81cb40e560f7d075d819d40ce20f9101bb801541a32003385a3801820047067703368004c0cce00d1037081bd40e42071f0335834fc0d520003057c819e40cd2073f03a181cf40e82068503b5806dc0fbe020f02fe800d4026202d501768019c02ea007f0093837dc024a0023069e836340062003303ea81a6c0d3200010002800240d9e08a90455822b40d1a0895045282c741132089d0450807fc194a0091007c807540eae01ed06be824fc0aaa050900b681c4c02ca070f016981f8404560297029380bac0d1501ff8339815bc0d0a05fd03b581c840e3e08ef00f6812ac07e6066f02e2807fc09f607b506768253200470685039081c7c0045) (ReplayFast.packedGroup 2 0x773010d816841a7a030504428224c112208b104598069c05f6086f036381bd4037e028705f44069e04fe076b03938000c0e42071f03358069c055e02ab04b280a1c0d0207b506f5808741632055d02af8156c0faa067305d181a22043b072706d9818cc18d5021b83c78085e0f020b188107c1a140ed6001303ad8000c0aa6055503c58007c0d16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x20f81b5833440d1101bf8342819dc15da066f00f6835540d1101a7834281dac0026075b00018154c0aaa078b000f81a2c0e4e07c7004381b240cee0721038f819ac041e) (ReplayFast.packedGroup 0 0x113c19bc145a))))
def a13 : List (Nat × Nat) := [(9,0x3241800a804581a009a005), (15,0x1fe0f9064830015208b0380134070005), (17,0x8003e41e20e806c034016e0b005482880f0070), (25,0x6002a010006802080f80700300148098040008), (26,0xee07083401800b0054022c10007103781a0070020), (42,0x8003fc1fa0d806002c015a0a804c022c0f002c), (51,0x10007e83e81e80bc03e01840ba04d), (67,0x1f20d9064830014208b), (134,0x8003f41f20f607983a01b00b8), (137,0x3c01800a804582000e206802680e0040005), (178,0x3b817c0b0055023811602e), (182,0x5402000e206e034013407003001680a4010005), (186,0xa003fc1f20d8068030015208b04001c0070020), (199,0x8003e41ec0f307403601aa0b8), (211,0x4001f20c906002e01160700340134070005), (219,0x7702c015e0aa047010407e02e), (223,0xa003e41920c004581fc0e003e01c00dc06a020), (234,0x7302d81500a7051022c10c029), (252,0x1a00c904581fc0c205f), (255,0x2e00fd07802b4116080034014008203f01e80c005800f), (259,0x7f83f41f20f7076839015a0a2), (263,0xfc06002e81680b005682a814809c046022c06a02c), (267,0x1ee0f207783a81c80a2), (269,0x1ee0f507783a81c80a2), (270,0x1f20f107383601ae0c905c02dc152079), (271,0x2300fd07883841b009804582040f005802080e0010005), (272,0x3f81e20c005b02a011602e), (275,0xc005d02d01600aa052027011808b043021006a02c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e7013e812541f090331834580c94013a067301e58045c0df20727000181c840e3e066b019881a1c1b420ccb065082dc41e790331834580c94013a067301e581c7c0e420f2104778045c0df207270001819ac0ad2032d0154816ac016e029b06d081ed417d20a7f065082dc400960c2a8196c128409260f3d034140c96013a0673038f81c841e4208ef0001819e40e7a073f033581d040cd2074305bf82be401a200d3045381a1c093e09cc818fc1cb40e5207530188c0ce406d9030f839681ca40e42071f033781d4c1441029d83848300c1f46033903374093e0026001f0167819dc0df20709039f81cb40e56074101278036c0d160309078f809a4180608830337819c40ea60e4301bb834b4080900db80098007c059e0677037c81c240e4e06a9000181c840e3e00e3014e81a1c01a600db005b8031c17d2067303e6819bc046a0c0305b2809a404ca0075834a804a41d7e0074814ec038c0df20003033c81cf40e7e066b03a0819a40e860b7f057c81c840e3e03df01878035c016e00c7014e8229c0f6a0673024f816140b56056902b781a2418fa07d48187c0f7c01c606f9038481c9c00060721038f80bbc0ce607d903ea80c0c09420493024f81a0c0cce01d70068808440f9a02710038819ba0607000302cf827340ae60c7d034440bbe00060679039e81cfc0cd60741033481d0c16fe0af9039081c7c018a00ad045381ed4093e084e8071c000c0e42071f007180c840626068703ef823bc07be04930175c383c10a202e1879a819ca049f0013000f80b3c0cee06f9038481aa400060721038f80b8c11da02e103a981d340cde07e5011a8093c04ba02690132801d412b6069500228234c0ce6008500948038c0642068703ef80b541c2102e3833b81be406120c4b078f40b860df2070903938000c05c6068700698038c01b602e08171c1be40e120727000180f7c05aa02dd00698038c05c300c701ad82e540ce6033f013281f3412b60e4c816ec0f7c0e4e000303fe80b0205ab06f9038481c840e3e04a102498122c0d0607d501908075c0f8a0b948160c1c840e3e07e701ef8000c0cf2073d039f819ac0e82066903a182dfc15f2066502d08167c0b0a06750059802b4016a035d016080d6a059f0727033b8000c0e42071f033581dac0eb60db703e381a1c0d92008701ef80b3c0a6a025502a08167c0b4202a903c781e0405aa08ed04eb82cac0a3e07e703bc82c7c086d02d581ef819dc0df207090001819e40e7a073f033581d040cd2074305bf82be40e42071f018483c7c04d2025f0687808d411de0e4d02b3819cc176a00c30062802b406ba08a703da80b4e073e03348167c1c9c0ed6075b03e381b240cee0db7034381c24000602cf02ac8179c0be6068b0344808bc1e4202ac8167c19dc1b6e068701ef81c9c0ed6075b03e38021c0d920003033c81cf40e7e066b03a0819a40e860b7f057c819940e42071f02a5809040b3e02a90156823b413ae0e6f03f3819d4016600ad005a80d74131e02c183398229c13be038d019a40ab60cee06f9039f81cb40e560721038f81cbc0e820f17018483c7c04d2025f04ba809140ce207e102218390c06ee05d7020240aa60d0e0003039081c7c1e42009d0477827340ce5001f800981c9c0cee0003039081c7c0cd6068503b581d6c0f8e06c9000f836dc0d0e008701ef8069c0d160f17015580a9c0aaa07ad067a83e1c0bfe06890341807ec1e4202a88155c19dc0d0a075b06db81c9c0ed607c703438021c07be01a7034583c5c0d920003039081c7c0cd60553067e820c40bfe0689034183c8403f202a9864d8088c02520867037a81bc4159e0be88153c1a1c0006066b029980a960f16059f02d080a5e0ee6021a80d3c1a1c0d0a075b03b58000c0cd605e703d78340414e2059f028981dcc1645001f800981c9c0d0a076b03ad81f1c0d92067703548000c0e42071f03358007c0d0e0d3d00d3823b40f5e023900998088c055e02850341806ac0e0e031d0108823bc054601df04f58178c174e0bc1059982fec0a060c1d0290819bc0cfe00f503f281bc40d62028b803980a1e0d2a087a8142c1b240d0a0003039081c7c0cd60747041d808ac0cce07e5037e834ac0dd6087c811cc1c840e3e08ed039381a140ed6075b03e381b240cee072d0395808e40d120311079083c54101e06eb068c82d740ce10239834281dac0006075b039081c7c11da07af069e81c9c0f8e06c9033b81aa40cd609eb02f182e9c17360b4105e082ccc17f60503027d814840cde067f03f281bc4187e06fd0358808e4063a07df03a38199c1a5608cb04688233400620d8d034d81a640faa08ff003982da4050700f502e3408e60d9206770337830fc0de2071f0390823b40a4207e502f181cfc0e7a066b009383974168a0125068c81ed40ce600f5059282cc40762037f02ed8171c183e0391026780cc419c501a7800f81a1c00260727034281dac0eb607c70364819dc0e5a0729039081c7c1e2e030500d380bec101e06f107908065e1442019703374069e003e0687033b80c140d0a0d3d000981c9c0ed6075b03e381b2400060721038f804bc02660179011180abc054a02a3014380a140f6a068100d3823bc13d6027d054a82f5404720503033780ec404ff0b450339409f60d06070700fc8084a0473068503b58000c1bd606770182834f40f8e06c9035481c840e3e066b03a382a5408f60cd906ea8140c09f604f3037e834ac11fe082f069b836340012067103ea82cec196d01a7839081c7c0f6a0677018281c9c0ed6075b03e381b240d5200030335806ac04ee0747066c819cc0cce03b10695834dc0ce20be9069881bd406720090800fc004c0e4e068503b581d6c0f8e06c9033b8007c0d160f1701148069c0bfe05f302fe81a240d060f2100fc8203c04460c9a8114c19dc0d0a075b000f81a2c1e2e072703b581f1c0d9206a9000181cfc0e5a0729039081c7c0e7a0741033580f2407b603bd03398199c19c60675069580014037e012f04bf81a041bd608bb05b680124044d) (ReplayFast.packedGroup 2 0xf21047780fcc053a026b0138809b405ee03cb008781c240cf2073d039f819ac0e82066903a182dfc15f2068b019881cdc0e76074d03f28091c06720569019681724055200d7005b80a84053608a70636809f41ece0661017440ce60d1602cf0384819dc0cf2073d039f819ac0e82066903a182dfc15f20721038f81a1c01ae00b70453831b41996))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d503418079c0421034d8001819e40e7a073f033581d040cd2074305bf82be40e42071f006b802dc114e07b5024f8219206830677037c80b3c022e009d033981c7c0e42) (ReplayFast.packedGroup 0 0x3cf03cb038f81c8411de000302b481714069a09cd03ec812840926))))
def a14 : List (Nat × Nat) := [(15,0x32418008b03801a009a005), (58,0xa004b01e00c005602000e206c034014009a04101e00c005e02d0128080018005), (109,0x4001fe0c9060022c0d004d01e00e4040005), (113,0x7f832415208b04081c4082039), (203,0x3c41600aa046022c10c08403e010407a02c), (211,0x7f83601920b8054822c0f0070), (243,0x16008003fc1f20ec06482f016a0a904582000f80500268104072020), (276,0x1f20c906002e415208b0380134070005), (284,0x5001920c0054822c0fc0790380134070005), (295,0x4001d80c9060022c0d004d01e00e4040005), (318,0x2c00e0068032411608003f816009a020), (319,0x3001680ac04582000d804101c00b4040005), (321,0x10007e83e81e80dc03e010407a02d), (322,0x2820ff07082c014208b038013408200c), (323,0xa081400600250100038018005), (325,0xa084b015806c02800f006002d0100038018005), (331,0x1ee0f507783b41d40a2), (334,0x5c01e00bc05a82a411608003881a009a030), (338,0x10007c83bc1da0e806c02e0144078), (339,0x3c41de0ed06c02e0116078), (340,0x80036015208b03c010407a039), (341,0x7603241800a904581c009a039), (342,0xee06803001600a904581fc0e206c0340140078020), (352,0x8003fc1f20d806b02c015208b04401e0082039), (359,0xf1064830015208b03881a009a039), (361,0xf706c02e016e0a704c8250110018), (362,0x7f83e41e00ef06c83241160710340134082020), (366,0x4001fe0f906c03241600a904581e0082039), (368,0xb605a022c082039), (369,0x3c01de0c0054822c0fe0710340140078020), (373,0x3fc1fa0f907403841b00b804581e0082039), (375,0x2000ff07c832417008b03c0104072035), (385,0x8003e41e00d805c02d415208b04001e00e206802a8134078030), (391,0x1d80a9045810407a02c), (392,0x7602f016a0b005682a815208c), (399,0x1d80bc05a82b415208b), (402,0x80032415208b02080f4072029), (406,0xb003e41e00d9064822c10007f03881a0060020), (408,0x5802000fe07803241600a904581c40d005002080f4072020), (412,0x5f82c00fe07e83e01a00c906002e01520a004582000e206802680e405e020), (416,0x10007f03b01920c0054822c0e206802680f4072020), (422,0x2000ff07c83d01920b804581e4082039)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47026980d7c0bca08eb043581a2a018f0769000f8004c0e4e0677033c81cf40e7e066b03a0819a40e860b7f057c8031c0d9206bd037081f1c114e0c2703a981254001e066f060180114003100c783b4801740cee001f037c81c2400260727039681ca40e42071f033582e040cde07530650828b40f8e0dd50024834ac000a0085009280c3c046e0259013080064092e082e8042c19ac0e42071f069581da40d5200030097822ec12fe0deb0340400060ed20677000f80c6c00ba06f903848004c0e4e06a9039681ca40e42071f033581b941f2e0075000082e040cde0753051681f1c1baa00490268834ac000a082f000c804bc11960e550092803bc029d0075833b81be40d120f0f013483c520003067307cb819dc003e031b002e8004c0e42071f00008374c028200748000c3e5c0cee06e503b48007c0636005d03848004c0e4e06a9000181c840e3e066b0695800041cb20747024a8187c0c42075303a6810cc0cde07e5030d8300c17ca0d950664809c403be08ed03f081794143a04da8000c19ac0e42071f06958004c003e005d033b80c6c0dca0673005b83e5c0df207090354819a40cc607310396800c41b1a069b034c80004001207d50242815d40fde08590337808d418060be505e582d9404d2026d013280744148e00e70093805c400ee08dd038d8021419f100b7833b81be4025e0261009280fcc0539007580eb819dc0dca0769038481c9c0cf2073d039f819ac0e82066903a182dfc15f20721038f8229c1baa0747024a81d4c0e9a066f03f282aec17ca0d950104812bc178e08ec802ec19dc003e06f903848004c0e4e06a90001819e40e7a073f033581d040cd2074305bf82be40e42071f01678017401b20237003a8031c01c600db012c83c84013a010f0192809a404da02710477819cc1b7603cb03e6819bc022e0687006b802dc114e07b5066580d540416014101a781da40e8e08ff02698136c04120aba8105c19e40e7a073f033581d040cd2074305bf82be4114e067303938000c0e42071f03ea831bc0aea026e808bc000c0e42071f02b480d340b3e07d902508124c0faa0bcf03414031e059e0677037c81c2400060679039e81cfc0cd60741033481d0c16fe0af9039081c7c0d160309040c809a405ee0271078f80cc41e42009d039b81cec0e9a08ef033981f940796033901968273401ae02a1014d8229c04fa0a7f062a807e40ff50075800f80364046e0677000980b3c00ba06f903848000c0e42071f0191801d404b20683013480b7c04e200c703458182c0c1a0f1f019683cf4065203df02db80274021e0f9700d28082c0ce605a303ea8045c0f6a058d053f831c40ce2024903a68390a022f068b037c819e40e7a073f033581d040cd2074305bf82be4016a028f0453829d418e20c61039c8034e04920f868063c08dc0cee00c7033a802dc0172068702f08045a018f0683011b81c240e4e06770001819e40e7a073f033581d040cd2074305bf82be40e42071f01df8045c0b6e05b902f081a1c01a600d7006383e5c155e08a703398075c0faa0c6f0137c3024064e073701c880e5c06b901178341819dc064600030344818241e4201ab07648076c0b2e00f70127403660cee0013000f80b3c00ba0709039381aa400060721038f819ac022e0323003a81a0c04de0667069580344016a00d900628035c0f6a0be9033981a1c199207cd03f0819bc0ebe0c03013880b2c0bc20f8d0344810741db502cb834381a0c0cee0323037c8000c0d16060d01968091c021201f902bc8168c0b1a07c08137c19dc003e0013016780174022e0323038481c9c00060721038f80f7404de0c030787819bc0ea60e4d03398031c018600ad034382fa40bc208830345409be0cee0013000f80b3c00ba0117003a80c8c0df20721038f809a40596067103a6809bc1e3e0905047681ed406860fa08137c0b3c07ba026f013881a0c0cee0323037c81c240006073f039081c7c1e42009d0187803d40ce60341024f817840af2068b079e83e5c005e05a301948069403be07d5063780c9c11d2045901c88118c07360ce48194c1a0c0e42071f01b140b2e0026001f0167819dc00ba0117003a80f7404de02650138809a40d060323037c81c2400060721038f80b2c0652009d008780c3c01ea067301a08127c0bc20579034583cf41f2e002f02d180d6406c70a19010a81f840ebe01f881acc1a0c0df2068b079e83e5c048e049f039381cfc0e42071f00d28082c18de0f3303e0823a40b1a0ce481a0c1a1c199603588194c0f740d060677019181be40e120727000181c840e3e08670476817840d0e00d3006b8031c19960aaf03398075c0f9a07d503378256c18120047039b80d6a05970677039081c7c1e4201ab043381a1c0bc208ec8137c09c405be0683033b80c8c00060689030481834045e0f2100d58076c093e05970127c0b2c01270d1702d1401d60cee001f01918004c059e005d037c81c240e4e06a9033c81cf40e7e066b03a0819a40e860b7f057c81c840e3e0769008e8229c07ba0e5903a381d4c0e9a066f03f2808d418060269017b809c404ca00930344825dc1e420074808ec19dc064606f9000181c840e3e00d1005a8036401ae0be9034383aec0bea05e9012d81a240d1602690088c3c841e3d009383b4819dc064605f502f280ce200bb06f903938000c0cf2073d039f819ac0e82066903a182dfc15f20721038f81b240d7a06b5037281b84023a011103ef8229c0ed20e59024a80f741c1a0753019981f940cde000f075d8300c00320267002e8011c012601e7847580d7a022f0013000f80b3c0cee06f9038481aa40cf2073d039f819ac0e82066903a182dfc15f20721038f8093c1e42009d008b823bc0ce603f301e580a7404de026d013880c3c046a034100f381a1c01ae08a7066580d5406b20769061381d1c1ba60ac901948050411fe0b6b02698239c17550359834381c7c0e4208ef0384819dc0d060c0d055781f5403be057503e940d5619960721038f81234092a07d501a7c30340d05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66903a182dfc15f20721038f8229c1baa0dd303a3812541c1a075300a081f940cde0d95011a8300c11da026d02f28240201af0769037c81c240e4e06a90001819e40e7a073f033581d040cd2074305bf82be40e42071f036481af40d6a06e103e38229c184e0dd303a981d34092a000f00a0819bc0fca0235060183aec04da02670463823fc0076) (ReplayFast.packedGroup 1 0x36e199208ed03f083004180a048506c681f5201b3067700098007c018e0673006b81da400ba0709039381aa40cf2073d039f819ac0e82))))
def a15 : List (Nat × Nat) := [(0,0x3c01c20c906002e0116079034018409a005), (46,0x32418008b0340134072005), (58,0x3f01e00c0054822c1000710340140070020), (66,0x1410708324142098045822009a0380120064028005), (73,0x7c83d81d00d805c01f40f0075), (91,0x11907e83c01800b5054822c1000710340134070020), (99,0xfd07803841920c005c022c100068030013406a005), (105,0x7f03801a008b03f81c40de04e), (107,0x7e83c01c20c905c02d415208b04001c40d00600268104042005), (108,0xfd07803841920c005c022c1000680300134030005), (109,0x4601fa0f007083401920a0043021010007e03c81c40d006002800e005e02000c8030010005), (136,0x2800c0054822c10007f03e8104060020), (142,0x2020f007083401800a904582200e206802800e4040019), (243,0x7402e01520a40440210050027), (261,0x3f41920bc05c02dc15208b02a00d0050018), (295,0x17c07e03e41ec0e806c02e010007d03c01b00b803c), (357,0x16008083f81e00e006803241800b805b822c0f0071034014005e020), (404,0x160070032411608003f81700a0020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55901bb814041a320aef03374031e0e42071f03ef81a1c0ed6000303358351412c20cdd02b2816ec16f10001802e8007c00260727033b8000c0e5a0729039081c7c0cd6000103438031c04d202610138807f40ed20493006c80c840626030901918384411de08ed0339809640cce0d2b000280064008a0049033781d4c14590259833981a1c0926076903938000c0e42071f039e80f6c170e0b8d042882ed40fce067504fa8397a01b3000103438004c003e005d0063809a404c2027100fe8124c0ed20727033b8000c0cf2073d039f819ac0e82066903a182dfc15f20721038f809640d9206e5037081f1c114e074d01ed81f9401b2068907908203c020601090137c1ed410a208ec812cc00040d0e0013000f80174018e02690130809c403fa049303b4819dc0df2070903938000c0e5a0729039081c7c0cd600750092817d4139a06730075819bc0ea60a2d05b8801240cce0d2b00028006203fb0687033b81be40e120003039081c7c0cd60683037280c8400ea012500938082411da05e100fe80f2407b603bd03398199c0cea0d2b050782084049b07d50121c207c0d010209833b836541e3901fd868c81a0c064206e5034381c2400060721038f819ac029e06730075819bc061e0753027c8142c1e2e08ed0591816840b4e02d500fac16cc0bb9014f834181a1c00060721038f827340fb200f705e781f52018f00010343819dc003e06f903848004c0006073f039681ca40e42071f03a181cbc0cd600c700958053c0ed2075f0341819fc0642007105b381e841082025b0787819bc0ce208ed050f8384c049a0a2d02f081ff4068a033b03f382c8403ea095d026580746164609fc80a7c19dc0026001f00958031c00020687002e81be40e120727039f81cb40e520721038f81cf40f8e06c900438053c03fa01d103418338c0642084107878287c01fe0a2d0187819cc00920125009b808240bc2068b0171808b60f420f868104c19cc0d0e0003039081c7c120e059f03ea815ac13c501d183938053c03fa012b034381c240d520003039681ca40e42071f0335837541a5601d101178287c11de030f072680da40bea067300248167c000a056b02b3826b41afe07d480e8c1a1c0df20003039681c840e3e072f0335809641032025d018980c8c03a101fd834381be40e120003039681c840e3e072f0335808d418060071040c809740626032303ef8074611da08ef02cf816841d76056502c082c8c0ce20b21027c806360a56095c80a7c04ac0d0e06f9000181c840e3e066b0337808d418060071018980c8c0fbe08ef02cf827341baa056b033980014008a0ca88095c1be40e120721038f81cec029d00c7800081a1c00ba0677000f81be40e120013039081c7c07b603bd0333819d40dc2012b00638053e0ea6074d033781f94046a0071012e83aec0fbd012b8384819dc0e5a0721038f81da40ebe0683033f80c8400e20b6706b483c3c0cde067105f3823b2018f012b0063819ba02570013000081a1c07b6073d039f81c9c0f8e0ce301e4819cc0cce0005033b81b8400ba001f037c81c240e5a072b011a8011401d6025d0042804ac1d760d19033883ca406ed00c78009800040d0e03db039e81cfc0e4e07c7067180f240ce606670002819dc0dc203bd033a80174003e06f9038481cb40e520721038f8031c062603090477823b4145a004901a5802141f420ebb0081809740256010f850f80c3a018f0013000081a1c07b6073d039f8338c079206730333800140cee06e101de819d400ba001f037c81c240e4e072d039481c840e3e084107878287c145a030f00248021412090001833b8007c0df20709000981cb40e520721038f80c6c018e076900008043c1806025b0787819bc1d7607530338828b41e52014181a583e42021f00c7000081da40cee001f037c8004c0e4e0679039e81cfc0cd60741033481d0c16fe0af901328043c0d9206e103e38229c0ea603c70337831640ce5010f81308031c00020769033b8007c0636005d03848004c0e4e072d039481c840e3e066b003a8043c0ce60b81033781d4c16e20a2d0333801241a560005000c8045e092e00308087c19dc04d2031b037c8049c1a320125078a801d4056a026103b481c9c0e5a072b039081c7c0cd603c901d880f1c07e6067503338274c020609310695823b40ce2068106c6817940e9a037b023d81f540f8e037701a2812ac0aea0f2905b582efc1ef60f9703ba82edc0062060f05474031e0cee001f018d801740df20709000982be40cf20669039f81d0c0e7a0741033581a0c0dca0f97003a8031c01fe026901388049c1bee0aaf010981b4c03a201dd05d6403fe1806029d01f7819ba018f0013000f81c2400ba0677018d81a0c0dca007507cb81be40d52067903348198c0e62072d039581ca40e42071f033982e040cde0753051680124018e0841040d8096c143e022d018780494026e0223079e82abc042608ed00e880774172a00e305b380634048601fd033882ddc10f60675034982d4c167a08128071c1c840e3e07e103af83e2201b70673033c81cf40e7e066b03a0819a40e860b7f057c8229c0cee072b038f819c41f420b770475819d417920b3d04748003c066900d7833481cfc0e5a072b03a0819ac1a3206d30455822b40d1a08950452803fc02c900c7834183e5c0cee06e5039081c7c0cd6026901388049c024a0aaf010980744016f06d305d7400060cee001f018d801740df20709000981c9c0e42071f03b4800040d120f0f003a80b7c04ca06c9037081f1c0ea6066f065c83704008a0dd303394000600020677000f80c6c00ba06f903848004c0d520721038f819ac018e0673006b802dc01b20d2b006d832841b1a07d50242812ac01c600ef034580bec04d20c030420819bc143e0e4c8077c19c40cd60721038f834ac0cf2073d039f81d040cd2074305bf82be40bca0bbf07d081f9c06860df9074d4038e0cee0721038f83654199208ed051f81f8201b7066b039081c7c1a560769033b80c6c0e6e074d03f28365401b5) (ReplayFast.packedGroup 2 0xb71033381dac0f8e06c9039681ca40e42071f000280364010a00450024c0124145900d9833b81cb40e520721038f8049410be015503374031e0e4e076b03ad81f1c0d920677037c8000c0e5a072b039081c7c0cd6031b019080c4c06120323034381f7c11de08ed0043808ac16e20e110333819cc1a560005006381f9c12fe08cb0358819c40a42))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7cd01ae81f740286029303c3819440cde0bbd05448197408ca07e7058b8196c09820441034580bec1e2e02ad053c804bc02f2087b0073803c41862094506598237a02ab) (ReplayFast.packedGroup 0 0xf186c2816ac1556))))
def a16 : List (Nat × Nat) := [(0,0x3c01920c004581a009a005), (36,0x1fa0b0055023010c08401a80b004a005), (91,0xa204302100be05a02080fc07a035), (99,0x3c41920c0054822c10207102800e0018005), (107,0x326169c1dc0b0045817c08203f), (108,0x5001fa0f106002c011608001c00d4060020), (109,0x2680ff07703601800b805a02c015208b04402000760380170090030005), (113,0x2c00ff077032411608003c814009c020), (119,0x4601fe0fd07083701920b00548260116079030010405c019), (120,0x8003f41f20f407883a01c20d806803301920c005c02d41600a904c0238116088043021010007903881b00d006002c014009a04802080e0060028010006402400c005002000c005), (127,0x5c01fa0f005a82a411608003881a009a030), (135,0x15a0a90458218108071036810407a02c), (139,0x2300e106c83241300380100064028008), (149,0x17007802c415208b03881a009a041), (160,0x3b81720b0054829411602e), (167,0x2c010007e83801920b805a82a411608003c014009a020), (170,0x1fa0f107083241800b0045822010004d01c00d4060005), (198,0x3fc1f40ec075832815e0aa), (232,0x2000ff07d03e41d40e406f02bc14407e), (250,0x10007f83f41ec0f507703b417c07e), (260,0x3c01800a904581fc0e206802800fc070020), (278,0xb803f81e00ee070034011608003f81c40d0030), (289,0x7f83f41f20e806a822c0f0056), (294,0x1fe0fd07c83a011608604201e00ac054), (311,0x1f20e8070836017008604201f80f0036)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71f039f819ac198e06a9000981a2c02f2014f00d2803d4037707e103b183e1a034b0677039f81cb40e560741033881d44030b0e43062b80dda029f0677037c81cf40e42071f039f819ac0cf60cc7039581cbc0eda010303f0811141b8a015701358097c12ea014e80bcc1be40cf60705033c81cf40e7e066b03a0819a40e860b7f057c81c840e3e06c9037281b840fbe08a703b6817dc0266025f04ba80914029f067103a8839a202670721038f81f7c0cf607050136809ac11fe0f79024e8134a00270677037c800040cf6013b038281cf40e42071f039f819ac198e06a9033c81d040cd2074305bf82be40bc6001303b6808ac0266010303708229c15960b8703f381f5403760eb70158805ec04d608ff012f825f41d76068703ed804de0ce207b503a88390a0207076d033b81be40e5a072b039081c7c0cd60165033881d441c860377033a83464020601268099c08ac0eda0677037c81cb40e560721038f819ac0dca0165033881d441c860377033a82f34020700b3005c802d40cda005d84c083752002705e3033b81be40002067b038281cf40e42071f039f819ac198e06a9034181b9400ba001303b1819fc00620681007a819c4025e0e4305e6819d4018e00b30336403d604960b348063c178c00060dcf034380f7c0fd60583033382074013b00c50339400c6037a09a88009c178c00ba0677034181b940df20001033d81c140e7a0721038f81cfc0cd60cc700018156400260501027d813cc0cde0e7d03ea800c40cda0f1701568049c013a0dcf0323819cc0d0e0575004dc2c8c0b4d0031838f81c840002067b033b81cf40e7e066b066381a0c0cde0e7d03ea8178c00ba06e50018401760cee0683037281cf40e42071f039f819ac0002067b066381d6c0eae07510336819bc0fca003b073e8361c003e07d48009c19dc0d0606e502f1800040cf6013b038281cf40e42071f039f819ac198e000302ac8140409f604f30337839f40faa00130336800c60076001f05e68361c025d001f8001819e40e7a073f033581d040cd2074305bf82be41b9e00d1006a81a1c120e08a68009c1a0c0bc606770001819ac00260dcf034380f7c1646056702d34004e0cee06e502f181be40e7a0721038f81cfc0cd6067b06638000c179a0127006c804bc0ce6010303da80ec4164a05dd050082c84068e0b0b01d18119c0fce0da700de8372414390001833b81aa40006073f039081c7c0e7a066b000981c9c003e0709037c801740002076b03ad81f1c0d9200c700188338c013600f50477804cc024e00d9068c83c5c0ce6012f047680f1c020605e303da8156404820501027d813cc0cde0b2502ee82c84068e0db3069c834fc1b0d0133838f81c840026001f002e800040d5207090063800c4013600f5047781c9c0ed6075b03e381b24000602230099808dc0ab205f302f181a1c0d160d3d013e404ce04d2071f03908004c003e005d000081aa40e1200c700188026c01ea08ef03b5819dc0df2025f009981a2c17d60f868099c088c02f2072703b581d6c0f8e073d039f8338c0d0606a903848031c0d92067700018178c0ab20501027f819bc1672067301e38053c1a7a00e3010982754030a068106f5805c201eb072703b581d6c0f8e073d039f8338c0d0606c9033b81be40e120721038f808bc1e420f1500ed80ab404460211010a823b4035601b3034381a0407b609d6804dc1aa40026001f038480174000200c7039381dac0eb607c70364819dc0df20255004d81a24045e0ad1078a4026e0e3e07210009819dc003e06f9002e800040d5207090063800c40a8201fd03f2804cc11da051f033f81ac40a360513012a814d40e4e076b03ad81f1c0e7a073f067181b240cd6009b078a80494024e00d901878040c0ce60235007a81edc1662025f02e48234c16420d3f03ee4026e00020721038f8004c003e0709002e81aa4018e003102a0819dc0df201fd03f2804cc11da051f033f8146c04aa0535039381dac0eb607c7039e81cfc19c6068303648000c0cd601370111809a4138e025f069f81a4c0d2a022f011a819bc1c9a030f05a6819cc01360d2905908158c0b9601df0108808541a7a04a300d981a1c12c206808099c1c9c0ed6075b03e381cf40e7e0ce3034181b240cee0003039081c7c10de01f90111809f406520c9b069e80694026501fd839381dac0eb607c7039e81cfc19c606830364819dc00060721038f814840a4a068b033f83c5c03f201270111809f41bbe0c9b069e804ce0faa08ef0343803c607b609068018c1aa40026001f038480174000200c7039381dac0eb607c70364819dc0df20721038f819ac16e206670695803c40d0e0d3d0099823bc02aa06730727800c4024e02fb068c823b40456016503388061e0a42012e80b2c3aec1669012f839681cac02c90031838f81d6c1c9e05f70343819ac0e42072705b88199c1a56076b03e381b240006012f013480abc1b1a0031012f81f540012025507be83aec090a04ab07c8815640cea067101a2824c4166e0ccd0340404ce000200f10343834f40cd60721038f8004c0e4e075b05b88199c1a5606a9000f81c2400ba00c703b581f1c0d920677037c8000c045e0f21078a804bc02c601790134821ec1b1a0031012f81f540d360255075d81214055a067104768399c030e018900b8805640f7d00f1833581c840e3e00130393800040eb60b710333834ac0d52001f038480174018e076b03e381b240cee06f90001817f4010e00f10344808bc1e420f150099805e404d2087b012f809541d7605590156819c411da0e6700c3807f4000a0085002281a740cde0daf00b8407f60eb6076b03938000c0cd6067301e4807f40cde0dff0509813f416460ca30538407f60e4e000300fe818ac0f9901fd879081be40e4e0cb907818011c131d00f1800981c9c0002076b03ad81f1c010e05fd033581c840e3e0b710333834ac0d52001f038480174018e06c9033b81be40d220003033181cc40e560155033980f24139a05690727834f40ca60659031b8197c01e1) (ReplayFast.packedGroup 2 0x2e5011a808dc0f6a058d00d84004e0cee06f9000181cb40e520721038f8004c046a0237033781d5c145a0e4d0510819cc018606e503ef81db40bee0c208061c1d5c0cee0721038f819ac024a01290482837641a9e00c30064803141a3207b50343826041e2e033b06d9817cc11da014f8590823ea00270677037c800040cf6013b038281cf40e42))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x721038f81cfc0cd6067b0663819dc0cf20741033481d0c16fe0af9036481b940dc207df04068229c0eda0df3077f81a2c034a097d06fd824f4048a01790084819b411e2) (ReplayFast.packedGroup 0 0x187))))
def a17 : List (Nat × Nat) := [(0,0x1920c004581a009a005), (9,0x5001fa0f1077030011608003881a009a005), (15,0x10007e83c41c00d50458104072029), (24,0x38019008003401840ae0500278124040008), (46,0xe106802e01600a90510218108018), (77,0x2000ff07c83d01d40e807202e0144078), (78,0xb40458104072019), (97,0x2fc12808003f41f20f107703601ae0c8060027011608003c01c40d004d023811004200c), (99,0xff07e83c41c00d7054822c082039), (120,0x8003f41f20e806a82a4132078), (122,0x2000e206c034014009e0300178080018008), (129,0x5001e20ee070830011608003881b00d00500278080018008), (151,0xee05f02c011602e), (153,0x2e210007e83401900a004c822c0d8068030013408800c), (155,0x3c41dc08b043021006c02e), (167,0x4001fe0fd07c83b81cc0e405f02dc14407e), (178,0x1c20d004582000e206c034014009e0300178080018008), (194,0x7f03b81800ba05802bc15409e047022c08202e), (195,0x3fc1e20be05802bc11602e), (210,0x1fc0f1077030011602e), (221,0x7f03c41dc0e0045821810804e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd100628001c03ca091b050480adc0252067304628248411ae027b046d81bc4067e0cf68130c1db40cee015f012c8000c0d1600d702fe8154c0476030100ae805ec02c60001033d81c140d5207210335819b40dea0efd06be82e7403b601eb04be8199c0dc200d1043783c4419ad018b83b6819dc02be02590001817f40aa6023b00ad8058c0e7a0721038f81cfc0cd60cc706ec808340316047d024c8121c0fce0667012bc368c0fa9020d833b80c04041900d7833b80c040eda015f012c80574056201630009800040cf60721038f81a1c1a7a0dd90151820ac04ee02750340819cc0faa0473006b808ec0a66018b0106c3c841e2e080e80c5c1db402be015d00bd8058c0e0a073d039081c7c0e7e066b0663819dc0d520003033681bd41dfa0aa306be80c34173a06c90372807ac09a500d7833b80c040e7a0721038f81cfc0cd60cc7003683934101e0835078b805f400760aa28009c00040cf6013b0382819dc0d520003039081c7c002600d703448062c02c602b100bd8089402be020d03ef81db404b2081102aa8181c0bfa0687069e8376404ae02a2812cc1aa40d96075b03ab8084a04af0677000181a2c034a010907248203c0cde02c9016382a8402d5020d809d81c140cee06e500ed8095c041a068706ec806ac0bd6068b06208069204af06a90001825e40476016b03b3835f40aaa06cb03ad8084e0122066c8106c076c0cee0315037281c140e42071f02fe8179c1bc20c9b03fa83b0c0d1601a503ea807dc039a0867072381a041e420f5080c5c035c0d1200130000819ec02760705039e81c840e3e073f03358331c0cee06a900018054c1a7a068700c5825e40bfe05fd02f381a0c0d1601a503728076c0dd601bb00eec2ab41431018b8000819ec0e0a013b039e81c840e3e073f03358331c02a60d3d0343803dc01ae06890009819dc0d520003011d8062c0fbe076d02fe815540e6e06cb03ad81d5c09a6066d00488297c0876017780bb82e7203170001033d81c140276073d039081c7c0e7e066b06638054c1a7a0687007b8055c02a20681006b81a240cee06a9033c81d040cd2074305bf82be40dca031500ed83b74039607d50453804dc031605e702a481a2c034a0131037581ac4119e05fd050c4062e0d12023b03438000c0cd609af02cf816840ade0d1702b68161c0ce60b190076813d4140d0137833b80f84079a03db03398350c0cd900d78009800040cf6013b038281cf40e42071f039f819ac198e0003009b81a0c01ae015300ab83b741a7a015100e681f540d0e068102f98159c12c2097902d48161c166d00d7809b81a0c0026067700018058c01ae097902f98178c0d0e068b00d28373c1c8d00d78112805ec02c60677009b81a0c0dca00130000819ec02760705035481a4415f20679039081c7c0e86073d02818140409fe066f05ce832cc0de20df500ee822840faa08a9044e82264163a018b069e8373c063a020d04e28084c0eb600d680c5c144409e604fb00ad819dc0dca073d039081c7c0e7e066b033d8331c0006068702b38062c0ce201a503a88390c103e0b23033a81f9c100a05a7005c8123c10420666810ac3a4c0cd9018b8343814040cde06f10288805740e7a0721038f81cfc0cd6067b06638000c0e56072f05c181f840ec6044503d68371c0f0a075b02d3819b401aa0100809bc004c0002067b009d81c140e7a0721038f81cfc0cd60cc7033b81aa40006067903a0819a40e860b7f057c82f540eda05f7033781eb412f206f1011f81ccc0eb60751027d813cc0cda07e506ad800ec0ce6013700ae80404154600d5006881a1c1cc208a6809bc17dc0e7a0721038f81cfc0cd6067b06638054c02ae0f81009b815a40d0d013783438000c0cd60151007b81a040207096106ae4004e0002067b009d81c140e7a0721038f81cfc0cd60cc7033b81aa400060013018d80c840626030901918095c0d0e07df0477823b40eda010300c581f9c028a015700ad805ec11fe097d033381b8403820b830479804da0317047d02c1812f41a8a08330061c16d40bbd0013833b81be40002067b009d81c140e7a0721038f81cfc0cd60cc70354819e40e82066903a182dfc15f200130344808bc018606c9037281b840dba06d703ef8229c115208ab045681a34112a010300c58085402a60157069e81274149e06870406837cc0d1601a5070a809141606010904ba8090605ee02e6810ac1c840e3e06770354800040cf6013b000981a24018606e503ef81db40d920679039e81cfc0cd60741033481d0c16fe0af903708229c1bf6066d011781be40e0a0cc700ae8057c04d60091012f81d5c1d760f9107be819d4133e02118059801820317076d033d81c140e7a0721038f81cfc0cd60cc7032a8060c04be0245075d8062c11da067103a88392a030707050136809ac02e2018300ab4040e0eda0677037c81cf40e42071f039f819ac0cf60cc7039581cbc0fc20dc70115811140842068b00d28055c04d609748061c08bc0cee06f9033d81c140e7a0721038f81cfc0cd60cc700618040c0fc20763039081c7c0fc2022f033b81be40cf60705039e81cfc0cd60cc7039581cbc1b8e01310222810840fce078900ab8089404d6025f00fe83aec144e068280fec19c4034a01df83a883e8202070677037c81cb40e560103007a81a0c0ce201a503a88390c06ee0189833a82f34120a00b300bcc3c840cd90131839581c840e3e072f05ac4030e0e7a0721038f81cfc0cd6067b066381cac0e5e01630134821ec02a60157012f805440312068103f081d8c15f50013833b81be40002067b009d81c140e7a0721038f81cfc0cd60cc703548000c0e56072f0009804c402c6026901788054c02ae0d3d00a881a1c0d0205f3007b825840186087b00bc8077c04820b37012f8108c03120b5480efc000c0e42071f0610815640cde075b03a8808d41e7e07e480bcc1a1c02c60677037c81cf40e42071f039f819ac0cf60cc7000181db40ec60683033f83b74138e07d5040f806920187068702f981cf40185) (ReplayFast.packedGroup 2 0x7e50358808ec0dd60b83036481b940dc2017d045383bf415960d7d03f382e7414f601eb05c54035e0eda067700af8096402b602f3016c8058c00260001033d804ec0e7a0721038f81cfc0cd60cc703548000c0cc60731034582fdc060200d702fe8154c0476018b013083c841e2e020d01ef80a9c01ee047d024c8121c0fce066703ea825cc0dc2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd7833b8057c04b2019b00bd8004c0002067b038281cf40e42071f039f819ac198e06a90001819e40e82066903a182dfc15f2076d006b814bc0a42051f01158148c0f5e) (ReplayFast.packedGroup 0 0x19b843381f84194e067080c5c14bc0fd5))))
def a18 : List (Nat × Nat) := [(9,0x3c41dc0c004581a009a005), (97,0x10007f83f41ec0f507703781ba07e), (107,0x5241f80f1070830011607d03801a009a005), (129,0x8003f41f20f407883a81d00e406c035c144078), (152,0xee06b834011604e), (155,0x1f20c005c826411608003e81a0040005), (187,0x9683300d805c0280134092005), (188,0x8b03e810407a028), (193,0xb8833c1980c803601a009e04d0248110018008), (196,0x14007f830017e0b604582000fa0710308104060020), (197,0xff07c83c41de0e806b82e0132078), (205,0xa003c41d80e806002c011608604202000fe0700270104078020), (238,0x7002000fe06102e014009e0300178080018008), (239,0x1fe0f1057829811602e), (254,0x1e20ee060029811602e), (262,0xa003001600a904581fc0fa038), (264,0x12805401a008203701800a404c008), (265,0x2580ac054022c0fa04d02080c0018005), (266,0x9402a011606802080dc06002d), (288,0xb883f810007f03d01b80bc03e), (299,0x4601a809804302100f20570208064010005), (300,0x9603c416208b03e8134082005), (304,0xa483f81e20e106002a011607d03801a009a005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd60813ac1c7c0e4200030343817cc04c207d503b681cf40e7e066b033d8331c0e5a072903ad807dc0dc2022307bc8056c000e00490462819cc067e056904e682074145a0499001d833a41dc2036101c780e640f69026182b380956090e059e8111c1a1c00060721038f803dc038e0a3302cf407de0e42071f03358017203870721038f8051c0fbe0015047781a1c0be60001033d804ec0e0a073d039f819ac198e06a900018070c0eb603db01e48199c0ce6000506738012402a600f700e3807040faa068100f9c159c09560a890632816a20093072d039481c840e3e08c505c980122038706770343803540e3e0721000a823bc0e7a073f0335800040cf60cc7033681bd40386015d002f81eac00c207e5033980134145d01c3833b819b40dea0687006a81c840e3e014703ef81db4002a08ef02f98004c0002067b009d81c140e7a073f03358331c0d52000300a98055c01ee01510340825841dfe01c300f280ecc199e066f018482f5203cb0677033681bd40e42071f03ef8005411de073d039f819ac0002067b066381aa40cf20741033481d0c16fe0af9036481b840fa208a703ea80f3407820673033a835ec007e0a8080e1c1a1c0be600030335819c404420517028e80eb41632056502d44051e0e3e0721000a823bc0d0e05f3000982fdc0002067b009d81c140e7a073f03358331c0cee0003033c81d040cd2074305bf82be40dca030b00a38070c019207d502b38035403ca0153007b806f4039605a903408229c075a058b01ed819d40cda0105037a829e203cb0677006a80c2c0dca073d039081c7c0e7e066b06638000c02c6022500ae821bc0ce20751002f83c5c07b60127033381be40de20a7700ebc2f540cdd005f833681bd41e72005e806ac035407be066c80e1c19dc061606e5039e81c840e3e073f0335819ec198e072b03978322403f601f3010081f840ec60525022381f941b8a015700b18219c1c8e0baf01e7819ca028f0677018581b940d0e05f3033d81c140e7a0721038f81cfc0cd60cc7000181cac0e5e00d703f081d8c0a4a07e500a38322403e6020100fb8111c0d020dc500ab8058c10ce0baf0339815a40b3e045d02d34051e0dca0687033d81c140e7a0721038f81cfc0cd60cc70001803240faa056702cf803dc090e0dca806bc0c2c0dca0687033d81c140e7a0721038f81cfc0cd60cc70001807ec019207d502b38167c090e0477001881f9a0193070506868070c03ae0c12800ac004c0002067b009d81c140e7a0721038f81cfc0cd60cc7033b81aa40006067903a0819a40e860b7f057c8035c02a60157069e805440d0e0681007b800540d0606e5018a8076c1dba01cb00e681f54114e02a700c581a2c17ee00c902a0814fc0a7a006d00a382864029601fb01118219c0ce20525028b8147409920d6f058c815b40b46058b02c4803b4020a067480a3c19dc0d0606e5000181cac0e42071f039781f84194e0dc503f28111c109208668076c286403f602f504b5403260d0e073d039081c7c0e7e066b0663819dc0006059f02d0826bc0ade056d03c0816240ce60b19033a803b4015a0517028a80414101e07e5033f81bac139100158000819ec0e0a013b039e81c840e3e073f03358331c01ae0153069e81a1c01ee015700a881a04002606770001819e40e82066903a182dfc15f2076d02fe83bfc002a0315076e8072c039a07d504538167c0b420ad904d7815b40316058b03c082c640d1605190064400560002067b009d81c140e7a0721038f81cfc0cd60cc7006b8055c02a60151034081db41dfe014b069e81a1c0bfa00f700018005411da0acb02c1812f41a8a06670419811bc038e044d03ea400560002067b0382804ec0e7a0721038f81cfc0cd60cc7006b8054c02ae0151034081db41dfe0d3d0343817f401ee0013033b81aa400060bf70180800540b3e05a1056c8160c0b16067500648199c016a01468064c19dc0cea010503b681c840e3e0747070d837ec12d6066d00f280882002b06770180800040cf60705009d81cf40e42071f039f819ac198e00d700a98055c02a2068103b683bfc1a7a068702fe8004c0d52067903a0819a40e860b7f057c80054072a0673007680324028e08a701ed804dc0782066d0361819d4007e0d13056580882028f0d3d0343803dc0e7a0721038f81cfc0cd60cc7033b8000c0dc201c7069b81f540ce209af005cc15b418690015833b80c0400260bf70000819ec02760705039e81c840e3e073f03358331c01ae015700a9805440d02076d077f8051c1a7a068702fe803dc0d520003033c819a40cc60731039681cac0e8205a906a28162c0afa0589033a8041401720405012a8199c0dc20d370338808840ea2051701bd80f24041a0d5d0475819cc05e20d3b038a832b405d20015040a409560cea05fd03b6819dc0e42071f01ed8386c0cda0221049c8079605da08f080e6c19dc0cf2073d039f819ac0e82066903a182dfc15f206e500e5804dc114d01b38343817cc000609610335805ee1a8a016b82b282caa01af00130000819ec02760705033b81aa40006017b00af809ac04b2019b006b806cc062e02c301628298c02d501b3833b800040cf607050009809ac033600d701128000c0cf2073d039f819ac0e82066903a182dfc15f20721038f806cc0d0606e500ed83784035607f5076181f540d0e01cd04538159c0be6013702cf406ce0cee0001033d81c140026026b00cd8035c00060bd5033781bc40cee0001033d81c140026026b00cd8035c0bee076d000182f5402be0259039e81c840e3e073f03358331c0d52009100be806cc1096087f047e808aa0367067700af809640eda06a90000819ec0e0a001301358066c01ae000305ea8024402fa016303458044404c1019b837c80954062607a2806bc19dc02be025901128058c00260001033d81c1400060679039e81cfc0cd60741033481d0c16fe0af9039081c7c01ae0683037280c5403b601ab064d81fd41d86068700d980734114e0681009b80a9c00da018b0345828640335) (ReplayFast.packedGroup 2 0x721038f81cfc0cd60cc70394819b415460aa70021c010c007601e303394051e0e3e0721000a823bc0002067b009d81c140e7a073f03358331c0cee06a9000181a1c0be6014703ef8070c04c207d5013a819b40dea02770707819cc1a9e027b80068317a04ef073d039081c7c0e7e066b033d8331c01ee047d024c83de40fce066700ad81b8401a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e30149819b415460a9f002140a4e0cee0dd9033c81cf40e7e066b03a0819a40e860b7f057c81d6c05f606c90370837ec114d01e3800181be40de201d680e1c05740e7a) (ReplayFast.packedGroup 0 0x21c1ca40eda))))
def a19 : List (Nat × Nat) := [(10,0x3c418008b03e81a009a005), (33,0x28012807e83c41c20c004581fc0f20680248104010005), (36,0x2920fd058022c08803500a0030010005), (47,0x2500fd05782a011606802080e0010005), (92,0x7c83d41e40f1077835415e0a2), (100,0x19008003401840bc0550268124082008), (106,0xf905c822c082039), (107,0x8003f41900b804581fc0f0068030813c09a041), (118,0x7f038010007f03e81d80dc06102e013c07c020), (163,0xfe078830011607f03c01a009a005), (181,0x7f83f41f20f507903c41de0a2), (189,0x3fc1fa0f907903c41de0e806c035c144078), (205,0x17007883bc0fa071034014009a041), (217,0x7f83f41e20ef06c035c116078), (225,0xa483f41e20a804581e40aa0490220104018005), (230,0x3e41800b904582000fa0680308164092005), (235,0x3f41e20e8070822c0e002c), (241,0x1fa0f1070822c082031), (242,0x7c83c41b00c005c82a01160680300134042005), (249,0x8003f41f20e807083601ae0d504a01e00c0054), (251,0x3841a00b805802a4116018), (273,0x8003f417008b03c0164092019), (298,0x8003e41e80e80708354170078), (304,0x8003f41f20e80708354170078), (314,0x1fa0f107083201700a904581e00d00500220104018005), (315,0x7e83e41c20d9064022c0d00550280104052005), (317,0x5402100d005502200e006a0300148030010005), (329,0x14007883401800a904581fc0f2030)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x263013680b7c04d20003033c81d040cd2074305bf82be40e5a0729007c4014e0cee0721038f8004c0fc6068b01848027c0d0e0a0d0000819ec02760705039e81cfc0cd60cc703548000c0e5a072903a08035c04d2026301358054c02ae00f700a881a04028e0109002c8100c00ca066d015081ed40b1201850780802241c4a067301da8168c074603a7002980e140706091501b5402260e42071f03f181cec02620efb066481b940d05006580a3800040cf60705009d81cf40e42071f039f819ac198e0013006b809ac02a6015700a8809b405be026903458027c00ca07b500c281d4c04e90065802c8051c0002067b0382804ec0e7a0721038f81cfc0cd60cc700098035c04d6015300ab805440d02009f0343803dc04e202f70134819dc0fc6068b0184828340d520003033c81d040cd2074305bf82be40e5e0065047780a8c01aa00b500568229c130206730707815a40d0605a3037283b741e620f3303ea81f8419120d41041b401960cee0109039081c7c0fc602470132809a406120a0d000183c8418a60ef504338203c0ce608eb002681b8401aa098103de80d7c055a066e802cc1a2c0cee0147008481c840e3e001303f18091c0002067b03828035c04ca0263013480c24013e0687050681cf40e7e066b06638000c0e5a072b03a0805b40cea0405015081d3406fa00590032802240d12020d062980354016a067304c081f3406b60a110156c011c19710089833b81cf40e42071f039f819ac0002067b06638098c0542074d00848027c0d0e0705009d809ac02a600f70132809a4002607e30184828340d520003015180354016a00ad04c0819cc1422035b03e68383c046a00470341801dc0dca0089071540a8e04d206770184819e40e7a073f033581d040cd2074305bf82be40e42071f04378391c0d9206e103ef8229c130203db03dc83c940665006583a68098c04d20677039081c7c0166020d003283ce411dd02a18478819b202db068b033b8051c02120001033d81c140276073d039081c7c0e7e066b06638004c01ae026b00a98055c02a20681004f81a1c01ee0263013680b7c04d207e30184828340006067903a0819a40e860b7f057c81cb40e52058900b68061401f30275033683c041c4a067301da816840b46057902b9815bc0d12060d03ea8386418fa08a70079c03cc01f20747019b80e3406d50275834381a040b1200f7033b81c840e3e07e3034580c24141a070500018198c0e6203bd02d08168c0af206890306808bc1e420d1707748219c05a20c7d064a834bc03cb06e1036b80adc10890185804f81a1c0002067b0382804ec0e7a0721038f81cfc0cd60cc701358054c02ae01510340816240cee0109007b8099404c60269000981f8c06120a0d03548000c0cde023500c28234c10ce0127079f803cc01aa02a90522823ba030b068702c481aa400060679039e81cfc0cd60741033481d0c16fe0af9039081c7c0d9206e5037081f7c114e07a701e0819b40b4200910514405b6013e06870000819ec0e0a013b039e81c840e3e073f03358331c04d6015300ab805440d020589033b8004c0fc60309050681cec0e9a074b01b880dbc0262066d0780819bc182a03a3006a83d82028f0001033d81c140276073d039081c7c0e7e066b06638004c01ae026b00a98055c02a206810131819dc0fc6068b01848027c0d0e0a0d0338804a40e6e073b039981d340e9601310336819bc048a0e27010a805b40ce607b5006883c4a02530671033b81cfc0e82012f07218315a01af0677039081c7c0fc6068b018481cfc0e5a072b03a08300c1106066f033881d2c0309009f833b8004c141a0721038f81f8c0002067b009d81c140e7a073f03358331c1eee031b00a98058c04d60c03012d8027c0d160883012480052013f0721038f8004c0fc60001033d81c140cee031b009d81cf40e7e066b066383ddc02a6026b0420808dc141a025b06018058c0d520b95000a835dc1eba0683004f81b94061e087f0021c023c025100158337819dc0e42071f03f180c6c141a072d0395819c40e960e4301bb819d41a320e5a8009c00040cf6013b038281cf40e42071f039f819ac198e06770354819e40e82066903a182dfc15f20013000a823bc008608ed02908147c0fca067f006b834f402a60b83036481b940dc207df045381db41bf60b8500e181f5201af071f03908004c008608ed029081f940a3e067f0358819dc0dd600150477800040cf6013b038281cf40e7e066b066381aa40d0e00d7034181b9410fe015300ab803dc03660a4e806bc1a1c00260721038f8010c11da051f033f8144c002a08ef0000819ec02760705033b81aa4028e00d5006b4051e0d0e05e3000181c840e3e066b0130809d4054207d5033682c8c04ee056502cf4035e0d0e071f03908004c008608ed029081f940a3e067f0358819dc0dd600150477800040cf6013b038281cf40e7e066b066381aa401ae066d00a3819cc076a03cd033a8199c0dc20c1680a3c19b40e3e072100098010c11da052103f28147c0cfe06b1033b81bac0002067b009d81c140e7a073f03358331c0d52067903a0819a40e860b7f057c837a40f5608a703f4812640dca01e4806bc1a1c0cfe067b038281cf40e42071f039f819ac198e000301ed80f240cce0673037083a7c10fe07d500ab8207c149d0043838f81c84002a08ef0009800040cf6013b038281cf40e7e066b0663819dc0d52000305fb8010c0d0e014702f9814840a3e05d103f2819fc0dd606b1006b81f7c054200d5015181d6c103a03db03398199c000a0e9f002481f541d3208048151c1c7c0e4207e503368250c0f6a03c101da8199c1bd206728150c1a1c0be60003039081c7c04c2027502d081f541d46066c806bc19dc0dd60687033d81c140e7a0721038f81cfc0cd60cc7037280c2c01ae00d506674010e0e7a0721038f81cfc0cd6067b0663819dc1a7a0dd901828054c02c6022500ae8010c0d0606e50723829840ce2029b829281f820087073d039081c7c0e7e066b06638010c0ced) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x249012d809ac02a6015700a881a0404c6009f034381d040f6a058900c2801640e9607530201819b41e020065006a80ed41da90065833681c840e3e07b5033580e8c1b7a0856802cc1a2c0cee0721038f8004c0fc603090506800040cf6070500298092404b60185004f81a1c0276073d039f819ac198e026b00a98055c02a2068102c48042401ee) (ReplayFast.packedGroup 0 0x598000819ec0e0a013b039e81c840e3e073f03358331c002607e301848283400a6))))
def a20 : List (Nat × Nat) := [(9,0x1e20c004581a009a005), (10,0x2e014007803b818008b03c81a005c02c), (33,0x2800c004001bc08203c01800bc04000f), (41,0x3f81dc0c004581a009a005), (44,0x3f818008b03f81a009a04101f00d805e005), (50,0x3d81de0d705f02e015c0a804b022c06c02f), (79,0x18008b03c81a009a005), (107,0x17007f03c01dc0c004581a00a004d), (121,0x3d41c20d805c02d41600ad055026412c08c03e810407a018), (148,0x1fc0ee06002c011602e), (194,0x2e20c005b82b011607f034013405e005), (242,0x3600fe07d03d81e00c005a02c81580a8041010807002400a), (333,0x1e20ef057821810804e), (336,0x9402a011606802080dc05e008), (337,0x2e20fd07c83601900c0054822c0fe07103400e005e00c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3db0130404960e42071f03ef81cf40e7e066b066381f841eba044903b082a24180207d503a38199c038e00070417401860e3e0721033b8004c0fc60001033d81c1400a60077008281f7c00f20163013580454062608ef00ae80314013e0687050681cf40e7e066b06638000c0cf20741033481d0c16fe0af903708229c024a066d002f801840fca0e090528404960cf2073d039f819ac0e82066903a182dfc15f2067703708229c0d92071f03908004c0fc60001033d81c1400a60077008281f7c00f20163013580454062608ef00628027c0d0e013b066381aa400060e1101ed8260402560673050280122022b0677050681c840e3e07e3060182e540cde0f5d06bb819c40e960e550089c3464025d007980298027c0d0e0721038f804140fbe05e90062819dc00260a0d03f1800040cf6013b038281cf40e7e066b066381aa40006067903a0819a40e860b7f057c8054c02ae015103408160c097a05a102d4820cc072a0673008a8044c0d9206e104ab8229c0cfe03c101ed8052c0cea066d0237835ec007e044d003c404560d0e0583033b8000c0cf2073d039f819ac0e82066903a182dfc15f20721038f80c4c061208ef040f816d40faa05db04fe8071c1a32040701e08229a0227009f03438014c0e42071f008281f7c0bd200c500018160c0b4205a901ca819cc097a0833003b8004c0fc60001033d81c140cee072d03948044c00ea0b8102de816ec0cde010983a980d9a020b00c5003b8014c013e0687039081c7c002607e30000819ec02760705039e81cfc0cd60cc7033b81aa4000606e501908044c00ea05e104e6819cc1702066f03a98023c02a60edd00de80932011f0721038f81f8c0cee032103728283402c6026b043f82f34024e025b05ca8023c025d00c5803b8027c0d0e06770009828340e42071f03f1800040cf6013b038281cf40e7e066b066381aa401ee015300b18056c04d600b5034181b940642007100938044c00ea0125043f807fc0cdd00b5839081c7c090e0499023e81f540cce07e703708358200ef0053004f81a1c0e42071f000981f8c0002067b0382819dc000600d5003b80c4c06460321047781f7c04c207d500688126404ee0667033680314016a0673057081ed201a30687006a8000c05d50077833b8027c0d0e00d5002981c840e3e001303f1800040cf6013b038281cf40e7e066b06638000c0cf20741033481d0c16fe0af9003b819b41a9e00b30068819cc0f6a08a702c2802b410a205a1073b81a0c0bc207d50787803ce04d60d0c8056c19ec0e0a073d039081c7c0e7e066b0663803dc0932048f00a981a0c0faa0225037282f3a00ef0053004f81a1c0cee0013050681c840e3e07e30000819ec02760705039e81cfc0cd60cc70354819e40e82066903a182dfc15f2072d03948016401ee015301358300c1e1e012b033781e7401fe033d033982314018a000d05438229a00b30677034380354141a0721038f81f8c0006005902cb816140552059f033a802b40ce6056f018181f5200b30687039081c7c0fc606770001816840b4605e102f481a241e1e068301178345c1e4208528029c027c0d0e06770009828340e42071f03f1800040cf6013b038281cf40e7e066b06638000c0cc60731034580c2400a60249012d80b7c04da026b00a98055c01ee01510340801640ce2007703da81624020a00d502d08168c0af206890306808bc1a2e0d2f007981d341e420ee9017180b4418fa0c9500f2403ce0006009f0343800040cf60705009d81cf40e42071f039f819ac198e0677000981f8c0d16030905068014c0492025b01358054c01ee015700a881a0400ee07b502c48041401aa05a302d0815e40d120d170306801640ce202650354819e40e82066903a182dfc15f2072d0394819b41e020ef906a780344012207d503398229c0e9600f3063e4041600ee00590338800040cf60705009d81cf40e42071f039f819ac198e0677000981f8c0d16030905068014c0492025b01358054c02ae015103408027c0d0e00f70131809a401f2012701048044a01f30687039081c7c0f6a05890001819e40e7a073f033581d040cd2074305bf82be40d9206e1045380f040f4e032f02d1819b40f56033704d3819cc01d7038701d2401de00b206710000819ec0e0a013b039e81c840e3e073f03358331c0cee001303f181a2c06120a0d00298092404b6026b00a98055c02a20681004f81a1c01ee0263013481aa40d22072d03948041400ee066d010a835ec0166066f033982154101e074b01f8824aa00ef06770345804140ce2026d013480c240d0e000303a6801dc01d601470343819dc061201050075819e40e7a073f033581d040cd2074305bf82be40e5a0729039081c7c101e01270106802240d9206e50370823bc144207df045382604046e08ff03dc83c8c066500eb833b8035407b60f630093401de0cee068b0082809a4061206870337801dc01aa03c904078039e01d60672803bc19bc0ce2074d033b81a2c020a026901848000c011200b50056826040ce60077005982b7a00ef0677034580c2404d20105033780224015a0673061b808d404ca02f703438000c0cc60731039581c840e3e0cb904ad801dc11de01150073838ac1c1e056903418168c051e02e504d0807ec040208de8044c1a1c0cee0003039081c7c101e01270724803ac0dca08ef03398383c0fbd0059804f81a1c0002067b0382804ec0e7a0721038f81cfc0cd60cc7033b8004c0fc6068b01848283400a60249012d809ac02a600f70131809a40d520109002c80a84011200f903378061402da02710151839240d1102718001819e40e7a073f033581d040cd2074305bf82be40e3e00b3005a8229c1302035d01af81cdc008e024781998003c118d016d839081c7c0f0603750475833aa01f306770184809a40e7a0721038f81cfc0cd6067b06638098c05420089000181d4c01f201478059802d4015a09810739403e604d20721038f80834054608ee8044c19dc01aa03db07b1821ba00b3068b033b8042400b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13b07d083e340dd2004d00a28055c02ba09830031800361de206728000c1aa400060679039e81cfc0cd60741033481d0c16fe0af9039081c7c0cee0001033d8331c0e0a013b000981f8c013e06870029801dc018a010503ef817a400f2016300ad8057404d601150189823bc00c2012505c1819c400be0e110095819cc0092000d000281f54114e) (ReplayFast.packedGroup 1 0x13839081c7c1cea05a1042881f9c1d660581033a81cd40d4a073304c082bd40e4a08e10423836fc0e0a))))
def a21 : List (Nat × Nat) := [(0,0xc004581a009a005), (6,0x30416008b01a00a404a005), (9,0x8003fc1f20e807083601820b805102641160780340134030005), (44,0x7f83c01b00c0054822c100078034014009a039), (68,0xa003601800b804582000fe07801f00e006002d), (71,0xa483fc1e00c0058022c0d006102800e0018008), (86,0x1f20d906402641160800340134088041), (90,0x11807c83841b208b02080e0010005), (104,0x7f83f41c20d804581e0082039), (115,0xb4045810407a02d), (117,0xf607a82e016e0b5053025812a036), (121,0xb883200d006102a8134092008), (124,0x2500d806b82bc11607803401040700360180084010005), (132,0x3b01780ad05502a411802c), (137,0x1dc0b0045810407e02e), (138,0xb805001fe0f00708300116080034014009a038), (182,0x1de0b6054829c11602f), (291,0x2e20d805c028013208b044021008802400c0030010005), (312,0x2e20d805c02a414c08b02201040720370168030010005)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f1037381bcc082206710342833cc06e6086d033d83ddc02a50027833980f1404c600dd0013819bc0eaa0a9101f183d2c0dea040e8013c0f1404ca0263037783d2c0eb2062d03188103c15d2062f001f4005e0cd60721038f8004c1a560001030081aa4000603d50014800ec005e001701318231c000e0005001381f540ce6056f02cf818640c260dad07a581bbc0cdd002f800181c840e3e013b00a181ecc11c2076902194005e00020029001d80f5400260601000181c840e3e002f000380014004e07d50339815bc0b3e06190309836b40cde06ef07a5801fc02ba0017052c82dcc0c2e003f843481a220077003f001d819cc0cde07550778400be0052000101ea819ac0e42071f0009834ac0c02074903548000c118a08c1000b81d740eda0dfb072c819ec0e0a015306658071c0382002f02cf81f540d02085502b782b641c6e0d4a800bc1c840e3e07e3037b8005c021702350059c3ea400a50017839081c7c0fc60709012e8206411da001703d981da41cb20ebb002bc1d3c0ce10017833581c840e3e0d2b03a48015c02a60159030f8005c1d620a4e802bc000c199601c1073a81a020053000101ea819ac0e42071f0009834ac0c02074903548000c0e560729033682bd413220f7103ac8264c008e06cd03b681da40eca07e3033d8014c0276002904638015a0053000103a483dc40ed2067b009d819b40eb20721038f81db40fc60053057a8000c07aa099103b2832bc0d9a066b0009834ac0d520007000280024005207d5033981ffc095a009f82b78115200af067b009d81c840e3e07e3033f8000407aa066b069581aa4000608c5045e8054c02ae017106658088c149e017f0344839d41c2e0ada8009c00040c02074903548000c0cf2073d039f819ac0e82066903a182dfc15f20721038f8229c07aa004d000981a2c00ee067b0382804ec00ae0735039d81db40ec2033303f1819fc001e02450006819b41786005300238231c10320adb037c81bcc05fa040f0537819ba008f033d0023819ba00a70721038f808bc00a5000d839081c7c0fc60001035481bdc001a081906878014a001b071f04638244400190073837b81aa4046a003b04638097200af0001033c81cf40e7e066b03a0819a40e860b7f057c8229c07aa0077033d804ec0e0a004d000981a2c0c02074903548000c0e42071f07b88027c0ce2074f07068042c0dee005700398054c02ae0ccb00a8816840d020eff056c8161c0b160245070d819d4108e0ee706398265c0f8208ef018383c9c0266025c8039c1bdc0002015d0135802cc1cc60818802bc00040cf2073d039f819ac0e82066903a182dfc15f208a703a483dc4021606f7004f819c41c1a03d5003b819ec0276070500268004c0c0206a9039081c7c024a066f011a800ec024e015d00af83d2c122a0073002b804641b3607b48093c1d241ee206f70338838340e9e067b03458013407aa0601000181cac0e42071f03358054c02ae0ccb00a8816840b3e0681077f82b640b0e058b01228386c0cea084707c883b9c1aae021b0639815941c160c708092c00040cf2073d039f819ac0e82066903a182dfc15f208a703a483dc4021606f7004f819c41c1a03d5003b819ec0276070500268004c0d160601000181c840e3e0d810092816840b3e078f00598057404c6015300ab805440d020eff02c38091416320d0f02b2823ba01670721038f83d2c024e00b307a481ed415ae06728093c366c1b5a067506bd819ca024b06f7033d8332c0c9a015306d680574023f0a9f03394042e0cf2073d039f819ac0e82066903a182dfc15f208a7000081d24013e0671070681d3c1ee203d5003b819ec027607050026818040d5200030342838dc0aa60ccb00a98057402be010b05ea835f40a12068903ff8076c03d6097c8085c00040d52066f0377800ec047e0a9f0551801cc0ce6010581f382962013f0001033c81cf40e7e066b03a0819a40e860b7f057c8229c0e920f7101ea801dc0cf6013b03828013400260601000181ba4013e0685067981d741bf6055301538332c02a6015d00af83d2c153e0dd903398296415d20dad077880f9c0d1200c58434819ba013f074907b881ba40e42071f030081a2c00060a23033d81c1407aa00790687823bc013e075d07938292404be097504be825a41d0e066e804fc1c7c0e420d0f04778097411060e64803cc1c840e3e060103458000c1446074907b8819ec009a03d5017b8099c04d6015300ab8332c02a205a102cf81a040b12058b077f819d40d620e1b06f88042c1272074f04b580c24060e040f0477816f412f900778000819e40e7a073f033581d040cd2074305bf82be4114e004d03a481c840e3e0769061381c941cb20f71000781b2c0eba075503a781f8c0cde07e50384801e2009b0749039f81c840e3e073d0335834fc198e0a3b07b84004e00020063033c81cf40e7e066b03a0819a40e860b7f057c8229c00260ccb01ea818040e920721038f801340ce2074f055b80ff41cce0e59009783a3c0a5a05210135838740fc5004d80008018c0cf2073d039f819ac0e82066903a182dfc15f208a700098332c07aa0749035481c840e3e004d003b83a3c0ed20c270392839641ee2000f036581d740eaa07e30337801e61d760235001d8006404b9007780008018c0cf2073d039f819ac0e82066903a182dfc15f208a700098332c0c020749039581c840e3e072f03f0808ac1eba0eaf022481d840fc60657018c8136c088e0f71037683b9403de064f031a8098c1f2a0d07054f812dc19f606728031c1c840e3e0707037e83ac40fc1004d813581c840e3e004d03f0808ac1eba0eaf03f18018606320ee48026c09ac0cf2073d039f819ac0e82066903a182dfc15f208a701ea81d240e42071f002681d6413020b5703b681f8c0dda024b06618097400a70f270477401360d62026b00ae81c840e3e066d052b81ba40f6a0f4b043f80fe4023e029f052d82d9c0fc500138000819e40e7a073f033581d040cd2074305bf82be4114e03d503008000c0025) (ReplayFast.packedGroup 2 0x22300e083bb40b4204d303ea81a240d020787025682b6419d607d7071b81a12000b026b0132819ac0e42071f0009834ac0002060103a48000c0d3200070002800240faa067302b780f140b3e0027033681d641522066f0014800fc0c960cb9047782e5c1b160809036683de2007f066f01e28103c15d203e7001f400a60cda075903a48000c0d8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa068002c19ac0e42071f0009834ac0002060103a481aa40006026d013580014118e003b033681d6407a6004704c880d840e6a07270475819ec0e0a015307bb8072c038e) (ReplayFast.packedGroup 0 0xf068b0700833ac008a066f01b582d3c19a603eb011d81f8c05fa))))
def a22 : List (Nat × Nat) := [(2,0x17107c83841b008b0340134088005), (3,0x3f81f80eb07303301940c105b02c01540a7052023011608604201f40e805c02801340880350130094018005), (6,0xf0058022c0fe06e034014009a0440148050010005), (9,0x7c83841b008b0340134030005), (11,0x7c83841b009904581a009a005), (23,0x3841b0099045813408a005), (29,0xc104580a404a005), (31,0x12c08003e41820b505802b014008b0268100060024), (35,0xa9052822c04a005), (38,0xe10608264116009), (41,0x1820b004581c40da04d), (43,0x6082c411602e), (48,0x17007803bc0f207103401840a002f), (49,0x1fe0d8060822c0a204d), (57,0xf004201c40dc068028013408802d0148050010005), (59,0xe106c032417008b0340134030005), (60,0x5c41fc0f907083601a00c80608264116071034014008802f), (79,0x7c83701b00d506202d4128054), (89,0x18208b03881b409a02c), (98,0x9602b011607d02680f0060024), (130,0x3e41e20c105a826408003d), (133,0xc104581c40da04d), (143,0x12805a02a011607903400c0052005), (147,0x14807f03e41e20e106c03401900c104c822c0e206c034014008802e)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0xf022300e083bb409a607d5034481a04095a056f02b8815b40b060ad903398001c1631
def a23 : List (Nat × Nat) := [(3,0x10007c83dc1ea0f207403981c20d806803281820b805802a81520a7052028814008c045821810807803001640a805002681240880260128064018005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2020 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2020 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2020 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2020 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2020 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 19, outRef (320+i.val) < 2020 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 339) : outRef (i) < 2020 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 339 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 339 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 339 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 339 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 339 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 339 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 339 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 339 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 339 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 339 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 339 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 339 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 339 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 339 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 339 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 339 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 339 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 339 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 339 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 339 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 339 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 339 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 339 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 339 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 339 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 339 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 339 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 339 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 339 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 339 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 339 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 36, newAt (1984+i.val) < 339 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2020) : newAt (i) < 339 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_16 : i < 1024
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
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases hp16_24 : i < 1536
    · by_cases hp16_20 : i < 1280
      · by_cases hp16_18 : i < 1152
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases hp24_28 : i < 1792
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 6319
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-6319 < 339 := by omega
    have rr := routeEq (i-6319) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 6319+(i-6319) by omega]
    change Replay.Sat f (wantedMask (i-6319))
    rw [ne]
    exact good _
