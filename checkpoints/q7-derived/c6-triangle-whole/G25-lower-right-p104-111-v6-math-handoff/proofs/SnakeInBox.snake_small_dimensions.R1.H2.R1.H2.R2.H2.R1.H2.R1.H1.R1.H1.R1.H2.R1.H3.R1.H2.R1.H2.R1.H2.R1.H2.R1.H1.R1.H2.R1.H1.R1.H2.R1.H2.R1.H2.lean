import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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



namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x41423a28e4e3788dae3568cee3928dde36a8ce8fba3eec2bc3eca3698ce424b39d818339e05fa25f45ae2c3c5cf173893424ccc2117709491664aeb2ba85c324823688d4e3388d4a33727d42ac27bc9ee8cd87f105d87e305c844310d042d10b03520d0033f037023308d022d034814e else (if page < 2 then 0x8df96c8108842711856e7117d6d05b295aa0d79611094024f55ec24e55b95ab56895a10454113044157c55ea3c28ec23a58e5a37b8dba3598cf8c8f32411723304c9230e4c2f30d112630e112e8ebe37a272cf9c1ff463f1878f67187462b3d1060f3d0c631446c6303d406153d3d051 else 0x8e02343452914b453115f5bd56f7420107f423166f59b966d6140f823e296073e18f803e216063e1d60560e23f98f3e3b38e6637f8dc635c8d08c543144c52314d6e12cccb2759957562cc5794598178326889ae26855ff26ad76b57f465c1944654597065719596cb57d15f35961657)) else (if page < 4 then 0x6dedfab811e03f8071fcd6a65a967e95fd77f3dfca7299e8671d9ef07251e8079fdee47985be569edbd86f4db686a4da876a0551a546d5235fd551c54917f654a17fc624e4148f4e41f90764138f4a3b68eb239c4f613e390724128f463b58eae39b8e063738d1177190463d08ed23aa else (if page < 5 then 0x73ca23c73c5cf0894dcea883623688d5bcf5c197055c357035c4170b5c49b836e0a1df6e061dc8889aa18761a9f873d5995655f5954055565545f7b554df7f7cee09c827e0fd83fd3f5840128f4a592904bbdcbd806dcbb732e06b80160047352097734e00e73220627f55bea7f45fad else 0x45ad08f3f2cf8b3a44e433550c6d2cd09b21c9c6651190364095a1be87121c0870e2c387162c58be21c68b1e2f98c1a2be86863058aba16c85ba2ed843a10d84460e082c226482e226581f224d89220858932084892e2e880b2034887a2d87e1e2697d4a25a7c25f127c222427a9e216))) else (if page < 9 then (if page < 7 then 0x2b34ac92afcab32aa8a942a10a5e293ca2c242090524008fd23e08f0238c8da23488c1223c88120a056d15ac568159455e155454a14e852a141c4f912a048f541e1cc55b590263d18ec63618d562ed8b6626d86f0005856612583f60ad8005f017ab5e3172d59c1609520d4364ccd207 else (if page < 8 then 0x918c83d636d8c6630188161f57e45f817db5f617d35a4167b593964b58e95e657915e157795d7570d4ca52fd4b952ad49644110fd43dd0ee437d0d243290bb410103d40d902d408901a40410053f70df237c0ded37a0de03710da63660bf42fbcbec2f9cbdc2f3cbc32ee4ba82df4b6c else 0x7ec21357eb9faa7ea1dc97555d3c74edae7680998f62cd8a0588ce8f3a395b2563558c562cde360e8a05280c803200479156215872c894252c813af2c790704eb499b3dd53202668f743dc4794390878b38f478f38f1218485ce3438c8da9362cd7d1e247810ab827a05dc10703940da)) else (if page < 11 then (if page < 10 then 0x761da7d5e15d8e49f9de64b4dd8d6e84cc66e81d7f882ddfd4454d023950cfe4670d0053088b84f2dc5d57ca2d28c0a053814622c8ba62e77f81fdf7eca1e78b421e68b6a2ce8b29de57785de0777d9667c09ef685f9f0181ca14c7bee06f852e0f97a5a01d83e1dfc7ed61837ec613c else 0x913a44d913244b9122447911a44390f243890ba42263ddf6b03fd9dd7315b360f39c3b8170bf5532ddcf7741bc268f92876389a3d34b8d3f53c9dab4811d548621de27621896197e24a886d53a76a9a3f42fd9c354e55373c81d793299c477572131322c7a17779c4f275dd4475edd4a) else (if page < 12 then 0x1fbdfce456119450316f0758584161c1151269400a45f000627251478335ee07c7dac58a18d6800513fe48357a23808e74442904927ac9ea540c77c5fcd7695b1090f10a9836607181b5e45654613984d00c55eb633189e541a1a352816bd85253a84ab245d9156454914e451914244f else 0x5034169623d8046329c3a76b1c0876c09af756845076a1d8a76d9d9b76185704bd5de9455e1714fdd3160facf5d27460c354a988b52b94e36405db176843fe6c85d9576dcf8963f1cde80b9dd340c45e176a627460320fa65b0f2b2b74911309cb136f20d1215ecafa71adb0e440516f)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8339c0e863a18f6415f8d7fc19038169b437e6191a645d91970f1c4e75b5ac086ee2ab07b1e27342497c638c12a30098ed75c0f6e6f41de808718d4448920252cc30012524605df8e1b1310ba626c1da772c5db982a154b243460915c9d9f2f958087791ddc43c1d8b7698ad8300d1d8 else (if page < 15 then 0x37ece140c7c1f54c3130d4c5544d513c3ba0f3c3f70fd91a0468d1a40fd440906c81960b4c1ca0bbe12177d1b286c9d9c47dd21777041c17697db4180e9ed67059b5584d212984ad79e86362b4865217b85e1e58795620069081fe5de5eda88c1bac83462670cb9a706911a3468a1f6e else 0x840a0c075f112481fe0cf6015d45447606d71198fd72f9fc682e4d9a5360f7e074d4e569041317131c42843e13b752db256af2144850e2775c5479e3328ca23ddcc6e764cb0877285b074fc72c4c4d4004665cd62c7cc4b15fa23953edbab85cd311505d40e0ff00433405716341c1f6)) else (if page < 17 then 0x3956461600835c0f7819e0f7d82e89d5656412d6c65d4179254152a944315ed5e3562d5041d6c63bd0e35fbdabe4e21dc82f80c012f4530101f55e96235c3e4a05d4953c6186382ddcd7889407394a14e24f8e4a4f847484f894db4a8cdfa4c14e6f399ce7039949e31d3475341ed441 else (if page < 18 then 0x3358cc9312905776bc1b30f1c2cc2c303d630b43031d4899416014da0ee0f530a750732becad7029528a733118404302107235efa5bed06746285a88489cf3342ce560c9d3da60ccd0d2b185713f105740afcfe050f08e757155c65058eb0917819859b02f415e43230de9b57023600b else 0x37f43937651555182ce4e0c3117b174461939c431346894fd53f09264f553d60f24f7d171417a72a55173e414ff81ba25d171a020040d8da6375886130c84a23c8a1d4419498620d0d45cc5f5b7399d4686b98e06238ad937e5c520f69404101d1704be0e130fb14180fec41639183d1))) else (if page < 22 then (if page < 20 then 0x2c7046377fe2457d8dd487648a487d6914e3f31d6526783f804658193f394dd0240c6b55c518912b5ff70cac7543840ca10cb20180e651863394ce3391c1097d61bcb5be5cd776458103e30993330918f16fc39d0b5d1a532d072e06ac1f7103428724b8cd006509693944dfe3de02d9 else (if page < 21 then 0x4ffd1d2474530e632490c8305047702cf6a4765b9247d9c3876d188c3508f6c47591c73da5a6547a0d3970311d547991e35741d9d76951d702bdd605fb938b5b4c5cd0df5d9a46d40b675d5c0001b9c393059dc75464f5f49494f84a152804a11da301f96cd3135c037671cda5d84e90 else 0x30951e12a7d50c0b68f844e40d2d760c31c309153563e9bd14291f6575451405d8d28c01b43a45f0dd847691dcb4a39c515b44495020908d771582c3d856d24e140bd3d546595e0038d354c5ff8b59689315c84b71354d1464c93b06b1d404e39dcc24c81188459dce477d3970e86207)) else (if page < 24 then (if page < 23 then 0xf2e01982ce07a35e8d7b2ce22608b20e001890600413587e0da5e00107c38a7c2d4f40ebd1f10e3038164dc7490aa14f315e9a2c33d85be0e10b29269d1f31d3e0bf2ba130b546065a0cbc5d3466893a24e498e5b39f6424b21fe34cce503255cd8716d38a310600c49ec0733030d43 else 0x57218a970f4bc74dc84c75ab95c723409623d88b0a20a550d0e2c52d5ad13865ae9c5c470cd440e092928b5037f7335ff8545916e3314cc333482858688c9c34d53b1658dd8f297e0fe12111490fa836b4c1ccf7321507c3275e5b066d78435014662db96442038bde224490a301cbaa) else (if page < 25 then 0x75ad1e40e795364a254e15380970750938253f927c5f2012c6d3064a494465876b5ddb534dc443225c4171414de100533131585da0154d3e2131230247cf6f30812295388d0433d56e433c43ab0ea8cf317c4435194034a0e21c4a5adc50d147d3be2c440a84e496b35a611ee08208ef else 0x24660f88c0d3039092)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x34b24605b5a4605e445c65378d15399c3ef14c4d4a91824609180b226361f879180b2302b1d8375a464f2891c054e7d6d5431246091800ad539c3812ba4a1e4e79d4753b5dbc32b14ee53acb4012980010e68c1b0f3491e8690aea5bbcc2275e4c662b9cb02029d5572ba09ca7711dc3 else (if page < 2 then 0x918246091824609182460918246091824609182460918246091824602c1a4609182460918246024f440f918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609180d4d25fcd590e34b6a9180ca1224cc9c310c996 else 0x763e46091822579180c82918246091824609182460343246091824609182460918246091824609182104918246091824609182460918246091824609182460918246091824604768e66918130291824609182460918246044a646091824609182460918246091824609180f61766cd48)) else (if page < 4 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609180c3691824609182460918246044124609182460918246091824609180cd391824609181dac25a64602cc2460918246091824604c88c1c else (if page < 5 then 0x9182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824600ffa4609182460 else 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460))) else (if page < 9 then (if page < 7 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else (if page < 8 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460)) else (if page < 11 then (if page < 10 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460) else (if page < 12 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else (if page < 15 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460)) else (if page < 17 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else (if page < 18 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460))) else (if page < 22 then (if page < 20 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else (if page < 21 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460)) else (if page < 24 then (if page < 23 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460) else (if page < 25 then 0x91824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460918246091824609182460 else 0x246091824609182460)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x10406202f016cbc25b2f094cbc23f2f08ecbc2332f088cb42532d08fcb423b2d088fe03b01780af580ec05e02bec05e02b005f602f01680ae5211d948447480c4052009c405e029013e7017809c00f9c05e029013e102080840238408202100cc101080640238408202100ee101080740230404201d008e101080740330404201d00ce1020808403f0404201f008c1010807c0330807c032011c202100f80760808403e01d8403e01d008c201f00e80663e11d8f84663e1118e84663a111b603b00f806fb00f806c0176c03e01d00df601f00e806e32111ae03700f805eb807c02e007ae01f00c805fe01900b801e780bc03e00f9e02f008803e7807c02200fbc03e011007cd016807401b3403a011006da01d0088037a01100680171014804401324052011004d201900880269008802400b48044012007,0x9bd098f09790963094d09370921090b08f508df08c908b308860858082b07fe07e807d207a407770749071b06ed06bf069106630635060705d905ab057d054f052104f404c60498046b043e0428041203fc03e603d003a203750347031a030402d602a8027a024e022001f201c401970169013b010e00e200b50087005a002d0000) else (if page < 2 then (0x14f08fe102f814409f4e03701780a004f025011801d4e06701b80bc050027811801d9e05f027803f3c0de05f027e7814409e00fcf037814409f9e05f028813f3c0a204f023d1026811401b6c09e04d025e9024811401364092045004e902c812408b44092045004d1024811c08b9c0ae04f023e7027812408f5c09e049023e2815408a005c5026811400b8a0490228017140ca049022e28154092045a084ee8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0070020a0030010004101e00e0060020fe03f01d807ff01d80bc03ff80ec06e01ffc076037017c101f80ec03f0407e03b017cec25f3b08fce817403e01e00ec06402a00d4e817407a01f00f00760320155b80fc06e017e20410188047880c4052011e204101880a6080c4052011e20310168047880c405a029c405a029008c101880b4053c406202f008f102080c405f0406202f008f101880bc053880bc0520118203101780a7880c405e02d,0xc650c4f0c210bbd0b590b2a0afb0acc0a9d0a6e0a3f0a1109e309b509870959092b08fd08cf08a108730844081507e607b707880772075c07460730071a070406ee06d80674061005ac054804e404b60489045c042f040103d303bd03a7034302df02b002820254022601f801ca019c016f0141011300e500b70089005c002e0000) else (0x17108fdc4223bc0ce04f017ef035813c05fc40de04f017f1037819c05fc40de067027f103781ac09ff40da04d016f1036813405bf40e206d016fd03881b409bf40da06b026f103681ac09bf40e206d035f90348124053e40e2069014f903881a4093e40d2065014e90338124053e40d2067014f9034819c093c40d2067014f1034819c093e40e2069033d8429f610a0d8425f61094d8423f6108ed8423361088ff02f813c03f7c0ae04f00fdf02d813c03f840be04f00fe102f816c09ff40c205d00ee102e813403bf40c205d026fd03081740ab840ba05b00efd03081740b7840ba05b026c081e40c2059f20590248067c81840b2019c20590248067c81840b2049f205902b8067c81840b2057c205902b8127881840a2011c205102480470814409a011e206102881378814409e011c20510278047881840a204fe205102781270814409e049e205102781370814409e04d,0xa910a7b0a650a370a0909db09ad097f0951092308f508c70899086b083d080f07e107b307850757072906fb06cd069f06710643062d0617060105eb05d505bf05a9059305650537050904db04ad047f0451042303f503c70399036b033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x5882b415608db105682ac14bd60bb05782afac15e0ad055f883a41620a9e905882a414f620a90538226a414e0a5044d882a414e0a5e705b82bc14fce0b7054829edc15e0a9053f08304142091e10608284133820a104c8247841820a104ee0828413e091e1050827c133820a104f82670414209f04ed0827c13a099df050827c11f6209104782273c15e091047d7827c12208fcd056824411b920a904c822724152091044d48264122089810388184083020790308106040f2071020c081e40e20618103e81840830207d0388106040fa071030c081f40f20418103e81e40c30207d03c81c6fe161bf8506fa179be85c6fa161be8506fa12fbe84b6fa129fa07b02d80efe81ec0d603bbc85c6f2161bc8506f212fbc84b6f2129bc847ef211dbc8447c81dc0ce057b88586e2141b884bee212d,0x99709680939090a08db08ac087d084e081f07f007c1079207630734070506d606a706780649061a05eb05bc058d055e052f050004d104a204730444041503e603b703880359032a02fb02cc029d026e02580242022c0216020001ea01d401be01a8017a014c01360120010a00f400de00c800b2009c008600580042002c00160000) else (if page < 5 then (0x7883841a2091f1070834419be20d10678247841a20cf048f883841a20cfd10678324123e20d10678327c41a20cf066f0834419e0cdee06f034019e0ca063023bbc19e08f027ef833c11e04fdf067831c09f9e0cb047813f7c19e0cb027e7832c18e04fdf068833c09fda0cd06282377419a0c5046f6837419a0c5d1066831411bba0d10668317ac19e0cd065ec832418a089e906c832418b920c70628227641920c7062f2833418a045cd064831408b0006082f81780b80580282000c105f02f01700b00204041820a1020e082c41420418083041620a1c105e82840830106082f4143fe0bf05b827ffc17e0b7057ff82fc1760afff05f82ec16ffe0c105f82dfec17a0bb01dff83dc17e0b7be05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00dafc16e0a701bf882c4152091f106082c4153820b10548247c41620ad048f883041620adf105882b4153820b105682a7c41620af048f883041620afc105882bc123820b105782a6c415e0ad048e082c415e0adef05882bc14f620af053823ec415e0ab053f682c415a0a5,0xcaf0c800c510c220bf30bc40b950b660b370b080ab20a830a540a2509f609c709980969093a090b08dc08ad087e084f082007f107c207930764073506de06870657062805f805c90599056a053b050c04dd04ae047f045003fa03a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3201993009c880463c01f1a00d89004c041f20e1060c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc041fe0f706fc041fe0fb05fc041fe0fb07bfe83d41da0ddff07d83ac177fe0fd07d82effc1fa0fb075ff83dc1ce0b7f907b839c16ffe0f907b82de020f107682c7fc1de0cf057ff83bc1d60cfff07883bc15ffe0f1077833fc41da0cd056fe83c41da0cdf1076839419bfa0ed07582b7f41da0eb066f883b41d60adf107683ac19bfa0f107683afc41d20c9054fc83c41d20a9f907883a4193f20f1074839f841be0d9050f0837c1b20d1ff06f833c13ffe0e106f833ff41ba0cd04efe83841ba09de106e833413bfa0e106e8337e41b20c904cfc83841b20c9,0xa4a0a350a200a0b09f609e109cc09b709a2098d09780963094e09390924090f08df08af087f084f081f07ef07bf078f075f072f06ff06cf069f066f063f061005e105b205830554052504f604c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0xfc04e024c0f801cf804e024c0f001cf004e024c0e001ce004e024c0c001cce04e024c09c01cc804e024c09001cc004e024c08001cae04e024c05c01cac04e024c05801c9c049808c039fc09804981f8031f809804981f0031f009804981e0031300930398063c01300930380063801300930300063381300930270063301300930260063201300930240063001300930200062b81300930170062b013009301600627013009300e0063f812609003f0043f012609003e0043e012609003c00424c12007300878024c12007000870024c12006000867024c12004e00864024c12004800860024c12004000857024c12002e00856024c12002c0084e024c12001c0084c024c12001800867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05dd902ce881473409b92049bf01fde80f6e407362031,0xacc0a900a540a1809dc09a00964092808ec08b008810845080907cd079e0762072606ea06ae0672063605fa05be05820546050a04ce049f0463042703eb03af0373033702fb02bf0283023a0224020e01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0xe8072dc804f026009001e00c7f03f012607e03e7f03e012607e03c7e03e012607c03c7e03c012607c0387c03c01260780387f038012607e0307e038012607c0307c038012607803070024c0e6060f0070024c0e0060f8067024c0f004ee0067024c0c004efc066024c0f804cf8066024c0f004ce0066024c0c004cfc064024c0f8048f8064024c0f0048c804981cc091e00c804981c0091c00c80498180091980c80498130091f80c004981f0081800930398103c01800930380103801800930300103301800930260103f015c09303e00bab81260730177802b81260700177002b81260600176702b812604e0176602b812604c0176402b81260480176002b81260400177e02b012607c0167c02b01260780167802b01260700167002b01260600166702b012604e0166602b012604c0166402b01260480166002b01260400165702b012602e0167f024c0fc023fc04981f0047f009303c008fc0126070011f0024c0c0023c004981000475c093017008eb012602c011fe027812607c00f7c027812607800f4f024c0e601ef004f024c0e001ee004f024c0c001ece04f024c09c01ecc04f024c09801ec804f024c09001ec004f024c08001eae04f024c05c01eac04f024c05801e,0xe400e280ddf0da30d670d2b0cef0cb30c770c3b0bff0bd00b940b580b1c0ae00aa40a680a2c09f009c109850949090d08d108a20866082a07ee07b207830747070b06cf06930657061b05df05a30567052b04ef04b30477043b03ff03d003a103720343031402e502b60287024b020f01e001a40168012c00f000b40078003c0000) else (0x2e414b7a0b9e50568297941520a5ad0548296cc1273609397049ca824e4c1172608793042fd03c81d7a81cfd81ac097dc0ce027de067013e9033811fa819408bb40ca045d2065022e7011eb033fb02d806ee816c037dc0ae017b205700bd50228056e815408b640aa045fa03d00efd02080f6080f403bf407a03bf407601df407602d8203d01df901c8067c80e4053e40820398203900cc101c80a7901b80a7a8057a8096500afa025e402bc80979019f6037019e50148096d01480973011d60239c0475403a015e806402b5806c017e00d005ce017003c501280162803400b14012005,0x71a070506f006ce06ac068a06750660064b06360621060c05f705d605c205a10580055f053e051d04fc04db04c704b3049204710450042f040e03ed03cc03ab038a036903480328030802e702c602a50284026302420222020e01fa01e701d401c101ae019b017b015a013a01270114010100e000c100a100830063004200210000))) else (if page < 11 then (if page < 10 then (0xc505602a014a093c8054024c120089db46af04981e40c2059ef05882a014e093be05c02dc15c0a804980daaa024f0416e04101bf302b81500a7049ff833c14009f049823a800bf05882000820380105f028013e0930477c03801b20c505c0280127c50668327d01820bb05b82901297004001c40d004f02480c005f6004001840bc05c02800825c06e01f00c005e02a0135800c205e02e01600a0020b801f40ea07103701740a0030b001e40e206102f01600a0020f8060022810c08403c0103e41b20c90600180080018c105d8104077520a004c8258128091e28134093f20f5072fe83e41ebf60eb055f683ac157da0eb065fd83b41d7de0ed075f7839c14fd20e7053f2831414bda0e5062fa83b41cbd20e5062f5839fac1cbce0e5f3049ed824f5c127aa093e406a03301900c50427e82f413b7a0ad04efe830417b820bd04ee082f415bfa0bd05dde82ec13b7a0bb056e082f4177f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f5052fa82f6f414bea0b9,0xbdc0ba00b640b180adc0a860a6e0a3f0a0309ba0963092708d108ae0865080107aa075306fc0698063405de05880559051004ed04cb04a9048704650443042103ff03dd03bb0399037703550333031e030902f402df02ca02b502a002570235021301f101cf01ad018b016901470125010300e100bf009d0054003f002a00150000) else (0x6362fde342fcdfa2e9df82e8da62bfcea261cc224dc9a22fc341fcff03d1de06a37d0b4e7584001010007f83841b80cf06682823804501e008003a01a002f303581900c704378833c17c0af05502477017209d04d0232000c205e02c014007c02000f806801db00b704c824c123f80ed0738330159f80cf05f028012607c00f7e03c412607c0207283141780b8049f483941780b8049f702f81600af053023be01900b804c824c111ce0be05c02dc126036e283f01ca09303e7082dc13209304467027813809302701040433c09c04c024c08202180030417c0bc05b82800810007f83e81c80de05f02dc156093c105f02f0170081018fc8384182099049c001fe0f6073838419e0beff07883bc1c8093e405602a014a093f8070024c10207d038f0032012607102880478a0e5066f141ca0c9fc07c03c0126081020f502b81580ab049f082e01320930447e03e015c093040810405d9c09e048023c114086fe07e0380126081020fe03e01c00930408106a0126028ff06782bc13e093a0030010004101f00c0041b80bc04e824c123fa0e104f82741270007c83d81e20e505c50018008002080f007002f01047809e03e010007c034016f1077839019e093cf05d82dc14009f0498246740ff07d83ac07c03c01d80c8035fe0de060827c132093ff070830413e093d80608280132093,0xf7f0f670f4f0f370f1f0f070eef0ed70ebf0ea70e900e790e620e3d0de60d8f0d530d0a0cce0c510c150bd90b830b470b0b0acf0a860a3d09f409b7097b092508dc0885081407cb078f073806fc06c00677062e060b05e8059f0563052704d10488043f03f603d403980341030502c9027f021b01c40188013200c10078003c0000)) else (if page < 12 then (0xe406a03301900b405401b808803e017f2075039016e0a9053f5638181c40de064017dc010007103701a009a030be02000fa0740360170079d58e06071037819009f9a0bc0500274127d58e060e403c81c40d4069e8210107903040fc07203874038b81bc09e02fbc01f40f20710248067c81c80d4069014808802400a0030012000fa07a03a01c40dc06c03400f006130058022009004001a00a0030013d01b807c03c01d80c005e02a013006bab1c0c1c806f032013c05ff20f107703b01a00b0fc07003741b40d404e70037c1b40d6067027ba81b40cc065822bf81f00f7073035a1a07203501980c80228b808802400a0030013d01d282f817803e01e74837905c02c80700328bc43506e01735019282981480260126a0327053009b1b17e415c02ebf45d105600b32617e8268035920bec13401acbc6350600102fc1698250029c08dda0e00306d836183580adac0d0e0ce0275a82bf826003169023801dcb0e2e0e603372c38183900c9c58dda0e403270236c83680b5ac0d0e0cc02675639683a80d5d00e2e0ea03557e045021810800a0030013441974190048ed60f803c75707901cb8a0ce02071419c0c0e28138081c5060013b880bae200eb88036e286edd60689d5c687d1065fd0c65dcbc637cb8635,0xea80e2c0de30d970d400ce90c9d0c610c080baf0b700b260aaa0a2d09be094208e908a00857080e07d20796074c070206b7066c063a05ef05be058c055a052904f804c604950463043103ff03cd03a903770345031302e102af027d024b01f201c0019b017601530130010d00ea00d400be00a80090007800600048003000180000) else (0xbe02000fa07302e00f23c03e01b808003e01a008801fa083c0126070f804981e00d406603274107c024c0f1f20c905b8264126091f907502f81780b705782b4127c4057028013e0930487c83941780b8056824f8019009303c8164033c00dd06602701275c0ac04f024c12002c007f101fe0f907882a4127c407f839c1700a6049f101fe0eb056824f880f605782a4127cc0e405d82ac1500a5049f141ca09304800438a0b701bec02e014009904b0253a01bb40e206f03200be000fd07d03d019a0c505e71417603bbc02000fa07903b01a00718004101f00f007003001780a804c02000775638185c0100071032013c09a030014ce817407a01f00ec05401a8003c41dc0e506282c30012608103c81078a0f00660320126070e283001260650207141ca0c0049810388093040ff83ac17c0bb056824f8810007f83e41780a9049cb807c03701800bc0540290077e033017809d04982338810007f83e41c80d805c02a0127f20e705f02dc15e093eac70307201e40d4069014fc03c01c00c00498206000f107703a01c20af048c001e20ee0760340153de0eb05f02f0176093e282b01260650165000f207102080ec03e011e203e81820bc055024f811abc1b40d606a74037681a80cc064ff077039c1bc0da05f02e816fe20e406a034419e0c50424b80dc03e01b80c005e02a014da604e0072d30260031c009c04c024c04201fc004f024c12002100ef702f81600af055023b801bc0c005f027c13809a04c025804118030812407001900a00463806102a80ec03e01dcd05e0274134099048e482c01400910470233e01b40d606a02b80f002ea0030010004101f00ec070030,0x130812be125a122811df11ad1164110110b7106e10250fe90f930f490eff0ec20e850e2f0df20dcf0d860d3a0ce30cc00c690bdf0b5f0b080abe0a820a3809fb09be099b095208fb0897084e07dd0794073b06f2069b0651060805cb0574052a04eb04ac044903f3038f036a034502fc02b3026a01ed0196014c010300ba00640000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x8003c41dc0ec06802c38014209e04e02601210007f83d81dc0de05f4001fe0fa077037817d900a8048022410c084e805c02c01520a60527c03a41cc0e406402a2a01300900448218109f80ed07503901980acec05e02c015a0a40467602f01600ad05502933015809c04682281095809c0480234114084cc056024011a08a0426c02e0132093048fe838413a093048fe838418209d049f502e81580ab0457e83e81f20dc060c001fa0fa07603723007502c0080032008e283fc1ce0be05c02dc164096e2030012607d02f0083880930100067a083f012607cafc09300e804401a006b4e09e049807b880fd060024c0fdc404e824fc015809304800c40535c09e049824011fac41275f81260190088028013c404981e6b012609003880c405ff80f005702b012607c018fe024c0f807002047007601f00e80640197401820a10498060021d00e07abc1c009303c81680b30007d03a01ac0760300168092e8030414209300f0043fc19e0c005f024c11c04000f6da357824c0f205900cf101fe0fd07502a4127e20cf05f02bc14c091e203fc1fa0c1057824f880fd078830415fc40498106e802601260189703fc1e00be057024c0e003e01800a804c011ba00930480043f41ca0bc05c02a4127fe0f006782f812608e038007b57824c0d40660327c83c41d40e9049f883a81d20c9049d7024c0d406603200bb880ff07c8298127c407f839c152093ba009c0498072e8027812601ec680ae0498240082031,0x10f010a6105d10130fc90f800f370eee0ea50e5c0e130dca0d810d380cef0cb30c770c3b0bff0bc30b860b3c0ad80a8e0a5e0a2c09e009ae0971094e090508c908b10865084207f907a30767071d06d106b9066d060a05be055b050f04c5047c043203f503d203a0030802d6028d022a01eb01af0173012a00ed00b0007e004c0000) else (if page < 15 then (0x12803400e006002901300925806c01e00c005a02a0124b00d803c01680a804800c9400e006002901300900117803c81d80e806802c00e2f008003c81d00d005801c5e010007903b01d00d0038bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d2e03700c005e02a013003ae007103701b00d00500185c010007103701a00a0030b802000e206e03601400612e01f00c005e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c008003201400447007802000e806802800c8003e41ec0f406482e3701780a004e8268129b80bc04e826812808cdc05002741340940466702b812008f045021a000e106f03701a00a08003f41e80ec06e02f3801800a104f0260121e00b105702b0150090e805c02c01520a40447602c015a0aa0520233e81dc0ec0758328155f80c005e82e815809cc005882b81580a80487603701a00cd0650232000f907b03d01d00b8f907b03d01d00d805c4001f20f607403601717c04001f40f406c02e7f83e81ec0ee06f02fa000ff07d03d81dc0de8003fc1f40f607702fa000fd07d03d01d80bc8003f41f40f406e02f3e01c00d906b0350131f00d906b0350190098f807003641ac0d40645c028013209604a02225006801800a404c008bc02000f20760340163801ba0da06a0330139f80e006e83681a80ccde05f027c1340960474001e20ee07603a01610007883b81d80e80684b00d803001680a8019d00d8068032418c088d805c026412c0940446802c01400910470222c01400910470230111c20de06e03601a00a0,0x1391133a12e3128c123511de1187113010d91082102b0fd40f7d0f260ecf0e780e210dca0d730d1c0cc50c6e0c170bc00b760b2d0ae40a9b0a520a0809be0975092c08e3089a0851080807bf0776072c06e30699064f060605bc0572052804de0495044c040303ba0370032602dd0294024b020101b7016d012400db009200490000) else (0x3fc1f40f9077030416f00078839419e0c50587101fe0f9070827c127e00c0056024c06202f8003c41dc0e806802b7c41dc0ec0740384161f809303e01a80cc064f807002a4140099049d6024c12004101880bf880ff07883041700adfc06602b413a093048fe03e01e00c00498206000f10770324152091f6078839c19e0c90537101fa0f106082e01612c03600f006002d011e082f815209d0488102f007d03c81840920298c016008201d00c8022000c105d827c132040c104f826412c0940444580ac03600c005c00dfa0cd04e824c1235a0a004e824c123fe0fd07c83a016f0007e83e81d80b9f90708280132093fd070827412608cba05702b015608afe07d83a81b40bafc07d83a81b40bafc07c03d41c80d4e2033c09f8008003c81d80b004101f00f004001900b4001e40ec07403081780b005001c00830010006102f01700a004101f00c00418008003881b80a004902080f8078029c0036010407603801780b40480208003f41e80dc06682f01700a8049d80100071030817809a02000ec001fe0fa07382f81700b7049ff83841800be04980840320118003fc1f20f407002dc1300938c012407002000c80580297804001e40ec07103280e2f808003e81e80aa04501e5c010007103601a009e030ff07083041780b80578246f808003e81d00b603b00ed800fa061027813408201f8e018409a01d00d00500230007e83c41dc0e80678337841820be05c02bc15a040ff06782f813e09a04b023a000fd07a03c41b80cd05e5e010007903b01d00b0038be02000fa07a03a01b00797c04001f40f407402e00f25c06e01f00c005e02600743009801c0080034014004b002000c205e02c01400416004001840bc05c02c0142c008003081780b80580104a00d00380148098048008,0x145e141513cb1381133812ee12a5125c121311ca1180113710ee10a4105b10110fc70f7e0f340eea0ea00e570e0d0dd10d950d590d1c0ce00ca40c680c2c0bf00bb40b910b070a8a0a0d0990092008af084b07e70784072006c90672061b05c4056e051704c00469041203bc0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 17 then (0x12e02780f807603001780b404dda8e07c0c1c807203501980c97c04001f40e804d02280f001b1e02d813c07c03b010007c01d1002780c004001100600223c06102d80f807602000f803b5707140cbbb01b40d606a6ae0660132fc02b0059ab819c04ed840d402a6db06d016b2e03000818d016c036c680ae01768606401236c83801b406002d6b0067033009c04cbe02000fa07a03c8170079c20cd0608274127d041fc09303f71415c09302a80bb578380126060ed05702b015608abb05b82bc15a09301d4001fa0f1072033c19a0b0049f1413c093032807b8a0e504f024c03dc504f024c0aa01ebc02000f207602a811407126090027807c01e004b4e0c80498122d383c0126070e10648264126091be05b82bc15209301b648304140099049c001820be0580280081fe0fa07b03b81c20c105f4a00e206701b80c00520248003e41e80e705f02dc127c506082dc1640af053025af808003e81b00c205501e4b809e03e01800bc054026ff07e83e41ec0ee05f02efe81e40c20490228074033280388194070030014809af808003e81e40d806b01dc7009a03c0100074034014be02000fa07403881ac077820be05d82a41400910207b039c17c0b705902a406d2802480e00600290130092f008003c81d80e804901c5e40ec06e034019c08c0269781d80dc068033811804d7f03b01b80d0067023009a3e07603701a00ce0460135040f405e02e016c09401a8e017007602000f80740291c03e816c07602000e8052f808003e81d00c204d016df80fe076038818409e03e,0x11c91165114d1101109d10390fe20f7e0f590f270f020edd0eb80e930e6e0e490e240dff0dda0d9b0d5c0d050cc90c970c5a0c280bec0ba30b3f0b020ac50a880a3109e809b60984094808ff08c30879082307cc0775071e06c70670061a05c5056e051704c00469041303bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 18 then (0x10007d03d01d00c205c02c01400780208003c81d00d006102f01600a003801070033417c0b805702700c004000fdf025808003e81e80e203b01780b7f41f20ea06082f816e0ad049c400e2061018008002200e0044780ae04f01f008003e0190074400e2061018007c02200e00658010007d03081780b002000ec780bc03e01d808003e01d0077101c0080038818006002f00fc001f40c205e028007403200c8003e81d00b603b0100074029f40f2071037014009203000cc001840b004d01e0074028011c105f02e015e09d04881023c05e01d808003e01600771025c07103580f805e0299600ec06002d01200440177c04001f40f206b01d80b7f81f40ec06101d807c03b5fc13809300e6af08f035013c093048015009e03e01d808003e01900263407f83e417c0b804980da000e106082f81700ad048dc010007103701b00920450184b00d804501e00c005a0058c02b8138098049816008202e0044001820be05c02c013a0918003841820be05c02c013bc506402b8126071037813ee008003e81c40d004f01800b6e007103701b00d004f02480c22004f02480c005e02000c8047fc1fa0f907b0324171c407c8247880fc04c024c0f80209701c40d603e01d80c005e026dc06c01f00c005e02d0150098019d58e0617c04001f40e206602e00efab1c0c0fa071036819b880f907903840fa020e2024c0e601ce203e012609000863405702b007602bafc09000863406082c407602b005e3406082c405c02cbf02000fe06702b813c07df20f0050024c0e006000c6b032e8714098048d5c1c50260122f808003e81cc0d803cf005f024c0e003601700a39f1bb76014007802d014804401c00c00475638181f40da066026c700c204d01e008003a0140064600b004901c0080032014008f5638182000fa07a0350198078030016809001910027812406002000c804401de20eb06e033c19a08cafc110045021810804f02480c005a0200088013e41e20ee068033415a0a9,0x1699161c159f152f14be145b13f71393132f12cb1267120311a0113d10db107810220fcb0f740f1d0ec60e710e3f0d8b0d320cdb0c770c200baf0b580b010aaa0a4609e2097e0935091208c8086407f50782073606ec06bc067f0640061b05cf0590053904e304a40472042803d203ba034b02ff029b0237019d013900f000560000) else (0xf207603a01a00b00300148098049100278124082029010004401df00f107683ac1780b8054024ffc1e20eb06f03401820a1020f102c20ae01800bc05a029008fc02000f207603280c00520269780c005a02a010007403400cfa07403881b80c204d01e00c25806c01800b404801d008ca00e204901b80bc052011b881d80e2067027812404d1c02e00ec04001f00e8032e007d03881b80d00500187f83c41820bc05b82c0081f20f106082f81780af0204700b804101d807c03a019be02000fa06c030816c0777c04001f40e806102d80ee3c05e02080dc03e0190075c00f2071036013c082029e200c005e02d00f80740231802b8124040019003f403241820a90520246f007d03c81d80b00419601f40ca03001680abfc1fa0c105b82c0081c408003c41820b8056ff83c41d80e8070833f8802f016807c03a0118003fc1f20e505b82a65803001680a803a005e2030012607e03e73f07f03f00fc07ce7e0fe07801f80e174813c09000f0042e9027813001e00c55507002600c0018ba409e04e00780395541f80ae03e00baaa833018004c02073f07e03c00f8070aaa0cc057013005dabc12605a02b0153880c105c02c0141c407f83f4182091c905c0280132093ff07e839419a0c18083c418209303e6af078024c0e1c4060024c039c0c047bc0be04f824c123f80bb04001f40f406102f014007c03b01800bc04c02000e803afd17442f80f1074034019e0af04001f40e806102680f30010006e02080f807803801800bc05400ec004001c40dc06c028010407c03c01c00c3ab1c0c2f817803e81e40ec07101d80e3881b80d806802800f006002d01500930010006e02080f806002f013008001d7c07c038013809304001f40f406c01e4001c40dc06c02800f806002f013003a000fa07403881ac07c03b01800bc01d0007d03d01c40ca03c01c00c0052026f403e01e00ec06002f015009803400e,0x15c4155514f1148e142b13c713641300129e124711f01199114210eb1095103f0fe80f910f3a0ee30e8c0e350deb0da20d580d0e0cc50c7b0c320be80b9e0b540b170ad80a990a5a0a1b09dc099d095e091f08e008a10862082507e807ac07700733070106d106b9067d05b204fe047403ea036a02ee027101f3017600f9007c0000)))) else (if page < 22 then (if page < 20 then (0x280080030810407c03801800778a0c0028803fd01780b705902b41520948003f41f40ec0708337880ff0708304141f00e00628304140099049f141820be05b82b8150093ff06082f81520a004e024c0e002c00e7f83f41820be05c02c0141c5c1fc093037813c05f9701740ae05600af341820a004e824fc81d00d006102f01400820199700f807603001780b404c00ed5c1c5002f0307903c01c807003265c05f02e413403a01700b2000e106082f815e09102057e097022810c08403700f806002f0130044009c08d86093030817c03f9c0c50498138098048022f5638185c010007d03881900a004f02480c2e803f01c00c10498070021d80c105682a81532c03e813407803001680a40196104001f40e8061026811407802000e80525006f03380e00600290124001f40e206e030813408203e01800825806c01e00c005a0290064001f20f606483141700b0054f403041700ad05481b80a003e01800bc0400110075c0100071037019408a030b002000c205e02a81140416004001840aa05002280825006502280e00600290134a008a03801800a404c00580030417c0b805682a4141dc0eb06082f815e0ad04771507f03f00f8071037813e000fc07083601a80cc064830417c0b805782478a0be05c02dc15c0a8049f5638183981c80660327c02000f2076038819407803801800b405580080030817809e04902080f005e019c003e81840bc050026810407c03801075638185c010007d03881b80a00490184b02380ac02080f005a02a00e80680234104001c40dc04902280c00400110075e02e00f807802000f807403400e00675638185c01c807d03c81c40dc05001850410007103701840bc04d02280c00410007903b01d00b0038010006402c0149001c00b4052026010007402200e0047c02000f207603a01a00520260120022000fa071037014007c03b01780b401d4007803000f8074028011007002fe816c07c03c01d80a804001d00cc001f40e806102f016c0a003b0106801800a404c02000880380180088003c81840bc05002480a4040019bc04a010007903b01a00600290134001e40ec07403400c00520260126001e40e206e028010407c03c014ee01f00ec06002f016809001c00c,0x196e190a18da1884183a17fd17a7175016d3167d163115f215b6155414f014cb147f142613cf133512e91293120611ad1171110d1082102b0fae0f570ef30e4f0df80da10d4a0cf30c9c0c450bef0b960afe0aa70a5b09d1095408d7085707d9075b06df065f05e1056404e7046a03ed037e030f029f023001c0014f00df006f0000) else (if page < 21 then (0xbe02000fa07a03c813408a03cfc07802b812607c02080c7e01e00ae04981e0082031bc02000fa0790340160071c507c033019009303c7141980c804c024c031e20ee072834018a0b0e283301900ac04980b3b01980b005682a814809304878024c12004101880a7c01ca0930480104063e20e406e034019e0c806282c015a093048823b1a02b8158041018fc03201700a904c824c123e20ed074839018a0ad049f141e00e504981c32417009e04e024c082021f0057024c082031014f802b012609002080c7c01c00ac0498180082031ae0498240082031014f402e01600ad0548222fc16e09302080c6f013c09804982300820218083fc1dc0d0067832818c0bf05b82b8126090ae056024c120041018f803301900ae0498104063e00ae056024c082031cba1c50b803f01e009304001a80d004f0247f83e41e20cf06282c0152093f9074833018a0a9049f802b812609002080c757974023c09e04e024c0bc05402780f8040004fc07002ec14009d049f141ca0e00498182e812603ad5e093030817c0a804fcba1c50b0024c10006102f014004001d008df82d304401c209302800c0040019008803bf41f20ad054824f1a030412609002080d80635f825c093037013c07c03001780980099e0be050027c127fa0f1072031418209f04e824c1215f812601f008803c009820a904c824c1238d038a0f106082c4126041010007e000fd07883b81c80d006282c01277c04001f40f206c02e0107ab1c0cd6065d0e285c0100071032014009e030014e3408003c41c80cf062830417c0b8054024c09e03680030417c0ad0548103c41c80cf062830417c0b7054824c06d8d01ce0b805802b415209301b63406082bc15209301b4001e20e406783141820a9049d7e049813c03e00f0026b032e87140c2051027eaf049817c0a804f00fe082f01580a004e824c1210007883b81c80cf06282c0152093ff07703ac1c20cf066831815e091d6065d0e281571a03fc1760b805702a0126027,0x16b0164c15f615a0154914ff14b5146c142213bf1376132d12961257120111ab116e111810cf108610300fe70f9e0f620f0c0e740e2b0dd50d8c0cff0c9c0c530c0a0b700b270aea0ac80a7c09ef0962092608cd084d081107a10755071906a6063505de05370490044603c90363031702b30267021b01cf01790108009800660000) else (0x1c009c049810404201ff005602a0126041018f0833018209303e0130039c20c10498134083b807c03b01800bc05a0290070033c012607903501a40c8029ff07e82f817809301d5c02781380930240104043f80f806282f01700a4049fe03c015809e04982000e805c02681040780300148078019748130090020808403ff80f80660320126081020fe83c419e0c5058024c1037c0ae050024c12008fc680c105f80d805d0007083781b80c90628283841920c104c824e4c0fe040017eae0e281578a0e506082ec12603693048013c05e0100078012e8044017009c04c024c0a0030011004401dc80e004981a80cc0640307e83e41820b8052024e000f106783141820a9049f141fc0f806082f816e093c680f606082f8126036cf06082f813e093048f141c0093038814409f7401f00e0062830412601800857e049813c05e00f0026af07e03c012606d016c001f20f10678314160093d6065d0e281972e87142e009304001c40dc04f01800a758197438a071028813ff41f40aa04980eaf811e07e03e41d60cf06002b413809304881e80e205e02a013c08003e0027563819ac0cba1c50b802000f2071032013c05e029d6065d0e2814409e011cba1c5070024c0f206102e81672e95f838a110049814006002000e804401dc407002b8126090010f0027813809301080475707141cba1c2000c506082f01700b004981c009db0c1c009302f813c03f60070026012608003c814009e04d020807c031fa0dc04e824c123fa0f8078030012608002075638185c01c808003c81c40dc04f02680c23c0c0054824c0f207702000ec06c01d00cc400a003000e804401c008f807003201800b804f0270132093fa05f02f012603a8003fc1fa0ee072037817c0b7049f0833c180093020008403a019d6065d0e28017e41ec0e50708314171c507c83d817c0b7049f8037817c0ae04f824c082031fa05f02ec15409a01d5e028013a09a04a02000c205e02800c00400110074001fe0fc07d83841bc0d806a033c1980c9,0x170116b8166f161915dd156e151814cf147914231365131912c3126d122411e5118e1152112310fe10b4105e0fd10f7b0f320edb0e840e380def0da50d3f0cf30ca70c500c1e0b9e0b520b160a23097c093008ca083d07f307aa0785070506b9062105e5058f05020477042003b00374030302a0026e022501db0178012f008b0000))) else (if page < 24 then (if page < 23 then (0x2e8047813c05702780f804402000c803a000f207883b81c80d006682c0153fe0f2077839015fe40ed073033415b740b4e022ba45a90115d22d3827804401eff07903bc1c80cff207503981c98d015c0ac03e81c40dc04101d80980495c08003e81c409e03e01d80c005e02d008dd004e02600420118003e81e80ca03b01800bc05bcfc1f00f207801e00e1400780300168074034019008803bd01820b805902b4152094cb812e05d02b815806e01f00c001d10027813406002000e804401d0007e83d01e20cd04eff83f41820b70500102f017007c03b010007c03a0140075f805602a008203188018409a030010007402200ebc05c02680f807803b010007c03a0110077003701980c005e02b013c09d04c02501200848003081780b805001e008003a01a00a4780bc03e01d80bc03e019005c001fe0c105e02dc14004080030817809203800c8050023a00c10488238118088b002000c205c02c013c0411c03e818405a02000e8068023f409e04d01800b404001d008803af808003e81d00d804d00ed8010006102f01700a0019c680ae05401040630007d03c813408202d01000740290007883b81d80c906282c35707142c008003e818409e02000f8076f008003e81e40d005701c5f010007d03c81b00b6041d5c1c5028813c0230007d03881b809204501d80c005e02d0067d038813408203e01800b403a011d5c1c50b802000e206e036013c061ab838a17c08e02000fa07902080f806001d00cc001f40f2049022810407c03000e8066000fa074030813408203e01c00c005a019d5c1c5030814409fc4080030414118030812405202000e806758197438a0cc0645d204c02400c2041010de025008003c81d80ce030014809bf01d60e00660300126066032017809e04101c00c00410007883ac19e0be0578247c41dc0eb072033c1980c906282f815e093048ff83ac17c0af04980eb2e97402c011e05c027813209304001e40bc050027812007c01ff107703ac1d00d005682a7fc1700b7053024c06d5f812604f008803c009c00cc0570270126090040014009e030017008003fc009e04e024c082021,0x184217c21751171516d916b4168f1650161415e5156514db149c143913ed137e132812b51251120711be114f111010ac10230f8c0f0f0eab0e540df10da80d510ced0c7e0c270bd00b910b210aca0a4a09f3099c095d08d3086407f1075706da0650061105e1058a054b04ff048e03dd038602ef02a601d80182013900ed00490000) else (0x71419c0930300138091abc126073f8070031418209904982478a10007082b813c093048018009c01ed5e0ff05f02f012607c01d6402a013009304802000f20380180080021c505782a01260900277142000cc05e02e01260700300138091f00c805c02a01260900240062a010007902480e0060029010006757858412608003c81c40c805802800c0053abc2c009304001e40e206102f014004001dba010006082f816009300e0063e018a0b004982040c204e020c001840bc05c02680c004001d008803b301820930480180082010e282c412604ebe05e02b815809301d7141f20930277883901a20c50498247c01c80be05602a812604e02080c7f01c00bc04f024c082021d6065d0e2817809e03e01d80c005a01f00e804401dec0be05b829812c036d6065d0e283962006102480c00320110077903c41d00cf06682ec15a091f207882f816e0af05502a70017e06102a8106800c0030810407c03b01c00c3c81d80e806102f01700b004101c0083000fa06102e016009e04101f00e00417e02800f106002c412204101f00f00413a05d00f807803b0190034017c407f82ffc81840bc058028010407c03c0180082e902781380610208086e8027813809003081700b004f01f00efc41dc0ec07403901a80cf06282c0109ee0ea06282f016e0a7049e3406f033c17c09f04b00b80390007f83f41e40ee072037817c0b7c680ff06782f815c04101f8060021d58e0606f032013c05f8004101f00f0070030017808c04000e8c03000f204f02080f8070030014808003e01d00c804401d0007d03c81d80e206e034013c09a038d6065d0e2858010006102f016009e0208003e81e40c205e027813405a020be02000fa079030813405b4003c818408203e01e00c0041fa0e105e02741340998801c40c203000e8044018008ba00c105002501100790308166e8027013009302080871a02b813c04101fd55056027805801eaaa0f006601c00997481820a100f00700315541c009e030007aaa82b813002e00c55507f02600fc018ba009e00f555060027808001e,0x179f1755173016da165c16031579152f14b1144e13de135112c4125e11fb117e112810f810af107f10360fc60f700ec90e800e4e0df70d940d3e0d020c9e0c220ba50b250ac10a9e0a2209d6095608d90883081d07ac073906ed067005b1053404b4044403ed0389034002dc0276022a01eb01ac016d012100e200a30064003f0000)) else (if page < 25 then (0x5d007e03e41e00c004e824f8a0f0066032015809302080c7811b0c28209304001840a004f0268114060020008803bf01e00e00498204083fe0f905f02dc126036ba009d0498102e802fc13a0930205801f00cc04982000c205e0280114040019c104e82641277c0bc055024c0750007f83041780b70580103fc1820b7053024c06dc5072038019809303501980c174038a11e04981580a804f01f00ec04001f00d803800d0007e83b01d60bc05802b4119e00ae056024c0620118003fc1fa0ee07403901c00d0067832417c0b805b82c4152098049813c06de00e0066024c0a204f008c001e20ee072034018a0af056824ffc1f80f9070833c1980c9049dd004e824c122040fc06782bc15a09d04982478a0f8078038018009302f010006002f0107f833c13e09d0498247fc19e0a004f824c1230007f83841820af0488103ab1c0cc6816107f839015c0a804b01e40e406e03200e006002f01680a401d74013a09301cf141c009302f813c03f800b804f0264128080030813c08203e018008003e011afc09303701780a003e01800bc04c02000f804401c004ba00a904e024c122041010d801f00e00640278130093040013c040018e283fc1c00c005f02bc12607d03c810006d1c02e00ec04001f00e8067ab1c0cc681c50bc03fc1c80be05c02dc12608003e81e40c8036014fc038018a0c005b824c08002100ff141fe0de06002f815c09304001f40f204001f80dbfc1fa0f807703901bc0c005f02dc126040e2858019c09304001840be0500107022e807142c00fc060824c100061028013c041c08d86093030817c09fc08d8616004982000c205c028013c04197438a0ce049818402200eba21c507c0338138093030804401d97438a16004982000f2061028013c0417441f00e4070033818a0c105802bc14209f04982381000640208080023c508803f419c0a90498184060011007f141e00e0067024c0e20600278124023fa0e00668304152093030004401b740afc11005c024c0a004f02480c004001d008803bf01c00c104e824c123c508003fc1c00cf066824c09df00d80498104072010ff07e83041600a9049810407e010c685d0054824c08203f01dfc038018a0c1049810404201dd860fc078038019a0c5060824c0f2070024810405a02800e0013fc1fa0c104980eb8a0a8049813b8a0af054024c10004ebf00f107703901c20c5060824c082031a082000f205802480e00600290047c038018a0c104982440c0018,0x1c231bca1b661ab21a691a2019ee19af192418f518b91862181917b51701169d16541561150b149a143713f813a2131712ce1285122e1139110710bd100c0f580eff0e740de90d920cb70c470ba20b180aa70a0d09c1094108e8087507f5070d068f061105a104fa04b1044d04040394033b02d8020a01ce019e015400d400630000) else (0x2580ed06402b012604802080c004800cd5e11e04981780ba05902a00f804001f0075d0060024c100078030814009204101f00c004001fba00f8060024c100071030810407c030010007fe017c09302080e406c02e,0x2a20224019700f000560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1605 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9318 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x1000000000000000200000000100000010000008000000000000000001020001001000001000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9319 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9319 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9319 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9319 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9319 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9319 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9319 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9319 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9319 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9319 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9319 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9319 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9319 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9319 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9319 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9319 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9319 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9319 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9319 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9319 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9319 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9319 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9319 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9319 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9319 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 5, refAt (1600+i.val)<9319 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1605) : refAt i<9319 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9319, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1605) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9319, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1605
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd8179806f60d8201bd82c5806f60dfa01bd8141806f60b4201bd8334806f60226091680d7c105c035f06ad00d7c2d9c0d21006f817b801be0afa006f801a801be0a36006f8256801be0b02006f82c2801be0b12006f85fe801be0b3a006f8255801be094e006f8254801be0c42006f8169801be056e006f8248801be0a22006f829a801be0d82006f82c5801be0b0e006f82c1801be0b1e006f863b801be035e006f85ed801be157a006f8183801be046a006f8118801be045e006f83e7801be0b5e006f82e3801be09e2006f851c801be0b32006f82df801be0106006f82f0801be0966006f8216801be0f86006f82d3801be0e52006f8033801be051a006f826f801be109e006f806582f12006b04ab001ac129c006b04a9001ac1604006b0585001ac1624006b0621001ac1ac4006b02d3001ac0adc006b0491001ac1444006b0535001ac1b04006b058b001ac161c006b04ad001ac11b4006b0469001ac199c006b0299001ac0cd4006b065b001ac2f6c006b0a89001ac1cbc006b07cf001ac1ccc006b0b07001ac0c1c006b0237001ac08bc006b06cf001ac1214006b05fd001ac1664006b05bf001ac186c006b0a45001ac294c006b062b001ac1fdc006b0221001ac0a7c006b04c3001ac1b94006b04a5001ac16a4006b0729001ac18dc006b0281001ac0c4c006b0a5f001ac213c006b0a0d001ac06f4006b012f03dc4009e0b1e0027863b8009e045e002782cc8009e066a002781698009e157e002781808009e094e002782348009e056e002782488009e0a220027830d8009e055a002781188009e1472002785838009e046e0027811a8009e060e002785ed8009e0d82002782558009e08de002782bc8009e170600278013800d6094a0035845d800d6052e003583a8800d618b2003583fb800d60e1a00358397800d6090a00358623800d60e2600358435800d60aae00358141800d6087200358278800d604420035834b800d6169e0035800a800d616d200358342800d617a600358476800d6004a00358431800d613d60035801a801be00de09a28013c163c004f0c770013c08bc004f05990013c129c004f03350013c11a4004f02d30013c0adc004f04910013c1444004f061b0013c0ab4004f0b070013c12b4004f0027014ac18ac052b029f02fe4009e0b1e0027863b8009e045e002782cc8009e094e0027819a8009e08d2002781698009e056e002782488009e0a220027830d8009e055a0027814a8009e10d60027811b8009e0af2002785c18009e157e002785838009e05ee002781188009e14720027811a8009e060e002785ed8009e0956002780d78009e09e20027839b8009e0f32002783868009e0e66002782598009e04b2002782428009e0f860027828a8009e0e52002783428009e0626002781468009e004a0027801380f5e007a03d785ea80f2a004f05790013c0c04004f03230013c1664004f03d70013c1dac004f09fd0013c0064004f03b90013c0f04004f002701e340f5e087203d7818080f5e018a03d7803c80f5e177e03d7843f80ee2052b0881014ac06bc0fed0247821b8091e01960247803c8091e0176024784768091e189206848119c14b40467050b0119c09c4046704e70119c11c4046702a90119c1e640467062b0119c06bc046706f30119c0aec046704bd0119c2c1c04670bd10119c11f4046704810119c123c046702310119c2d6c046707930119c1a6c04670a390119c1a14046703110119c103416ad01af863b806be092201af814a806be046a01af827882c1a005707bf0015c0cd4005702db0015c28440057048b0015c08bc1435002783df8009e066a002781998009e066e002780de809220043069d0010c0ccc004305170010c052c004305950010c04dc004309bf0010c0c54004301af0010c069c004300cb0010c0314004305990010c0cd4004306c10010c12ac004304a90010c129c004304730010c042c004301010010c0414004300f30010c03c400430ac70010c283400430b1f0010c1dac004305810010c18840043091f0010c15f4004306b10010c15e4004306970010c0084004f092b0013c113c004f04510013c00ac004f00270119c1dbc04670a390119c1a14046708530119c125c046702ad0119c1454046702330123c091c07af07d301ebc181c07af06cf01ebc1a6c07af044101ebc1e3407af085701ebc256c07af032501ebc0f6c07af086101ebc0b4c0f550233851c808ce095602338253808ce07a602338389808ce059a0233815f808ce15e6023383f3808ce156e0233811980f5e046203d7828d80f5e05f603d7842f80f5e0c3208608010c1a74004305950010c042c004306c10010c2834004305810010c15f4004305790010c1a5c004304ab0010c129c004304a90010c2c7c004306210010c246c004306b10010c0c5400430ac70010c247c004305170010c0314004301370010c1664004300f30010c1db4004300f10010c0c34004302f10010c06bc004303350010c12b40043002101ebc2dfc07af044d01ebc218407af069b01ebc1dc407af048f01ebc156407af085301ebc2c1c07af02ad01ebc0bdc07af090b01ebc217c07af021301ebc08d407af01ed01ebc29cc07af08d101ebc2dbc07af071d01ebc139c161d0249834e80926066a0249819980926048e02498185809260a2e024980a5809260b2a0249809b80926137e02498062809260f72024983c38092606220249812480f5e023a03d7808c80f5e113203d7849580f5e190e03d7809580f5e025203d7800a80f5e0d0a03d781ee80f5e153e06968124c1a74049305950124c04dc049307b90124c0c44049305170124c052c049307870124c0cd4049303330124c092407af024701ebc0c2c07af09bf01ebc032407af00c501ebc166407af046901ebc129c07af0c8501ebc0f5c080b03db0202c20f4080b08990202c186c080b050b0202c15dc080b0c870202c0b9c080b00150202c283c080b00190202c1a5c080b04030202c10140bbf03bb02efc084c0bbf05df0534c29a41911) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5790013c009c035f065b00d7c088c035f059100d7c164c035f069d00d7c1b1c035f08b900d7c199c035f06fb00d7c1c9c035f022d00d7c2094035f06b700d7c1a14035f069700d7c146c035f063500d7c0cac035f02c100d7c1a3c035f0b6f00d7c1ccc035f031900d7c18cc035f032500d7c06bc037b086b00dec0244037b000d00dec105c037b030f00dec1644037b043d00dec0c4c037b069d00dec18fc037b06ad00dec06f4050305890140c1614050305810140c218c0503085f0140c2d2405030b670140c25dc050302f30140c0a4c050308ef0569406f6095a01bd8255806f6095201bd8253806f60c4201bd85fe806f60b3a088880d7c0c4c035f094b00d7c1fdc035f06d300d7c0a441555006f8248801be0d12006f832d82c1a006b057d001ac00d400df051b0037c160400df05850037c162400df02d30037c0adc00df04910037c144400df05350037c0c8c00df06c10037c162c00df05870037c160c00df04ad0037c0bdc00df006f00d7c196c035f022300d7c1644035f059300d7c18d4035f063f00d7c1a74035f06c700d7c22e4035f06fb00d7c1c9c035f022d00d7c2094035f06b700d7c16fc035f031300d7c0cac035f02c100d7c14fc035f096500d7c252c035f096300d7c1a3c035f0b6f00d7c0bcc035f029300d7c0c04035f05c700d7c1ccc035f031900d7c1b44035f00ad00d7c0c94035f01af00dec06f4050301db01aa406f606de01bd819e806f60b0a01bd82c4806f6109e) (ReplayFast.packedGroup 1 0x13c01bc004f02b70013c1244004f04ad0013c0c8c004f02d30013c1444004f05350013c00d4004f))))
def a0 : List (Nat × Nat) := [(16,0x18009304001840a204101f00c004001f), (19,0xff07c83c416e093), (21,0xc680ff078839019e0c105b824c09e036), (55,0xff07c82dc14c093), (281,0x2e807142000ff07e83c419e0cd05b824c0bc03e01b008003e00e), (291,0x2e804bc18009302f010407c03b018008003e00e), (292,0x5d0066830012608003801840a004101f00c004001f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19d00d0c2dbc0343031d00d0c06bc034301a100dcc190c0373086300dcc1a440373058902c240686060e01a1852980682035f06c100d7c217c035f068b00d7c2af40b0101a1856380686066601a180bb80686034201af822c806be108e01af800c8241a03430ad300d0c1a440343058900d0c16140343058100d0c15f40343057900d0c2e0c03430c4700d0c00640343004500d0c091c0f15019d836080676062e019d8295806760a5a019d855380676179e019d832080676108a019d8461806761496019d8348806760b02019d80b18067610be019d800c8241a02f3028d00bcc0b540e510071801a801c6056e00718544801c6045e007182cc801c604620071851c801c6046e0071811a801c6060e007185ed801c6004e00718037801c605ee00718255801c609660071818c801c603d60071825e801c6097e0071828d801c60f9e007183e1801c600e20179821e805e6012a017980bc80676033a01a181468068605aa072880bcc0c1c02f304a900bcc129c02f304ab00bcc21bc02f303cd00bcc247c02f3067b00bcc20ec02f303c300bcc294c02f3042d00bcc02e402f3087100bcc278c02f3061f00bcc15dc02f300cb00bcc05e41459019d821e80676060e019d856380676025a019d852980676085a019d805c80676018e019d80c280676034e019d841080676033a01a181e0806860d1601a181c180686008a01a1809b806860f7201a180b88068609b6081a80cec10b4033b043d00cec02e4033b00c700cec2084033b00cb00cec05dc033b08b500cec1edc033b091100cec1a44033b0169044c404b60772012d81c2804b610c6012d8043804b602ee012d800c804b61576012d80c181e2a012b0331004ac1ca4012b028d004ac31e4012b03cd004ac06e407950071827a801c607a20071853e801c61266007181fa801c6072a0071821b801c6085a007180bb801c60032007183c5801c601960071805d801c60c0200718179801c600820071863c801c60f960368801ac009c006b006f001ac0bdc006b02b7001ac1244006b04f5001ac12b4006b058f001ac164c006b063f001ac1a74006b08b9001ac2eec006b0071001ac0254006b051b001ac0684006b02d7001ac2c74006b0493001ac00d4025b02f30096c31ac025b063d0096c19bc025b06730096c0c04025b04f90096c23dc025b0b6f0096c18d4025b07ff0096c1bec025b03190096c20b4025b030f0096c0cac025b03130096c0a4c025b03250096c04b4033b093300cec0fd4033b034f00cec22dc033b03ef00cec0a0c033b011500cec0f74033b078700cec051c12d9012d8187804b6163a012d8179804b61172012d8363804b60c7e012d82c8804b6087a012d8096806760676019d81a3806760266019d8477806760352078c8096c1644025b043d0096c0c3c025b0b1d0096c0bcc025b06d10096c163c025b042b0096c1b1c025b063f0096c1b04025b058b0096c161c025b05830096c15fc025b057b0096c0674025b08ab0096c0dc4025b036d0096c0dec025b03790096c2e2c025b00ad0096c240c025b01150096c1e1c025b00130096c23fc025b098d0096c0514025b09050096c1db4025b012d02ff406760b22019d821e80676061e019d858e8067605e6019d831f80676033a01af81f4806be026601af83c1806be0352078c80cec1644033b043d00cec0c3c033b0b1d00cec0bcc033b063f00cec0674035f03c100d7c04cc035f0115047f40676163a019d8179806760da2019d82c7806760856019d834e806760c7e019d82c9806760b22019d805680676033a01af82c4806be0b0a01af82c0806be0afa01af82bc806be0d3601af83ec806be050601af85c1806be0a5e01af8009806be122e08ea80cec12b4033b04ab00cec12a4033b04a700cec1884033b0bfd00cec213c033b059d00ce406860b1e01a182488068600e201a1804a806860a3601a1821580686177601a1845c806860d3a01a1831f806860b2601a182c880686004e01a180378068605ee01a1819780686095a01a1825580686095201a1825380686123a01a184a08068610c601a181e780686068201a181d480686079a01a182c2806860b3a01a1824a806860c7a01a18337806860ce601a182c48068616de01a181dc806860c4201a1818c80686033a01a181e5806860ff601a18308822b2033b08af00cec026c033b013300cec0454033b08b100cec06ac033b01a100cec1d84033b082102fd4025617760095834e802560b2600958256802560d0e0095804a806760752019d824a806760c7a019d833782dba012b0593004ac0b5c012b0493031d401c60b2600718197801c605fa007180388025612820095816b8025609260095831d800d200e308b90038c164c00e300270038c01bc00e302f70038c0adc00e30071004ac146c012b0661004ac0254033b02d700cec124c0c750095817e8025617760095834e802560c7e009582c8802560b1e00958360802560b16009582c38025608e200958239802560b7e0095848e8025610c6009581a080256079a009581dc802560afa0095845380256001a009582c280256012a019d80b580676015a019d84ab806760af2019d83858067616d6019d83418067600fa019d82db806760f2a019d81738279200e305910038c10e400e302fd0038c22e400e3069d0038c18fc00e3058f0038c009c00e3006f0038c0bdc00e302b70038c124400e306c10038c162c00e302f90038c10ac00e304170038c1b1400e300350038c247400e308630038c0f3400e305850038c05ac00e305890038c0d0400e3000d0038c271c00e301a30038c01c4033b081500cec1dfc033b077900cec20bc033b05a100cec0c6c033b000500cec06bc033b082100cec06740d2101af83c7806be0e5a01af8192806be026601af826a81cc2006b0bbb001ac22e4006b069d001ac164c006b0027001ac01bc006b02b7001ac1244006b04ad001ac0b5c006b0493001ac31ac006b0741001ac081c006b01ed001ac1c9c006b02c1001ac2dbc006b054f001ac13340e65) (ReplayFast.packedGroup 3 0x1b98022806e6139201b986428226a03430bdb00d0c2b1c0343032d00d0c0c1c034306c100d0c162c0343058700d0c160c0343057f00d0c15ec034301a100dcc294c037301b90103c15e4040f057d0103c1604040f05850103c2a34040f05890103c213c040f01bd0103c2dcc040f05770103c2b0c040f090b0103c264c040f02f30103c0154040f0bb70103c1714040f07d1049d406f6003201bd80228242a03730b8300dcc31fc0373001900dcc2bfc121501a181968068617b601a18360806860b1601a182c380686070a01a182df80686079601a1862380686003201a182be806860af201a1863f8068606e601a1801e80686026601a1847680686028a04e080cec2b1c033b030700cec12b4033b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa5300d0c16040343057900d0c161403430a8d00d0c31fc0343058900d0c0dc403430a0b00d0c00ec0343051700d0c0314147d019d81838067617b6019d8194806760d82019d82c5806760b0e019d82c180676158e019d80ce8068608aa01a180b980686034201b981dc806e6078201b9842f806e60b8e01b981c1806e614a601b982c0806e60af2) (ReplayFast.packedGroup 1 0xd0c0c1c03430bdb00d0c1b040343058b00d0c161c0343058300d0c0ee40343085f00d0c2144034305c700d0c0e0c0343))))
def a1 : List (Nat × Nat) := [(26,0x1c407f83e416e093), (56,0xff07c839c16e093), (74,0x3fc1f80fa07b03c01dc0cf060024c10207d), (150,0xe2830015c09e04982000e204f02000f8052026), (188,0x3fc1f40f907b03b81c20cf), (206,0xe283e41e00e6070030017e0b7057027812608003e81c4076026), (208,0xe283f01f20f006002fc16e0ae04f024c10002e), (215,0x38a0ae04981a80cc02e), (222,0x30010006e030813c08203e01800bc04c01f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x598490801660a6a0059850b80166043e00598054801660862005985338016610d20059843f8016601960059802c801be017a006f828e801be15f2006f81f1801be04fa0b7c802cc087c00b30921002cc154c00b304ab002cc129c00b304a9002cc1b3c00b306b1002cc188400b30589002cc161400b30581002cc15f400b30579002cc0bcc00b30245002cc127400b3037f002cc310400b3004b01a7400d6074600358255800d6094e00358254800d60d9e00358358800d60c42003582c4800d60b0a003582c0800d60afa003582bc800d616ee003582bb800d60b260035856d800d610ce00358437800d60a8e00358438800d60b5a003584f1800d6004e003583e0800d607ee0035817f800d60cb60035819a800d6147200358256800d608ea00358238800d608de003582cc800d60b2a003581e8800d616e2003582f6800d615860035821b800d6015200358323800d608620035801a80166060200598529801660d02005985338016616720059853e80166091a005984fd80166140e005981138016609420059816c801660592005981bf801661882005981f78016612320059805b80166185a005981ca80166018a08ec801ac0f44006b00a9001ac10dc006b03a3001ac12ac006b04a7001ac12a4006b06cf001ac1ac4006b0621001ac1624006b0585001ac1604006b057d001ac15e4006b0b77001ac15dc006b046d001ac11ac006b0469001ac02e4006b0913001ac032c006b0067001ac0194006b078b001ac1fcc006b005902d14009e0956002782548009e094e0027815b8009e00de0027817b8009e004e0035801a801c617b600718544801c6060e0071811b801c6046200718117801c614720071804a801c6033a007180388068607a201a181fa806860d9e01a181ca8068614a601a180bb806860d6201a1800c806860f1601a183108068600f201a182c48068615b601a182c28068610ce01a182c0806860afa01a182bc8068618fe01a181bf80686007601a181238068610ee01a1809d806860b5605b88038c0adc00e300350038c2a2400e302350038c01bc00e3007100d0c13c40343022f00d0c16640343023100d0c0cd4034304ad00d0c11b4034302cb00d0c1f3c03430a3100d0c251403430a4300d0c1f1c03430b6f00d0c2dc40343025300d0c0af4034302a3039d40676012a019d815b80676006a019d854480676046a019d80378067600e2019d827880676045e019d82cc806760462019d819a806760d82019d82568067608da019d842f80676078e019d82c0806760f9e019d851880676179e019d8521806760f8e019d85b78067616e2019d812980676057a019d815181cea012b02b7004ac00d4012b0a89004ac08bc012b0235004ac009c012b019d004ac0254034303b900d0c06ec07850095803880256095a0095815b80256006a0095854480256046a009580378025609e2009580ce802560662009584a28025616de0095801380256045e009582cc80256065a009585b880256012a01a1826480686098601a1819580686046201a1851c80686087a01a1811b80686060e01a185ed80686066a01a1817b80686092201a18360806860b1601a182c380686034201b982df806e610c601b981e6806e60afa01b98546806e6140601b982bc806e618fe01b980dc8088e0602022380468088e0ff2022384e28088e06820223823b8088e1632022380e681cf20373038500dcc0dcc0373002500dcc218c0373058500dcc162403730a0b00dcc1b040373058b00dcc161c037305bf00dcc15f40373057900dcc05dc0373001900dcc1e2c0373090100dcc01e4037301a500dcc229c03730a3f00dcc2ad40c2101a1815b80686004e01a1801a80686151201a18117806860b3201a180ce80686065a01a1825680686046a01a180378068600e201a1827880686066201a184a28068616e201a1804a8068616de01a1818e80686046201a1851c80686087a01a1811b80686060e01a185ed8068605ee01a1825480686094e01a182558068610de01a1852980686037601a1848f806860cf601a181c7806860b1201a18438806860c3e01a1800c806860b0a01a180bd806860b0201a183c5806860afa01a1806580686014e01a182bc8068618fe01a181bd80686007601a1801280686017601a1820e8141a033b032d00cec0adc033b003500cec2a24033b022f00cec08dc033b023500cec0c1c033b0bdb00cec009c033b006f00cec0bdc033b04a900cec129c033b04ab00cec21bc033b01a100cec0674037303cd00dcc247c0373067b00dcc29840373038f00dcc294c0373087100dcc0064037305ad00dcc17b4037301bd00dcc242c037302f300dcc01041139019d801380676006a019d815b806761512019d811a80676046e019d811780676065a019d80d08067600de019d80388067609e2019d82cc806760462019d851c80676060e019d85ed80676066a019d817b806760922019d836080676095a019d8255806760952019d825380676033a01b98146806e605aa01b98545806e616de01b985b8806e60e5201b98195806e6098601b98264806e602ee01b980dc8088e070a022383218088e10c6022381e78088e0032022382c28088e1572022382ce8088e0b12022384c98088e0c42022381d48088e08ee022381038088e0602022380468088e0e7a022384e28088e0682022380e682c62040f0ab90103c05dc040f078b0103c241c040f01830103c05a4040f09d5044d406e617b601b980bb806e6060e01b98360806e6095a01b98255806e6095201b98253806e614a601b980dc8081e0d06020783658081e0722020782bc8081e0aee020782ce8081e0afa020782c08081e0b0a020785468081e1572020782c48081e1586020785168081e120e020783108081e0306020780b48081e134a089a80dcc05dc037306c100dcc162c0373058700dcc160c0373057f00dcc15ec0373001900dcc242c0373078b00dcc0bcc0373004100dcc01f4037301a500dcc1f2c037308f900dcc2bac0373054100dcc1f4406a9) (ReplayFast.packedGroup 3 0x5982a48016605ee0059819380166076e005984f5801660b620059802c801c607ea0071835c801c60cae007180a7801c600de007182cb801c60b3600718561801c60ece007180c1801c6101e0071806d801c601da0071844c801c602da07648037c053c00df03330037c02a400df01c10037c137c00df01830037c203c00df07630037c17e400df00df044c4016614720059823780166006a0059824580166045e0059817f801660b26005984f980166094e00598013801660a8e005983e08016608ea005985b080166076e0059821c801660cb6005986348016605ee0059825580166095200598367801660d6200598310801660b12005982c2801660b02005981fb80166066a00598256801660aa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358013800d6095200358253800d6095600358437800d608ea00358237800d607ee003582a3800d60d9e003581d1800d60f82003581ff800d60d6200358310800d60b1200358438800d613c6003582c2800d60b5a003582c0800d60afa003582bc800d616ee003582bb800d6006a0059824580166045e00598634801661596005984f98016616c2) (ReplayFast.packedGroup 0 0x35817f800d60b260035832d800d61472))))
def a2 : List (Nat × Nat) := [(19,0x7f83e416e093), (26,0x3fc1f80ba05b824c0f802f), (55,0x6ae0e281e40ec071037019c08203b01800bc054026), (259,0x1d58e066b032e871410007d038819009e03e01800bc04c00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d8229805b6029e016d817b805b601be016d81ac805b6086a016d80b2805b61532016d80bf805b6031e016d82f58291a02cb014f00b2c194402cb0ba300b2c204402cb00db044d4037e091a00df82ac8037e038e00df85328037e049e073e801bc282c006f02f1001bc1a14006f0435001bc00dc01bf0651006fc063c147d008182c98020600e20081804a802060b36008182cb8020614720081801a80206087a0081817f802060cb60081825480206094e008182558020610de0081823a8020608e20081824580206045e008186348020613e60081807680206044e0081817b8020618c20081819380206010200df848f8037e0cf600df85308037e107600df81cf8037e076600df81a48037e0b1200df84388037e13c600df856d8037e0d6200df82d68037e0aee00df80318037e144a00df85648037e0fbe00df82c28037e10ce00df82f68037e158600df830a8037e071e00df830b8037e0b0200df801b8037e016200df82be8037e131e00df83b48037e0af200df82d58037e00f200df85bf816e2010304670040c164c0103059b0040c28e4010306c10040c162c010305870040c160c0103057f0040c12ac010301b30040c020401bf06bb006fc21ac01bf05c5006fc315c01bf0a25006fc2b2401bf057d006fc1a1401bf069b006fc2e0c01bf0581006fc10d401bf0037006fc103401bf0585006fc280c01bf08e7006fc162401bf0865006fc24ac01bf06a7006fc007413310095817f80256004e0095825480256094e009582558025610de0095844980256095a009582368025608d6009582348025609ae009585b28025601da0095804080ed200e305930038c165c00e300350038c0bfc00e3065b0038c28e400e300270038c12a400e304a70038c12ac00e3086f0038c224c00e304ad0038c11b400e3046b0038c11a400e30071004ac135c012b0b65004ac0e84012b0677004ac122c012b022f004ac31a4012b00ed004ac05dc012b03ff004ac1ac4012b0549004ac0bdc012b03b5004ac1884012b0063004ac05ac012b0589004ac21c4012b0aa7004ac278c012b0585004ac16b4012b0581004ac16c4012b057d004ac15e4012b0c75004ac2ddc012b037d004ac15dc012b0ac3004ac1d9c012b0183004ac01f4012b0059004ac2264012b0151045f401c60b26007182cb801c6006a0071817f801c6147200718013801c60d82007182c5801c60b0e00718256801c6095600718254801c6094e0071803880256012a00df80768037e10c600df83f48037e0b7e00df83218037e079e00df81cd8037e079a00df82c28037e151a00df806f805960afa016582ce805960b1201658034805960af20165831080596040e016585bb805960aee0ac28076c0cd401db00270076c122c01db022f0076c27cc01db049b0076c11dc15dd00df82c98037e0b2e00df80bb8037e0b3600df801a8037e05fe00df851c8037e004e00df83608037e095a00df82558037e095200df823a8037e08de00df82538037e0b0a00df85e78037e157200df82c48037e0f8200df83108037e17fa00df82ce8037e133a00df80c18037e104e00df83b38037e060e00df80588037e05ce00df83548037e091600df85b0827ca012b0593004ac165c012b0035004ac196c012b0a39004ac009c012b06c1004ac0bdc012b0b07004ac31a4012b048f004ac1234012b0863004ac1fa4012b0643004ac0f34012b0359004ac146c012b0585004ac2ae4012b0177004ac2394012b0057004ac2aec012b0589004ac226c012b0691004ac06ac012b0165040f401c60b26007182cb801c614720071801a801c6087a0071817f801c60cb600718360801c60b16007182c3801c600e20095817b80256160e0095863480256091a00958431802560b7e009581e68025607520095828d802561572009584538025602ee0095820b8025602d6009580af8243200e300350038c119c00e305930038c165c00e303330038c28e400e306c10038c12b400e304ab0038c12a400e304a70038c01c4012b0621004ac2ff4012b091f004ac1674012b01b3004ac05dc012b00df004ac025401db01830076c069401db09c10076c206c01db06910076c053c01db09670076c230401db0ab90076c21ac01db058102be4037e123600df817f8037e147200df82c98037e0d8200df82c58037e0b0e00df82c18037e0afe00df80318037e00d200df84f58037e0c4e00df82e28037e040e00df85468037e16ee00df82bb82b0a012b0593004ac165c012b091f004ac05dc012b04ad004ac2ff4012b059d004ac12ac012b04a7004ac12a4012b0621004ac166c012b0a39004ac10f4012b0333004ac13d4012b0471004ac11cc012b0827004ac1d9c012b0307004ac02c4012b02e7004ac03cc012b0795004ac2114012b06cb004ac2e3c012b099d004ac15dc012b0ac1004ac0604012b08cb0561401c60b26007182cd801c60b2e0071851c801c6087a0071817f801c60cb600718256801c608e200718239801c60b1200718553801c60b0a007182c0801c610c6007184f5801c60afa00718117801c618d200718565801c613e6007182bc801c610d6007182fe801c6064e0071863a801c6063a00718342801c600e2009584138025601620095834180256159200958147802561456009583ca802560d2e009582828025605e60095817380256165a00958006802560d360095859f802560eae0095821a80256081a0095844c802560046009580918222a00e305890038c161400e305810038c15f400e305790038c31d400e306850038c218c00e304a90038c129c00e304ab0038c21bc00e30aa70038c21c400e305ad0038c165c00e3007d0038c065400e300590038c226400e30071004ac05ac012b067b004ac17b4012b061f004ac036c012b01550407401c618ea00718342801c608ce007183f0801c60efa00718385801c616ee0071820f801c6001a007182bb801c6102600718452801c60662007180da801c603660071810e801c607d2007180f3820ca00b3016f002cc00440e15) (ReplayFast.packedGroup 3 0x6b10023c1f04008f048d0023c11dc008f09fb0023c219c008f02270023c037c008f04a10023c0c9c008f06150023c185c008f00470040c1034010300b70040c239c010301970040c16ac010309510040c046c0b710071801a801c60b260071832d801c6066a0071851c801c6004e00718360801c60b16007182c3801c6095a00718255801c6095200718253801c60b2e007180388020606020081804a802060102016d8431805b60fd2016d82df805b60c86016d81e7805b60c82016d81e6805b60ff2016d82c2805b60afa016d82ce805b602ee016d8046805b6010e016d82c4805b60af2016d81a0805b60a36016d8310805b618ea016d8342805b6091a016d850a805b608ee016d84d6805b6160e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x710023c14a4008f0a390023c02a4008f00350023c10f4008f02ff0023c164c008f065b0023c0cd4008f04ab0023c12a4008f04750023c11c4008f046f0023c129c008f03010023c022c008f0a530023c29ec008f0a490023c020c008f0a410023c247c008f067b0023c2984008f083b0023c119c008f04310023c03b4008f051b0023c2b6c008f) (ReplayFast.packedGroup 0 0x23c009c008f))))
def a3 : List (Nat × Nat) := [(27,0x1abcba009c04982000fa07903b01a00a804f01f007c032004), (35,0x7f83f01e00ba05b824c06202f), (44,0x4b00fa04d01800b405401d), (56,0x7f83f01e00ba05b824c08002f), (111,0xf806282dc1600a90520264126091), (118,0xe283fc1f80c105b82b815a093), (178,0x6b032e871410007d03c81d80e206e033813c070026)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151857c80546164203e88069c129c01a7091f0069c2b6c01a708670069c278c01a703350069c0ccc01a703090069c2c8c01a706450069c0dec01a70c0d0069c078413d100d182178034605ee00d1851c80346015200d1821e803460b2600d1819a80346066600d180a880346061200d182678034601a200d38069805b60bd6016d8591805b6032e016d80c9805b6032a016d80d6805b6017a016d845a805b600a2016d8029805b602da01758031805d602d6017584f2805d609be01758385805d60fc20175844b805d60812017580ba805fe0baa078880b6c29c402db036f00b6c21540761015182338054614720151821e805460b26015182568054602a2016d8313805b610d6016d81d5805b60afa016d8273805b60a56016d82c0805b6075a016d82fe805b60b0a016d857c805b6063a016d82c4805b6109e016d8348805b602ea097080a8c10bc02a302f700a8c28e402a300a900a8c10f402a304ad00a8c12ac02a304a900a8c129c02a3006300a8c26ac02a3015100b6c188402db0bfd00b6c167402db05fb00b6c137c02db019500b6c0694121d0151851c8054600c60151823380546085e0151817b805460152015182c980546095a01518553805461132015182fe8054606160151857c8054616420151818e8054618ce015180ba801ba02070a390081c02a40207043d0081c0bfc020705930081c0ccc020704a90081c129c020704ab0081c21bc020708930081c12b402070b650081c19dc020703b50081c1ac4020700630081c05ac020706210081c1624020708710081c1614020706570081c1604020704df0081c22cc02070b6d0081c060c020701a50081c109c020708cd0081c21e411310095829480256147200958054802560b260095819980256095200958253802560956009584378025611260095825680256012a010385b28040e0cee010381b38040e076a010383588040e144a010386378040e0c42010381a68040e06fa010384388040e1652010380068040e0cae0103859582262012b02f7004ac14a4012b0a39004ac02a4012b043d004ac164c012b0335004ac11c4012b046f004ac119c012b0431004ac02540207010300a8c054402db0a2500b6c05b402ff019700bfc1e4402ff030f00bfc140402ff070700bfc08ec02ff01f10577405b618de016d8218805b61472016d8054805b605fe016d82c9805b6066a016d8238805b608de016d805e805b605e6016d84fa805b60cb2016d818a805b60a06016d816e805b6061e016d8578805b60f22016d80ae805b60336016d8271805b617f2016d8312805b60076033a80a8c12b402a304ab00a8c12a402a304a700a8c0d5402a3069b00a8c0d9402a3006300a8c15e402a3059d00a8c137c02a309ab00a8c15f402a305fb00a8c160402a3062100a8c16240b09010382188040e08ce0103851c8040e01520103821e8040e0b26010381998040e01960103803e8040e032a010380d28040e017a010383c88040e0ee6010384098040e0f4e0103840d8040e05e6010381878040e029e010382808040e0d22010381aa8040e1132010380318040e02d60103843c81c2a012b00a9004ac0bfc012b083b004ac0d8c012b03b3004ac15dc012b0a25004ac31bc012b0063004ac2294012b037b004ac1a64012b004b004ac032c01790081802380206004e00818038802060a520081851c8020601520081801a80206087a008182c9802060cb60081825480206094e008182558020610de008182ca802060102009580818025608620095805c8025601960095804a80546123e0151833d8054614c20151841d8054606c6015184388054613c6015182d6805460aee01518247805460bda015185168054605ee0b06804ac28e4012b00a9004ac10f4012b0431004ac02e4012b01a7004ac0614012b00cb004ac119c012b0593004ac1654012b0599004ac196c012b0333004ac05dc012b081b004ac2704012b011b004ac025402a3051b00a8c123402a30b0700a8c0bdc02a3078b00a8c03cc02a3076100a8c1d8c02a3016900a8c053c02a30691044c4046e02ba04e28081c16540207065b0081c009c020704a90081c129c020704ab0081c21bc020708930081c12b402070b650081c0e84020706770081c0d9c020701770081c1ac40207048f0081c188402070b070081c1624020708710081c278c020702f70081c1614020705810081c15f4020705790081c2ddc020705770081c2b0c02070a2d0081c242c020701830081c0bcc02070b270081c2494020701630081c2174020706790081c054409c5008182c9802060b2a0081802380206004e00818038802060a520081851c8020601520081801a80206087a0081819980206095200818253802060956008184378020611260081825680206085e0081805c80206030a008180408040e16ca0103833b8040e02ee010383588040e1382010383108040e164e010380b48040e02c60103844c8040e0cf2010380a88138a01030a390040c01c4010300a90040c009c010305290040c011c010300350040c10f40103042f0040c02e4010301a70040c065c010301850040c032c010300c30040c164c010305950040c16640103065b0040c0ccc010304670040c0204020701770081c17ac0207081b0081c2704020700950081c146c0207048d0081c2c1c020702f70081c1e2c020700f30081c1d84020707630081c05a40207014f0081c1a44113100958199802560172009580c2802560b2a009580bb802561382009580cb802560196009582cc802561306009580af80256020600958079802560ca20095844c802560f160095823081a42010305290040c28e4010300a90040c0bfc010305930040c12a4010304a70040c12ac0103086f0040c11d40103046f0040c247c0103067b0040c29840103083b0040c1624010308710040c278c01030b250040c1f04010305ad0040c15dc010305850040c0dec010305ed0040c2b0c01030a2d0040c2d7c010304a10040c1d74010309fb0040c019c0103051b0040c015c0c3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x503004ac2314012b00cb004ac15040179008182188020600a60081809080206017a008180cb81e4200e30a390038c018c00e3043d0038c164c00e303330038c12a400e304a70038c12ac00e3086f0038c12b400e305bb0038c2ffc00e3084f0038c0fac00e30a3b0038c21fc00e308710038c226400e3059d0038c069400e305e10038c05bc00e3087904594011e006a0047817f8011e0b260047832d8011e1472004780138011e08ea004782388011e00e2004780548011e0a52004780238020601020095824580256045e009586348025613e60095807680256044e0095817b8025605f20095819380256012a00d1821780346020600d182338034601a200d3848f8034e076600d38069805461132) (ReplayFast.packedGroup 2 0x69c164c01a703350069c0ccc01a70a390069c032c01a701a70069c21fc01a70b9d04eb40346147200d18054803460b2600d1818a803460a0600d184628034617fe00d185788034610fe00d18065802f2012b0431004ac06dc012b0467004ac28e4012b00a9004ac10f4012b0593004ac0bb4012b0081004ac2ffc012b0071004ac21fc012b))))
def a4 : List (Nat × Nat) := [(35,0x3fc1f80f005d02dc12602f), (56,0x1c00ce05d024c10007d03a018009003e01800bc05a026), (64,0x10007903b01d00c204101f00f0060019), (74,0x4001fe0ce06082f81740b8058024c0fa07903b012008203001780b404c019), (104,0x4001fe0e1067030417c0ba05c02c0126080024010407803801800bc05a026), (105,0x2820ce05d024c10007d03c818409003e01800bc05a026), (141,0xb802000f2071027812406002f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3900c1c02a40307033500c1c1b040307058b00c1c161c0307058300c1c15fc030704f500c1c12ac030704a900c1c11bc0307046900c1c129c0307047300c1c0ad40307022100c1c07cc030701f700c1c07bc0307073b00c1c2bbc0307025300c1c09840307073900c1c12940307071300c1c1b940307070900c1c1d2c0307030900c1c1c84030702f300c1c145c030700c500c1c032c0307014b00c1c21fc0307082700c1c0ed4030705c500c1c2e3c030703b100c1c27ac0307002100c1c04dc16150181832d80606091a018185838060603d60181815680606066a01818255806060952018182368060608d601818258806060a56018182968060614e6018182ec806060ac2018181108293a02a3065b00a8c123402a30b0700a8c0bdc02a3059900a8c0ab402a3059500a8c0cd402a3002700a8c085c02a3047700a8c2bbc02a304a100a8c040c02a3033100a8c0b6402a3017500a8c2c0402a3043100a8c145c02a300cb00a8c052c02a3019700a8c209c02a302fb00a8c05440303017f00c0c14b403030a7300c0c12e40303027b05374054606360151814d8054614f20151833680546152a0c3e8081c1ff4140d00d382c98034e0cb600d382468034e160e00d380238034e00e200d382cc8034e055a00d3851c8034e015200d3801a8034e066a00d380138034e095600d3823a8034e08e200d381138034e064e00d380698040e02a20103823b8040e15de010382508040e03020103816c8040a0303059300c0c166403030a3900c0c10f40303033500c0c05d40303046700c0c10c4030300b900c0c065c030301a700c0c25440303065100c0c0c6c0303017f00c0c2a9c03030a3b00c0c25740d5d017f810b805fe095a017f8234805fe094e017f82fe805fe05420bb280bac165402eb04ab00bac12a402eb04a700bac19dc02eb03ed00bac0df402eb06b100bac013c02eb013300bac188402eb051700bac2b6c02eb0b1f00bac052c02eb0c2b043340546004e01518023805460b2601518038805460b32015180698054608e2015182468054608ea0151832d80546044e0151819380546160e0151817b805460b2a0151851c8054601520151801a8054602a20175816c805d602ea017f81da805fe10fe017f8065805fe0c02017f828b805fe085e017f8179805fe0fe2036680bac164c02eb059500bac28e402eb00a900bac10f402eb02ff00bac0ccc02eb046700bac10c402eb00b900bac032c02eb019700bac069c02eb087f00bac209c02eb095100bac210402eb03b100bac27ac02eb011900bac257402eb058500bac24ac0b11016d82c9805b60b2a016d82cc805b61472016d8054805b605fe016d819a805b60d82016d8234805b6094e016d813d805b604e2016d830d805b604e6016d858c805b61476016d832e805b614ee016d84f5805b600aa016d800b805b60862064e80a8c011c02a3059300a8c01c402a3059900a8c0ab402a3059500a8c0cd402a304ab00a8c11a402a304a700a8c054402db061b00b6c097c02db04b100b6c1f0c0df10151825580546008e015182c98054600e2015182cc805460206015180138054601a60151823880546091a0151823a805460cb60151811380546064e015185838054605ee01518156805460b2a0151851c8054601520151801a80546066a015182568054608da015182378054608d2015182538054608e601518315805460972015182fe80546140e0151814f805460986015181108054603e6015180fb8054603de01518252805460e260151837c805460dca015185778054604ce0151839c805460e12015183a580546061e01518179805460a2e0151806580546032e0151843f8054612a203b48081c0ab4020702770081c0a340207062b0081c1be4020704c303e14034e055a00d382558034e066200d3828e8034e04ee00d381468034e0c5600d3837c8034e098607c28038c28e400e300a90038c011c00e300350038c10f400e302ff0038c164c00e3065b0038c0cd400e300270038c12a400e304a70038c12ac00e3086f0038c12b400e304750038c11c400e3048b0038c08bc00e30c690038c27cc00e300ed0038c0b6c00e3021f0038c2b3c00e302270038c0bdc00e303270038c01c401a703a10069c19dc01a703b50069c0f9c01a706b10069c21fc01a706210069c032c01a705890069c21c401a70aa70069c278c01a705850069c16b401a705350069c160401a705ed0069c15f401a705790069c2ddc01a705770069c2b0c01a700950069c034401a700bd0069c147401a70af90069c0f8401a7027d05be40346095600d1825380346095200d1833b803460d6200d18310803460b1200d182c2803460b0200d182be803460af200d1805480346083e00d1862480346085e00d184c08034606fa00d1834d80346001a00d1851280d32012b04ab004ac129c012b04a9004ac19dc012b06b1004ac1884012b0589004ac1614012b0581004ac15f4012b0579004ac0bcc012b0245004ac1274012b037d004ac3104012b004b01a6401c60b260071819a801c605b600718567801c6043e0071851c801c6015200718191801c6087a00718233801c6036e00718218801c600e20095840980256032e009580ca80256017a0095817980256048a0095824e80256012a00d1843f8034606ee00d182a1803460a060c0e804ac0bcc012b06c1004ac162c012b0587004ac160c012b057f004ac1714012b09f1004ac3104012b004b034b401c60b260071819a801c605b600718567801c6043e00718360801c60b16007182c3801c60b06007182bf801c600e2009581cb8025610d6009582e2802560756009581d7802560afa009585bb8025609ce00958295802560b02009582bb80256075a0095829a80256151a009585618025615f2009583f38025607620095861481a5a00e304310038c06dc00e304670038c28e400e300a90038c10f400e305930038c0cd400e300950038c034400e300710069c034c020700bd0081c27fc020702f30081c27d4020702450081c127406a5) (ReplayFast.packedGroup 3 0x18f82c98063e0cb6018f82468063e160e018f82568063e05fe018f80238063e00e2018f82cc8063e01a6018f80138063e1472018f801a8063e087a018f817b8063e0152018f811b8063e02a2018f816c8063e02da018f80c08063e0bfa018f82538063e066a018f82348063e055a018f81638063e0306018f82528063e0536018f85d98063e098a018f818f8063e0956018f83898063e0662018f82388063e08de018f85278063e049a018f81258063e0e7e018f83838063e0906018f817a8063e169e018f85ea8063e02ea018f828b8063e0862018f80d38063e0f6a018f850f8063e0762018f809980dba0307033100c1c11b4030702ff00c1c1f1c030702f700c1c164c0307059500c1c16640307))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f700c1c05b4030702ff00c1c0604030704ad00c1c17f40307018300c7c0cc4031f059500c7c0cd4031f04ab00c7c11a4031f04a700c7c1294031f071300c7c0a6c031f0bb300c7c0c7c031f018f00c9c07240327073f00c9c120c03270bd500c9c14540327051700c9c05d4032700cb00c9c069c0327087f00c9c287c032703b100c9c04cc06dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7100c1c164c0307059900c1c0ab40307048d00c1c196c03070b0700c1c034c0307023700c1c00d403070a3900c1c02a40307015100c1c0b64030702c700c1c10f40307) (ReplayFast.packedGroup 0 0x307002700c1c011c0307))))))
def a5 : List (Nat × Nat) := [(56,0xff07e03041740b7049810406002f), (74,0x4001f00c105f02e01600a904981e0082021), (104,0xf806082a4126078037010407603901800bc05a00e), (105,0x1fe0fc05f02e816e0a9049810406002f), (129,0x8003c41dc0cf06282c0152093), (168,0x7141fe0fc078830016e0ad054827812607d02080f806002f), (182,0xf807883801a20c005d02b012604101e00c005e026), (186,0xe283e01c00c004e024c10007d03c010407c030), (191,0x3c41dc0e8072033c18a0b705682a414e093), (192,0xe284041fe0f1072834019e0bf05b82b8152093), (193,0x4041fe0fc06602e816e0a9049810406002f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16780b3806760c42019d861680676163e019d84d38226202cf04ab00b3c28e402cf00a900b3c10b402cf043d00b3c02e402cf01a700b3c119c02cf095d00b3c219402cf059300b3c0ccc02cf045900b3c065c02cf059500b3c166402cf04ad00b3c059c033b0bfd00cec28dc033b092b00cec13ec033b059d00cec2cc4033b0bb900cec2ea4033b063100cec03cc033b006704894059e06660167822c8059e085a0167805c8059e034e016780658059e0b2a016782cc8059e163e0167844c8059e134e016780978059e02ce019d807b8067601ea019d833f8067610f6019d802b81e2a03270a3900c9c10f40327059300c9c0ccc032704a900c9c129c032704ab00c9c21bc032704ad00c9c0fb40327084f00c9c16ec032703eb00c9c0f7c03270a7f00c9c2b6c0327059d00c9c059c0327019f00c9c219c0327063100c9c216c03270b3102dc4063e085a018f851c8063e087a018f82c98063e0952018f82538063e0956018f84378063e095a018f844b8063e0b3a018f80c78064e07da019384278064e0b760193840f8064e165e0193856d8064e0c620193842d8064e10ce01938598816e2031f04ad00c7c10f4031f089700c7c1674031f042d00c7c12ac031f04a900c7c129c031f082900c7c257c031f086700c7c063c032703e100c9c21b40327081f00c9c18840327092b00c9c18c41661018f80978063e0202018f850f8063e1856018f82cf821f201ab00d3006ac146c01ab042d006ac011c01ab0593006ac01c401ab0599006ac0ab401ab0595006ac28e401ab00a9006ac00d401ab043d006ac0bfc01ab065b006ac0cd401ab0027006ac1b0401ab058b006ac161c01ab0583006ac15fc01ab0469006ac129c01ab016d006ac147401ab00b9006ac052c01ab00d500c7c0c7c031f04b900c7c186c031f018f00c9c0654032706ef00c9c064c033b04c300cec05d4033b015100cec1714033b03b100cec0eb4033b028f00cec1e740d050195825c8065614c607f680c9c155c032706ef00c9c13c4032704c300c9c2c1c0327015100c9c11f40327028f05ea4063e01aa018f818f8063e004e018f80238063e0b26018f80388063e0b32018f80698063e02da018f828e8063e0a36018f81568063e0646018f819a8063e1472018f82558063e08de018f82398063e0556018f814f8063e04ba018f812c8063e0f86018f80a88063e051e018f80c78064e05e6019383a582c02031f00a900c7c1b04031f058b00c7c161c031f058300c7c15fc031f04f500c7c05d4031f05c500c7c2e3c031f03b100c0c0084049101758216805d6082e07b4806ac28e401ab00a9006ac01c401ab00d3006ac146c01ab042d006ac00d401ab043d006ac009c01ab0047006ac164c01ab0599006ac05b401ab051d006ac02e401ab0197006ac052c01ab02ad006ac165401ab065b006ac0cd401ab04ad006ac12ac01ab00d500bac1f0c02eb015100bac0c4c02eb025f00bac0a3c02eb070d00bac0c6c02eb04b500bac1a3402eb0b6f00bac12f402eb0b0700bac11f402eb048f00bac2f5402eb0c3f00bac05d4030303ed00c0c26a407b501758336829e201ab0a39006ac02a401ab0071006ac034c01ab051b006ac10b401ab0035006ac10f401ab0027006ac011c01ab0593006ac166401ab016d006ac147401ab00b9006ac065c01ab014b006ac032c01ab02ad006ac165401ab02ff006ac196c01ab0335006ac0ccc01ab04ab006ac11b401ab0469006ac129c01ab0473006ac12c401ab04b3006ac0c7401ab061b006ac13c401ab06ff006ac1c3401ab0b07006ac0c6c01ab06f3006ac11f401ab048f006ac139c01ab0713006ac035402eb032b00bac067c02eb015100bac0c4c02eb026300bac0a3c02eb073b00bac2f5402eb02fb00bac1f1c02eb01ff00bac209c02eb055d00bac015c02eb017500c0c319c03030b1300c0c2cc4030309bf00c0c24ac10e100d5851c80356015200d5821e80356017200d580d380356032e00d582c9803560b2a00d5819a80356066600d58253803560f4a00d5843380356030600d580ba8035607c200d580c0803560a2a00d5806a8063e002e0ad680c1c164c0307033300c1c28e40307043d00c1c1e940307046700c1c2cc403070a7f00c1c21b4030703df00c1c25741255018182ca8060606660181833b8060607da018180ba8060607c2018181b3806060d620181828a806060202018180298060618f6034c80b6c0ab402db059300b6c0cd402db002700b6c12ac02db04a700b6c09dc02db028d00b6c054402db07c300b6c130c02db04b100b6c12cc02db070d00b6c1bcc02db024f00b6c139c15010151837c80546045607288069c011c01a705930069c01c401a705990069c0ab401a703350069c12ac01a700d300a8c08ac02a3018100a8c040c02a301f700a8c054402db028d00b6c252402db072900b6c130c0f8501518038805460b260151801a80546008e0151851c8054601520151806980546046e015180a8805b6066a016d8246805b6004e016d832d805b6160e016d82cc805b6055a016d80c0805b60206016d80f7805b615de016d839c805b60442016d8115805b605ee016d82ca805b6087a016d817f805b60d82016d82c5805b60b0e016d82c1805b60afe016d827a805b6095a016d8255805b608da016d8237805b608d2016d8253805b608e6016d828e805b602da018383158060e0972018382fe8060e09860183814f8060e0e52018382528060e0e26018383728060e0626018381848060e0e96018381798060e0e860183828b8060e018a018380658060e02960183843f8060e104e018381da8060e0b8a018385c78060e0762018384f58060e00420b0a80c0c11b4030302ff00c0c164c0303003500c0c011c03030a3900c0c02a40303007100c0c034c0303023700c0c0544030307c700c0c196c0303048d00c0c2c1c030302f700c0c1664030302ad00c0c10f40303002700c0c12b4030302d900c0c0b1c0303016d00c0c0604030705fd00c1c060c031f029f00c7c094c0e75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18f83108063e12ba018f840f8063e0d5e018f8318829e202030a390080c02a40203042d0080c10f4020300b90080c065c020305930080c1654020303330080c063c0203052b0080c2a9c02030a3b0080c29dc020307dd0080c0674020303d30080c28dc0203010104d34063e1472018f80548063e085a018f821e8063e0172018f80d38063e032e018f80a58063e0b26018f82ca8063e066a018f81998063e08d2018f82538063e094a018f81848063e031e019380c980686033a01a184338068602ce01a1833b8068607c201a1835880686025e01a1808080686185a07b880cec111c033b044505e04059e085a016782c98059e0b2a0167851c8059e0152016782558059e0952016782538059e10ce) (ReplayFast.packedGroup 2 0x59e0b26016781998059e1472016780548059e0b2a016782168059e033a016780808059e0a5a016782738059e06160167821e8059e0172016780d38059e032e016782568059e0956016782548059e094e016781ed8059e07b20167844c8059e08ce016780b38063e0b3a))))
def a6 : List (Nat × Nat) := [(105,0xff07e02e816e0a9049810406002f), (106,0x10007f83f01740b7049810406002f), (128,0xf807003301800ba04982000fa04101800bc052020), (168,0x2000ff07d03b81bc0b7), (179,0x1f00e006002e812608003e818409004101800bc052020), (182,0x2000ff07e03c41c20cf05d02dc150093), (186,0x6001b008203b01780b4052020), (192,0x2e8033418009304001c00c204101f00c004001f), (193,0xbe05e01c00cc05d024c10007d03d01e40d0038), (202,0x8003c41dc0ed068031415a093), (206,0x18007d030815409e04502080f8070020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f82c1804be0afe012f818a804be0252012f80978059e01da0167816d8059e14ce016782e28059e159e016782c08059e158a016784e98059e075e016785018059e141a0167851b8034a025f05990097c0404016d0129818a804a608ce012980cb804a6034e012983c8804a612ba06ae8080c0c54020306c10080c162c020305870080c160c0203057f0080c15ec020302f30080c014c020300450080c1fc402030a2b049c402160b2a0085836080216141a00858218802160a1e008580a58309200d3004f0034c0c0400d300470034c28e400d300350034c10f400d302ff0034c164c00d3065b0034c0cd400d300270034c1b0400d3058b0034c161c00d304ab0034c12a400d304a70034c165c00d3059b0034c015c00d300d50034c188400d3084f0034c1ac400d306770034c06d400d300690042c146c010b00710042c0214020308630080c16fc020303410080c2a3402030a030080c28340203057d0080c28dc020305790080c31d4020303730080c04cc020300d30080c0d640203048f0080c1564020304f70080c0c3c020304e90080c0c1c020302370080c1e14020302f30080c0514147d006982c9801a600ae00698427801a6004e00698255801a6094e00698254801a60c4200698358801a60cee006980da801a608ce00698256801a617fa006982ce801a60b3600698156801a60b2e0069851c801a6087a0069832d801a6066a00698360801a60b16006982c3801a608d200698246801a6020600698583801a605b6006980f5801a610c6006982df801a60c8600698320801a6140600698506801a60afa006984d6801a6146e006982bc801a618ea006981b9801a6026600698069801a606b2006983f8801a605e600698612801a6131a006980cc801a6035200698357801a61256006982fb801a603120069818f801a60e2e0069818d82eca009f00470027c00d4009f05930027c009c009f04ab0027c12a4009f04a70027c013c00d3059b0034c015c00d306210034c1ac400d306770034c035400d3084f0034c06d400d100d5815680356095600d5813b8035605b200d581468035602da00d583158035602a200d5826181f0a00d305930034c015c00d3059b0034c196c00d303350034c009c00d300d50034c123400d30b070034c0bdc00d300690080c0b6c159d0069818a801a6095600698253801a6095200698310801a60d620069833b801a6095a006985fe801a60b3a0069848d801a60b26006982cb801a614720069821e801a60d82006982c5801a60b0e00698431801a60b7e00698321801a6151a00698501801a6141a006982be801a617520069851b801a60af20069863a801a616ee006981b9801a60aee00698069801a61586006981ac801a60fe200698179801a6184a006980a4801a60f160069803481d9a01ab0027006ac12ac01ab04a7006ac12a401ab0621006ac1ac401ab0677006ac12b401ab0bfd006ac167401ab091b006ac164c01ab0597006ac28e401ab043d006ac0bfc01ab065b006ac1b0401ab058b006ac161c01ab0071006ac218c01ab05bf006ac190c01ab0a8d006ac280c01ab0a0d006ac15f401ab0ba9006ac28dc01ab0579006ac31d401ab0b77006ac0dcc01ab0577006ac2b0c01ab00d3006ac0d6401ab048f006ac2c1c01ab04f7006ac0bdc01ab0307006ac08dc01ab0a2d006ac0e1401ab0079006ac00f411d900d380998034e08ce00d381998034e104600d380248034e167600d382068034e139a089a8038c08bc13e5005782cd8015e0b2e0057832d8015e0b12005785538015e0b0a005782c08015e005608628027c011c009f0a390027c00d4009f043d0027c164c009f00270027c12ac009f04a90027c129c009f00710027c1664009f00d30027c146c009f00d50027c0cc4009f02d90027c0404009f01050027c0154009f00450027c013c00af00570094c1884025305890094c1614025305810094c15f4025305790094c1a5c02530b830094c31440d09005780138015e006a005780388015e01a60057806a8015e0662005780238015e05b2005780808015e14720057821e8015e0a36005780828015e009e005780228015e00aa005780298015e05e6005780548015e085a0057805c8015e034e005780cb8015e0196005782c98015e0b2a005782cc8015e0666005782568015e0d620057833b8015e08ce005783ee8015e12ba0057802b804a617fa01298357804a60b3a0129853c804a612a20129822b804a602ae01298193804a60252012f8348804be0a56012f8296804be0cba012f846c804be06ea012f83f580eaa025305930094c0ccc025304570094c2ea4025300270094c1ac4025306770094c055c0253065b0094c28e4025306310094c26b4025300670094c209c0253075d0094c0bdc025302e70094c2c1c025307e50094c13bc0253048f01fe4015e1236005782568015e0b12005784388015e13c60057844c8015e0b0a005780978015e0b020057833f8015e0bee005782be8015e0b3a005784478015e0af2005785d48015e00ae012985bb804a60aee0a2c8082c28e4020b00a90082c10b4020b00b90082c032c020b05930082c1654020b04a90082c129c020b04ab0082c21bc020b04ad0082c213c020b05bb0082c0e74020b03eb0082c28ec020b05890082c21c4020b09e30082c1674020b05850082c2ea4020b05810082c15f4020b05790082c2ddc020b05770082c2b0c020b0a2d0082c244c020b00570082c019c10f50101828d80406085a010182c98040609ea010182548040608e2010182358040608de0101823480406094e010180808041609ce0105838e80416020a012981f6804a607aa012985f6804a6126e01298247804a60e0e0129837181bda020b0a390082c02a4020b042d0082c10f4020b00b90082c065c020b014b0082c164c020b05950082c0ccc020b04ab0082c12a4020b04a70082c0674020b08670082c059c020b01050094c1f74025306770094c1ac402530c2d0094c30ac025307870094c04a4031f011700c7c16ac0b71) (ReplayFast.packedGroup 4 0x1ac164c006b065b001ac0cd4006b0027001ac12b4006b04ab001ac11d4006b046f001ac11a4006b04a7001ac0bfc006b0047001ac013c006b0069001ac0224006b007f001ac020c006b051b001ac1234006b0b07001ac04bc006b0167001ac00d402db058900b6c2a9c02db058500b6c1f0402db053500b6c17f402db058100b6c1a0402db0a6700b6c2f6402db00ed00b6c27ec02db0b0900b6c166402db04a100b6c0a6c02db05dd00b6c129402db01cd04424059e0cb6016782468059e160e0167819a8059e004e016782568059e09560167823a8059e08de016782348059e094e0167851d8059e068e016781d88059e0f820167829a8059e0bfa016785ec8059e01da016784fd8059e1612016782cc8059e09420167814d8059e0bba016782528059e039a08848097c013c025f00690097c020c025f051b0097c01fc025f03010097c011c025f02ff0097c164c025f04ad0097c0b64025f00d50097c1664025f00ed0097c2be4025f07ef0097c0eb4025f027f0097c14b4025f053505be400d600d200358013800d6095600358253800d6095200358310800d60d620035833b800d608620035801a804be036e012f8238804be009e012f8529804be08ea012f82c9804be0cb6012f8041804be0a36012f8246804be044e012f8193804be00fe012f8044804be1472012f8054804be008e012f821e804be05fe012f819a804be0d82012f82c5804be0b0e))
def a7 : List (Nat × Nat) := [(26,0x1fe0fc05d02dc12602f), (43,0x1ab838a0ff07882dc126040), (56,0x7141fe0c105b82b8150093), (66,0x197438a0c004982000f206102080f005e020), (105,0x358197438a08003e81e40c205e02800f003a019), (106,0x7f83f01e20e106782e816e093), (128,0x7c033c17c0a90498184082021), (130,0x3801800ba04982000c004101e00c005e029), (148,0xd5e14104982000fa07903b0184076038)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a1819380686190201a182a480686033201a180d0806a6106e01a981e3806a606ae01a9809082542034304a700d0c164c0343033300d0c0c540343051d00d0c06640343084100d0c219c034301a900d0c051c03430a3900d0c12b4034304ab00d0c12a40343051b00d0c25d40343098700d0c2c540343016100d0c064c0343036900d0c0d9403430bef00d0c119c0343095100d0c16740343052b00d0c25740343011900d0c26b4034305ab02dc4064e0332019380a08064e0242019384a88064e0f22019381a78064e000a06d680b6c196c02db04ab00b6c12a402db04a700b6c0e8402db067700b6c0d9c02db034d00b6c180c02db06b100b6c20dc02db0bf300b6c188402db051b00b6c042c02db058900b6c278c02db000500b6c161402db058100b6c15f402db057900b6c2ddc02db0c2f00b6c15dc02db013f00b6c2c140eb5012f819a804be062a012f84fa804be00d2012f832d804be1902012f828e804be0956012f8254804be094e012f8174804be1832012f8097805b602da0193833b8064e07ee019381be8064e0c06019383588064e02660193841b8064e180e019381078064e0c420193828d8064e0b120193856d8064e163e019382c28064e10ce019386158064e0b02019386168064e0286019380a08064e0afa019384748064e12c20193858d8064e0af2019381728064e1706019381ed8064e039e060480b6c0ba402db031500b6c196c02db012100b6c05b40327058100c9c15f40327085f00c9c284c0327057900c9c301c0327051b00c9c2fb4032709d300c9c063c03270b4300c9c050c0327096100c9c2e0c032701cf02754063e0266018f80988063e07ba018f827380f8a02db012100b6c11c402db047500b6c196c02db048b00b6c089c02db032700b6c10dc02db06c100b6c12ac02db04a900b6c129c02db058500b6c162402db062100b6c1ac402db06cf00b6c119c02db095100b6c020402db019900b6c02ac02db016700b6c302402db05b700b6c20dc02db0ac901c14059e0d820167850683092025f04710097c11d4025f065b0097c122c025f02270097c0c9c025f05490097c0c54025f03350097c1b04025f04f50097c12b4025f04ab0097c12a4025f04a70097c2b14025f0b870097c0d9c025f03650097c15e4025f08370097c301c025f059d0097c15f4025f051b0097c1604025f09750097c1614025f0bcf0097c2834025f05890097c3094025f06210097c051c025f01990097c2c5413590069818a801a60d82006982c5801a60b0e006982c1801a60afe006982bd801a605e600698607801a600a6006984fa801a6162e0069860c80d4a009f00270027c0c54009f051d0027c28e4009f04370027c00d4009f05930027c1b04009f058b0027c161c009f05830027c12ac009f04a90027c129c009f05990027c013c00d300690097c180c025f085f0097c171c025f04310097c1604025f05790097c0224025f02f30097c0154025f00450097c1a5c025f0c4f01c1401a6009e006982c9801a60b2a006982cc801a6004e0069818a801a60a3a0069851c801a6086e0069801a801a60cb60069819a801a6095600698254801a608e200698237801a6094e0069811a801a60a3200698640801a600d2012f8310804be0d62012f833b804be0d9e012f8041804be1706012f8365804be0af2012f82be804be0b02012f8044804be05e6012f8029804be17aa012f830a804be08fa012f827481962011305950044c1b0401130a0d0044c02d40113014b06124020e08ce0083818a8020e086e008380558020e008a008380108020e026e008385dc8020e131a06ae8034c164c00d305950034c0c5400d3051d0034c28e400d304370034c0ccc00d3046f0034c162400d30b1f0034c161400d305810034c15f400d305790034c1a0c00d300ab0034c011400d301370034c02dc00d30c830034c052c00d301810034c31c400d307870034c21b400d3069b0034c0c3c00d3079d0034c123c00d30c450034c1b8c069d004f82c98013e0b2a004f82cc8013e006a004f832d8013e1472004f80138013e095a004f81808013e14a6004f86408013e008e004f828d8013e012e004f8027801a605660069828c801a600d2008382c48020e154e008382c28020e0b02008382be8020e0af2008385aa8020e0d2e008380e88020e0c1e008382a68020e03f2008380f682dba00d3051b0034c023c00d3007f0034c025c00d300990034c294c00d303010034c164c00d305990034c0c5400d3051d0034c0cd400d304ad0034c12ac00d304a90034c129c00d306210034c247c00d306b10034c19dc00d306cf0034c01a4010705810041c15f4010705790041c2d54010706970041c157c0107027b0041c1a8c010701f90041c29cc010701ed05b7401fe062a007f8022801fe17aa007f8580801fe094203808034c164c00d305950034c1b0400d30a030034c28dc00d305990034c129c00d303350034c11a400d30bcf0034c186c00d30a0d0034c119c00d303150034c28e400d304370034c162c00d305870034c160c00d3057f0034c309400d3098d0034c052c00d301990034c06a400d306af0034c02dc00d307dd0034c29e400d300ab0034c226c00d3031b0034c24541705004f828d8013e0cb6004f86408013e062a004f828e8013e0d82004f827a8013e095a004f82558013e0952004f82538013e0c06004f842f8013e078e004f81e28013e10a2004f84d78013e08ce004f82c08013e0b3a004f82478013e0b0a004f85e78013e141a004f85c38013e0b12004f80298013e0242004f83108013e146e004f84c48013e184a004f847e8013e1136004f80d48013e02ae004f83188013e111e081e8023c196c008f0c810023c1654008f05990023c0c54008f051d0023c1b04008f04ab0023c12a4008f04750023c11c4008f04a70023c1234008f08370023c0404008f02270023c180c008f085f0023c0f1c008f08510023c0c9c008f04670023c1604008f05850023c2834008f05890023c28dc008f07bb0023c26340d5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x58100b6c119c02db059d00b6c161402db016700b6c162402db05b700b6c2a9402db0c1700b6c188402db05f100b6c0ef402db065100b6c06b41005012f82c9804be066a012f8034804be08e2012f823a804be0cb6012f8245804be044e012f8193804be062a012f828e804be1472012f821b804be13ea012f8097805b602da01a980d0806a6035201b78604806de106e01b781e3806de06ae01b781df806de08ce01b78515806de010201b7805580e0a0353033500d4c0ccc0353046b00d4c11bc0353046900d4c0cdc0353016700d4c16040353057d00d4c217c03530a1300d4c15e4035306f100d4c1a5c03530b9500d4c042c03530c3103c34068608e201a1823a806860b2601a1832d80686044e) (ReplayFast.packedGroup 2 0xb6c164c02db033500b6c11c402db022f00b6c11d402db065b00b6c122c02db022700b6c31a402db0bb100b6c0c7402db04a700b6c009c02db055100b6c1f0402db032700b6c0c5402db003500b6c1b0402db04ad00b6c12ac02db04a900b6c11bc02db083700b6c27ec02db085f00b6c0f1c02db03c500b6c0e9c02db))))
def a8 : List (Nat × Nat) := [(35,0xe283f01f00c005f02dc152093030810407602e), (39,0x7f83f01800ba05b824c0c2041), (52,0x7e03e018a0c10498184082021), (63,0x3f013c0930308104058021), (65,0x357830012608003e81e40c204f02080ec06001f), (68,0x32e871418009304001e40c204101e00e0060020), (151,0xfc07c030417c0ba05b828012606102080c005c026), (179,0x65d0e2858012608003c818409e020), (182,0xb004001fe0fc06082f01740b705802a412608003c8184070020), (199,0x7141f8093030817409001d), (201,0x16107e024c12008003c81d80c204101c00a4040019), (208,0x16107e03e017c0ba05c02dc13009304801e40c204101800b804c020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f82458023e045e008f86348023e0a92008f81138023e1902008f817b8023e064e008f8047803e6106e00f9828d803e601f2014d80a6805860a5601618296805861476016182a3805860aa2016185748058614ee0161857c8058608ce0161824d8058607a6016185388058602c2016d820b82612029b059300a6c0cd4029b033300a6c3024029b033700a6c146c029b06c100a6c12b4029b04ab00a6c12a4029b04a700a6c2dbc029b0b7b00a6c0c74029b016d00a6c0b74029b050300a6c2be4029b014d00d0c14a4034301a100d6c13fc035b0aef00d6c1274035b01ad00dbc15f4036f058100dbc1614036f0abd00dbc226c036f058900dbc1884036f0bfd00dbc247c036f069100dbc1674036f010700dbc25ac143901ad851c806b6086e01ad82c9806b6066601ad82bc806b610d601ad8341806b60d0a01ad820b806b6015601ad801d806b6017a01ad8063806b60efe01ad84dd806b6102a01ad857a806b607b601ad827380f820343046d00d0c11ac034309b500d0c233c0a41016d8254805b6094e016d8255805b610de016d81f7805b60a3a016d81f6805b6109e016d82dd805b607d6016d8233805b612ea016d82c4805b610f6016d82c2805b602ae016d82c0805b6130a016d82be805b605ea016d820b805b615de016d824d821aa029b02db00a6c0844029b04ad00a6c2dec029b0b6f00a6c11b4029b046b00a6c129c029b050300a6c053402db052100b6c183c02db04c700b6c1fd402db0b350379405360422014d813f805360c5a014d837f805360de6014d814f80536049e09b0807cc12b401f30301007cc04bc01f302af007cc0b6c01f30649007cc03e416dd012f828d804be0132012f857e804be14da012f81f4804be093607a0807cc12b401f30b7b007cc0c0401f306c1007cc0b6c01f3014d007cc160401f30585007cc162401f3084f007cc2be401f305a9007cc09f401f3029f037f4023e08e2008f81178023e08ea008f82c98023e0cb6008f82458023e044e008f81938023e006a008f80138023e1902008f80278023e1472008f821b8023e066a008f83608023e0b16008f82c38023e0b06008f827a8023e0956008f82548023e094e008f83018023e0a46008f842f8023e078e008f82e38023e01da008f81e08023e0b02008f82338023e0af2008f82818023e15f2008f85e78023e0706008f84968023e1136008f80558023e10aa008f84098023e0d0a008f80cb8023e0076008f805e8023e1492008f829a83012009f00350027c164c009f065b0027c0cd4009f00270027c1b04009f04ad0027c11a4009f04a70027c013c011f022f0047c3204011f00f90047c0c04011f008f0097c04bc02db083700b6c217c02db00ed00b6c160402db0a4900b6c293402db0bcf00b6c0b6c02db053500b6c1f9c02db0bd900b6c2df40949012f8180804be004e012f819a804be00d2012f8238804be045e012f823a804be0cb6012f8245804be044e012f8193804be0a92012f818a804be0a3a012f828d804be00e2012f804c804be025e016d8358805b60d9e016d833d805b605b6016d80b680686055e064880b6c0b6c02db0c0900b6c146c02db033500b6c1b0402db04ad00b6c2dbc02db0b7b00b6c0c7402db014d00b6c160402db058500b6c2af402db016700b6c162402db019900b6c1a4402db01570328405360afa014d85178053616aa014d85ec8316a025f051b0097c025c025f0c090097c0cd4025f00690097c0c54025f051d0097c12ac025f04a90097c129c025f06210097c1624025f0b1f0097c1614025f05810097c15f4025f05790097c30bc025f0ac50097c274c025f01410097c0664025f01210097c1f6c025f005d038b4023e045e008f832d8023e066a008f80138023e0952008f82538023e0956008f84378023e1126008f82568023e0cee008f83018023e0d62008f841b8023e0c42008f828d8023e154e008f804c8023e012e008f8047804be16f6012f85b2804be069a012f81da804be05b6012f85ec8316a01f30027007cc164c01f30335007cc013c01f30069007cc196c01f30c69007cc0bdc01f30035007cc08bc01f30c81007cc11c401f30475007cc122c01f30227007cc0c5401f3051d007cc0ccc01f304ad007cc12ac01f304a9007cc129c01f3012f007cc08ec01f30551007cc2bbc01f30bb1007cc0bd401f3031d007cc05b401f30677007cc180c01f306b1007cc20dc01f30c07007cc2dec01f30621007cc146c01f304ff007cc0cdc01f30589007cc21c401f30adb007cc2c7c01f309b5007cc161401f30679007cc219c01f302e7007cc160401f30c2d007cc15f401f30579007cc30bc01f30147007cc053401f3077f007cc272c01f3045d007c405b60b26016d819a805b6009e016d8245805b6004e016d801a805b6045e016d832d805b618d2016d817b805b6025e016d811d805b615de016d817a805b60482016d811f805b600d2016d8640805b6062a016d828e805b61472016d821b805b608e2016d8237805b602da01a180a580686028e01a185cd80686015601a180d480686106e01a180f880686070601a180ef806860fae01a080d4c0cd40353047100d4c08bc0353047500d4c196c0353048b00d4c089c03530c6900d4c2ec40353055100d4c0c9c035302f700d4c009c035304ad00d4c146c0353007100d4c25d40353077f00d4c2dec0351016d82c9805b6066a016d8027805b60916016d8013805b6006a016d8117805b60cb6016d8634805b605ee016d8097805b60476016d8577805b605ea016d8238805b608ea016d8113805b61762016d82a8805b60482016d811f805b600d2016d8193805b61902016d818a805b60a3a016d851c805b6086e016d8256805b602da01ad828d806b6181201ad8038806b612ea01ad80b3806b616f601ad82c0806b60afa01ad82bc806b6035201ad83bf806b6130a01ad8063806b608ce01ad85cd806b60d9e01ad8055806b60d6201ad8355806b602160c2e80d4c146c0353031d00d4c0c6c03530af500d4c25ec0e1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4a500a6c1584029b026f00a6c094c029b0a0500a6c09b4029b04fd00a6c0b9c029b054500a6c1c7c029b014d00b0c02d402c30bf500b0c02fc02c3019700b0c25f402c3065101ee4053605e6014d82a080536050e0700807cc164c01f3065b007cc08d401f30837007cc146c01f30035007cc009c01f30c81007cc023c01f30599007cc146401f302b3007cc013c01f30a39007cc10dc01f304ab007cc12c401f3052b007cc14b401f30a3b007cc151c01f30845007cc1f0c01f30ae9007cc29dc01f300d5007cc0a3401f300ab007cc298401f3072b007cc026401f3015f007cc0c9c01f300b9007cc065c0ca1008f80278023e006a008f82c98023e0cb6008f819a8023e004e008f823a8023e08e2) (ReplayFast.packedGroup 2 0x586095201618253805860956016184378058611260161806380586030a016180cb80586130e01618328805860ee60161836780586125e016181f18058608b60161830f8058608be05f880a6c12b4029b0b6f00a6c0a34029b051b00a6c1464029b02b300a6c009c029b04a900a6c11ac029b046900a6c129c029b))))
def a9 : List (Nat × Nat) := [(39,0x3fc1f80ba05b824c0c2041), (71,0x3fc1f80c105d02dc126041), (124,0x7f83f01ca0ba05b82bc126041), (151,0x1fe0f006082e015e0a80498180082031), (166,0x1fe0fc07303901c20cf06403141800b705782a012608003c81d80d004f02080f0070030), (176,0x2820fc078033012608003c81d80d406802280e0060029), (212,0x71425010007f83041780b705802a012608003c80e0060024)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b10047c19dc011f06cf0047c023c012f01b5004bc06cc012f067b004bc0354012f084f002b4023e004e008f83588023e0cee008f83678023e08ce008f82388023e006e008f811a8023e08ea008f82c98023e0cb6008f82458023e044e008f81938023e095a008f82a48023e16de008f86348023e05ee008f841b8023e0a36008f800d8023e0b36008f81598023e0b2e008f83608023e011e0097820c8025e157a009780ad8025e132a009782c08025e0012009782be8025e0056009782bc8025e0cf60097834b8025e0126009780e88025e136a06268047c12b4011f00370047c08d4011f05930047c196c011f048b0047c1524011f0b6f0047c0c74011f08370047c146c011f001b0047c166c011f02b30047c165c011f008f004bc1604012f057d004bc00ac012f0579004bc2784012f0093004bc026c012f086b004bc1a5c012f01d104da4023e004e008f83588023e0cee008f83678023e08ce008f82c98023e0cb6008f801b8023e046a008f841b8023e0a36008f82198023e08e2008f823a8023e0916008f81138023e064e008f86348023e05ee008f81808023e0036008f82cd8023e0b2e008f81978023e0d82008f82568023e0b0a008f82c48023e17fa008f83488023e0b3a008f80ab8023e0ee6008f80cc8023e009e008f848f8023e0bde008f806a8023e1066008f84278023e05e601668027c17d402c9003782c9800de0036003782cd800de0b2e0037801a800de0cb60037819a800de004e00378360800de095a00378255800de09520037823a800de08e200378253800de0c06003781dc800de10be003781e3800de078a00378076800de00e200378245800de045e00378634800de0b02003782ce800de0a9200378113800de05ee003782c2800de179e0037855e800de16de00378193800de0b120037850b800de063a00378310800de123e00378630800de035e003782fa800de03660037819f800de02ca00378512800de086a0356800dc00d400370593000dc196c00370335000dc28e400370027000dc1b040037058b000dc161c00370583000dc12b4003704ab000dc12a400370475000dc11c40037046f000dc129c0037004f000dc023c00370599000dc16540037001b001bc180c006f0523001bc217c006f03c7001bc0f14006f0851001bc171c006f03c1001bc1604006f059d001bc15e4006f00d5001bc0a34006f0585001bc2f3c006f0a8d001bc2af4006f03c3001bc1624006f07c1001bc2dc4006f0ab9001bc1884006f05f5001bc025c006f0301001bc294c006f0099001bc2924006f0a41001bc2a1c006f061d001bc146c006f0477001bc27ec006f00df001bc0e0c006f09ad001bc1234006f04a1001bc0d5c006f00ab001bc053c006f0227001bc0c9c006d009782188025e086e009784ce8025e030a009783008025e016a009781838025e0156009781798025e14560b82800dc164c0037008f000dc165400370599000dc013c00370a39000dc10dc00370035000dc196c00370027000dc12a4003704a7000dc12ac0037086f000dc12b400370235000dc20dc00370519000dc32040037051b000dc03e4003700e5000dc0fbc0037051d000dc0fb40037084f000dc16ec0037039d000dc0fac0037038d000dc162400370871000dc278c00370adb000dc1ac40037059d000dc02ac00370c47000dc161400370581000dc15f400370579000dc2ddc00370577000dc283c00370097000dc02e4003700c5000dc065c00370c39000dc11f40037048f000dc2f5400370361000dc1dac003708df000dc2dfc0037001b06324025e0af20097828d8025e095a0097804c8025e012e014d85aa805360cf6014d834b805360d46014d82af8053603da014d80fc82dba01cb00f90072c164c01cb065b0072c08d401cb08370072c146c01cb008f0072c166401cb02b30072c12b401cb04ab0072c035401cb028d0072c187401cb0b6f0072c0394029b030100a6c2bf4029b0a6d00a6c07e4029b01d103074039601f200e5825680396046a00e58255803960b2600e58047803960b3200e5815980396051a00e5830e8039616de00e5818e80396004e00e5806a803960a5200e5832d80396106e00e5828d80396006a00e58640803960a3200e582ca80396066600e5851c8039608ea00e582388039602c200e580a680396064e00e585e880396044e00e583958039605ee00e5823e8039608fe00e5824780396099200e582618039602da00e580638039601ca017384dd82bd202db051900b6c10dc02db06c100b6c162c02db058700b6c160c02db057f00b6c15ec02db046f00b6c11cc02db060100b6c02d402db00ab00b6c0bcc02db0a5100b6c150402db06cb00b6c0e5402db093900b6c0b9402db074f00b6c17cc02db057700b6c119c02db07ad00b6c0c4402db038900b6c229402db0c55057640396066600e5806380396030a00e580cb803960efe00e5838c80396084e00e5820b803960eea00e58072805b6148e016d82c0805b60afa016d82bc805b610d6016d834d805b60dd6016d8002805b60416069680b0c14a402c3059300b0c165402c30a3900b0c10dc02c304ab00b0c12a402c304a700b0c19dc02c303f700b0c0e4c02c303f300b0c1ac402c300ab00b0c188402c300b900b0c21c402c3018500b0c19e402c3015300b0c05cc02c3096700b0c17e402c30107044c4053601f2014d825680536046a014d8255805360b26014d8047805360b32014d815980536051a014d830e8053616de014d818e8053601aa014d832d80536106e014d828d805360666014d80a68058608ae0af480a6c03e4029b04ad00a6c08d4029b04ab00a6c164c029b008f00a6c1664029b02b300a6c0a34029b061d00a6c2dbc029b031d00a6c009c029b00d500a6c14a4029b065b00a6c20dc029b051b00a6c00d4029b0c8100a6c1464029b059500a6c28e4029b043700a6c0cd4029b033300a6c053402c304e700b0c058402db060100b6c02ac02db038900b6c0e3c02db039500b6c05a402db065100b6c066c12b1) (ReplayFast.packedGroup 3 0xf980a0803e601f2014d817480536158a014d861d805361636018e807cc12a401f304a7007cc12ac01f3086f007cc224c01f304ad007cc1b1401f30697007cc126c01f3009b007cc002401f30aef007cc1adc01f30b65007cc0bd401f30467007cc2bd4132900e5816e803960f2e00e5862681b1201bf04ab006fc129c01bf04a9006fc188401bf0589006fc161401bf0581006fc15f401bf0579006fc00f4185d009782558025e094e009782548025e0c42009782c48025e0b0a009782c08025e0afa009784378025e1126009782568025e06620097829d8025e0936009783628025e10d6009784ee8025e0126009782dd8025e0d6e009780da82d92011f05930047c006c011f059b0047c009c011f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f82558023e10de008f82568023e08ea008f82388023e0916008f86348023e0a92008f81138023e05ee008f85b78023e064e008f818e8023e011e009783108025e0b12009784388025e00ae009782c28025e0b02009782be8025e0af20097863a8025e0d06009783428025e012e00e58072803e60b7600f9801e803e6163e00f9806f803e60286) (ReplayFast.packedGroup 1 0x23e0b26008f832d8023e006e008f811a8023e106e008f828d8023e0036008f82cd8023e0a32008f82cb8023e066a008f851c8023e004e008f82548023e094e))))
def a10 : List (Nat × Nat) := [(13,0x1fe0fc05d02dc126041), (27,0x3fc1f80ba05b82b8126031), (39,0x1d58e066b032e871410007d03c81d80e2067032013c070026), (71,0x7f83f01c80c105d02dc126031), (111,0x38107142c00fc060824c100061028013c03e01d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8255800ae0952002b8253800ae05f2002b8038800ae0a32002b80158018611c20061801f8018617f6006180308024606ce0091833b8024607ee009181c98024607da009181be80246009200918206802460d620091821e80246188e00918012802460266009183108024600ae0091858f8024607e60091829882d3200c305930030c0cd400c300270030c00ac00c3001b0030c08bc00c302f90030c01c400c3003f0030c2fec00c3048b0030c238400c3059b0030c146400c305970030c28e400c300610048c0e54012303ef0048c0da4012306b70048c0dfc01230c470048c184c012301bf0048c04240123040d0048c26240123043b0048c00940123018f05a6401860866006182c980186066a006180138018600560061800d80186045e0061817c8018600e20061801f8018617f6006182458018611c2006182cd8018603a200618107801860a32006182388018608ea0061832d80186044e006181938018618d20061817b80186006e006182cb8018608ce006180308024606620091816d802460122009381c78024e123e009381f48024e06c6009386238024e0c260093858f8024e024207ba8048c0cc4012304670048c10cc0123015f0048c1944012309850048c066c012301910048c0bd4012304170048c1e8c012307190048c2bbc012301690048c0b8c0123049b0048c08e4012303ad0048c1c140123025703814018608ce0061821980186045e006182c98018605f20061803880186007e006182cd801860566006181078018603a20061830780186091600618470801860a32006182388018608ea0061832d80186044e006181938018618d20061817b801860b2e006180138018609ea006182368018604860061841980186093600618179801860dba0061818e801860992006185888018602a2006181898018600be006184ba8018615ea0061832880186130a006180cc80186082e006185c7801860766006181b78018607620061859980186158e0be8802fc06d400bf01b301f4400fe05ba09dc8015c164c0057001b0015c166c005702f90015c01c4005705190015c11c40057022f0015c11d40057065b0015c122c005702270015c0c9c00570c690015c0bdc005705490015c00dc005705970015c009c005706c10015c12b4005704ab0015c12a4005704a70015c00fc005704b10015c0c740057002b002fc0d3400bf034f002fc0d2c00bf0697002fc10cc00bf0467002fc167400bf0579002fc15f400bf0581002fc161400bf0abd002fc162400bf0621002fc1a4400bf06b1002fc18c400bf005f0030c0cf400c304170030c25fc00c309850030c049400c301b30030c213c00c300d5033d400ae004e002b82c9800ae0036002b82cb800ae0cb6002b8634800ae045e002b8245800ae0a92002b8238800ae08ea002b8113800ae0b36002b817c800ae00e2002b828c800ae007e002b818e800ae0962002b8193800ae05ee002b819a800ae0d82002b8256800ae0956002b8254800ae094e002b8015801860b02006182c280186157a006182c4801860c42006185fe801860d2200618358801860b3a0061833b801860d9e00618219801860c620061802f8018609fe0061857780186093a006180308024601aa0091848f802460366009182fa8059200c305850030c162400c3084f0030c2aa400c301b50030c059c00c3019903284017e004e005f82558017e094e005f82548017e0b0a005f82c48017e0c42005f83588017e0cee005f82568017e17fa005f82ce8017e0d82005f855e8017e08e2005f81178017e08ea005f832d8017e0916005f81138017e064e005f86348017e05ee005f82cb8017e065e005f83cb8017e0936005f81048017e109e005f86358017e036a005f8027817ba005700270015c164c0057001b0015c165c0057065b0015c31a40057022f0015c122c005705490015c11c4005704750015c089c0057059b0015c0be4005700710015c14640057003f0015c0c74005704b10015c0acc005703270015c0bdc005700370015c00d4005703350015c28e4005704ad0015c15f40057002b002fc15e400bf0c75002fc1a0c00bf0685002fc005400bf0025002fc00e400bf005f0030c228400c3086b0030c1e5c00c3049b0030c26d400c301f90030c311c00c30c6b0030c2bbc00c302650030c0cc400c302c50030c0bd400c3073b0030c2de400c3008f0030c10cc00c309750030c2bd400c309850030c1dfc00c304290030c119c00c300610048c0fbc0123079b01f14023e07ee008f81f68023e07c2008f809982f8a00bf0417002fc003400bf005f0047c0fdc011f03f30047c05ac011f010d0047c25bc011f006b03ab4017e001a005f820b8017e05f2005f81998017e0866005f84cb8017e05c6005f80028017e000e005f834d8017e17de005f82928017e09ce005f862e8017e0eae005f802f8023e1376008f857a81dfa007f02f9001fc0bdc007f048b001fc0cd4007f06c1001fc12b4007f0b6f001fc2ec4007f052b001fc14b4007f0bcf001fc2114007f065d001fc126c007f049d001fc13f4007f0a77001fc1604007f0015001fc29c4007f054b001fc10cc007f057d001fc29d4007f0579001fc00fc011f00050047c265c0d09003782c9800de0036003782cd800de0cb60037819a800de004e00378360800de08da00378180800de006e008f811a8023e106e008f81598023e0a36008f8047802460962009185e7802460c820091825d802460b02009182458024615de009182be8024609360091836e8024610d600918307802460122009380e881972011f05930047c196c011f00370047c08d4011f08370047c146c011f001b0047c166c011f02b30047c0c04011f00270047c12b4011f04ab0047c12a4011f046d0047c11ac011f04690047c129c011f008f0049c0f44012708630049c190c012704d70049c161401270c3d0049c1624012700d50049c0a34012706210049c27840127061d0049c024c012f009b004bc2dbc012f03a9004bc0d04012f01f9004bc07440c1d) (ReplayFast.packedGroup 4 0x6e004e001b83608006e0b16001b82c38006e095a001b82558006e0952001b82368006e08d6001b82348006e094e001b82c98006e1472001b832d8006e006a001b800d800ae0b2e002b82cd800ae006e002b80158018607a200618431801860b7e0061832180186079e006183208018609ae006181dc8018608ce006182c2801861406006182be801860b3a0061811a80186106e006182c4801860af20061861e801860a36006183108018618ea006183428018601aa006182198018613c2006182fa801860fd2006180af801861576006180cd80186035600618598801860f3e092a8015c00dc005705930015c006c0057059b0015c165c005700350015c196c005703350015c009c005706c10015c162c005705870015c160c005704ad0015c12ac005704a90015c11d4005704710015c129c0057048b0015c08bc00570c690015c089c005702f70015c0c9c0057002b0030c146c00c308370030c180c00c3085f0030c0f1c00c303c50030c171c00c300ed0030c160400c304670030c167400c305790030c0e9c00c305850030c2f3c00c30abd0030c31d400c306850030c162400c30a170030c17f400c306210030c247c00c30ac10030c0c7400c3087b0030c06cc00c305f10030c230400c301ab0030c25ac00c30b3d044d400ae045e002b8245800ae0b26002b800d800ae0b36002b82cb800ae066a002b851c800ae004e))
def a11 : List (Nat × Nat) := [(13,0xff07e02e816e093), (31,0x3fc1c20c105f02bc122040), (47,0x1e00e004982040fa079), (71,0xfc07c038019809304001e00bc030010007402200e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89a802ec110400bb0647002ec10c400bb069d002ec165400bb04ad002ec12ac00bb04a9002ec129c00bb057d002ec217c00bb0a67002ec15e400bb086b002ec1a1400bb005d0049c188401270bfd0049c246c0127059d0049c2ddc012705770049c02440127050f0049c0324012700cb0049c253c012709430049c2ea401270ac303b3402460d0a009186208024600960696802ec15f400bb0579002ec1a1400bb085f002ec110400bb0647002ec10c400bb069d002ec166400bb005d0048c0bb4012300610048c02d4012300b90048c012c175500618233801860192006180cb8018600b2006184098226200bb0685002ec110400bb0467002ec191c00bb0431002ec1a7400bb069b002ec2e4c00bb040d002ec143c00bb0b37002ec065c00bb0813044c400de006a00378220800de0c8e0037800d800de04620037834e800de0cb600378329800de005600378256800de0b32003785b8800de066a0037823a800de08e200378234800de094e00378239800de065600378160800de16de0037818c800de05760037836a800de17a20037840b800de08fa00378247800de05ee0037825e800de0a3600378636800de17ba0037817d800de05fa0037801b801760c36005d83fb8017605b2005d802e801860b02006184ef801860afa0061859c801860af20061834d8018600c2009180488024e05e60093851e82e4a012304410048c10c4012303330048c143c01230bed0048c069c01230a7f044c401860c8e00618218801860d3a006182ca801860b320061819980186095a0061825580186095200618253801860c42006185fe80186109e0061848d801860b3a006180308024616ee00918287802460aee00918063802460196009184dd802461372009185d48024615860766802ec110400bb0467002ec191c00bb0431002ec1a7400bb0595002ec166400bb06c1002ec12b400bb0585002ec280c00bb0589002ec213c00bb0a37002ec283400bb0061002ec021400bb0167002ec022400bb0357002ec050400bb0a57002ec279c00bb0121002ec2f2c00bb07eb002ec0174119100618360801860b16006182c3801860b06006182bf801860af6006181798018617aa0061828482c5a006f047d001bc2f74006f02fd001bc31b4006f02fb001bc1104006f0467001bc191c006f0431001bc1a74006f0595001bc2974006f00370030c240c00c3015f0030c0184012305850048c1624012306910048c05c40123016302f34018608ce00618239801860b02006184ef801860afa006180bb801860af2006182f3801860d36006180b48018602c6006183488018611320061808382392006f0647001bc10c4006f069d001bc1654006f0599001bc12a4006f04a7001bc12ac006f086f001bc0f0c006f067b001bc20ec006f091f001bc15dc006f0589001bc21c4006f09e3001bc2b0c006f0585001bc16b4006f0581001bc17b4006f0767001bc244c006f00cb001bc2e44006f00b5001bc0bcc14550035800d800d6046200358013800d6095a00358236800d608d600358234800d607a20035826b800d60d7a003582cc800d60c82003585b8800d6006a00378198800de036a003781e5800de051a003780a8800de0df600378160800de05760b6e801ac006c006b0231001ac009c006b046d001ac11ac006b0469001ac135c006b06bd001ac196c006b0653001ac1904006b002b001ac0f44006b06c1001ac162c006b0587001ac16fc006b057d001ac15e4006b0c75001ac1a14006b0443001ac12ac006b04a7001ac12a4006b0863001ac1614006b0589001ac1884006b06b1001ac12b4006b0599001ac2dc4006b0a03001ac1654006b0335001ac11c4006b0035001bc19ec006f061b001bc00dc00c304f70030c11f400c3048f0030c2a4c00c30bdd0030c0d6400c302c10030c2dbc00c302bb0030c2f4400c304bd0030c1fdc00c302d90030c0f2c00c30a370030c283401a500378013800de08da00378235800de08d20037826b800de0d7a003782cc800de0c8200378253800de066a0037830d800de0c8600378256800de079e003782ce800de0b2a00378255800de095200378431800de0b0a003782c4800de0c4200378118800de0cb600378329800de0056003781dc800de0bc200378360800de151a003781cd800de0b16003782c3800de0b7e003782be800de0af2003785bb800de0aee00378561800de18ea00378342800de0886003785b8800de14060037823a800de08e200378239800de091a00378583800de044e0037817b800de0bfa0037831e800de058200378542800de05f600378426800de0c560037816c800de0592003781e5800de186a0037851b800de141a003783b4800de01a6003780a4800de06b200378612800de05e607f0801ac006c006b0231001ac009c006b046d001ac11ac006b0469001ac135c006b06bd001ac196c006b0653001ac1904006b002b001ac0ee4006b03d1001ac1b04006b058b001ac161c006b05bf001ac15f4006b0579001ac31d4006b0685001ac110c006b04ab001ac129c006b04a9001ac218c006b0585001ac1624006b0621001ac190c006b0595001ac12b4006b03cf001ac1674006b0475001ac11c4006b0473001ac0c8c006b0ab9001ac17d4006b0035001bc146c006f048d001bc2c1c006f0549001bc089c006f02f7001bc17f4006f09ad001bc0c9c006f063d001bc0b04006f014f001bc0594006f07f9001bc0ea4006f0a85001bc107c006f0ac1001bc0bec12190035835e800d60c8600358256800d6079e003582ce800d6095600358253800d6095200358431800d60b0a003582c4800d60c42003582ca800d60bea00358360800d61572003581dc800d60b16003582c3800d60b7e003582be800d60af20035863a800d60d0a00358221800d60cb600358199800d605f20035827b800d6156600358043800d608fa00358247800d6035600358549800d606b200358195800d611ca0035853f8226a005704ad0015c11c400570b0d0015c2dbc005702bb0015c07b417a1) (ReplayFast.packedGroup 3 0x378218800de003600378118800de0d3a0037832d800de0ca600378015800de095a003782cc800de16e2003782ca800de066a00378013800de0d8200378255800de09520037823a800de08e200378236800de08d200378253800de08e600378233800de08820037801b8013e1526004f85428013e08fa004f824b8013e092a004f817d8013e109a004f85838013e044e004f84d78013e0a4e004f817b8013e064e004f818e8013e00ba004f82c08013e0b0a004f855e8013e1406004f82c48013e0d22004f83108013e17fa004f83588013e0b3a004f80278024e0cf60093830d8024e0c560093816c8024e109e009380808024e141a0093851b8024e010a009383dd8024e074e0093808e8024e173e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f8027801761526005d86368017617ba005d81608017605f6005d84fd8017616de005d859c801760576005d83b38017605ee0bd08027c08c4009f069d0027c196c009f06530027c00ac009f04ad0027c11cc009f047d0027c1254009f0b070027c1524009f0a670027c0bdc009f0b6f0027c1d9c009f02c10027c0bec15090037801a800de0c8e) (ReplayFast.packedGroup 1 0x13e0462004f834e8013e0cb6004f83298013e0056004f82568013e08ea004f82388013e08de))))
def a12 : List (Nat × Nat) := [(21,0x7f839017c0b7057824c074036), (26,0x1fe0fc06002dc126040), (27,0x7f83f01c80c005b824c0fa079), (39,0x31a04b81fe0f407202ec16e093037010405e00e), (48,0x357071428208003e81e40ec03801800b405401d), (72,0xba00a904e024c082021)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73817981b4200bb001b002ec00ac00bb0493002ec00dc00bb004f002ec188c00bb04ab002ec129c00bb04a9002ec009c00bb06bd002ec19dc00bb06b1002ec188400bb0589002ec161400bb0581002ec15f400bb0579002ec1b1c00bb037d002ec0fdc00bb063f002ec164400bb058f002ec11bc00bb07c1002ec139400bb048b002ec08c400bb086f002ec199400bb02bb002ec12fc00bb0687002ec1ebc00bb01ed002ec20c400bb072b002ec14cc00bb02db002ec217c00bb05bb002ec0c4c00bb01fd002ec0fcc00bb00ad002ec04cc00bb0929002ec0bcc00bb06d1002ec1a6c00bb06b3002ec076c00bb0115002ec1a0c00bb04e1002ec009400bb0013002ec05140ed5004f82558013e094e004f82548013e004e004f801b8013e0d7a004f833b8013e0d62004f83108013e0b12004f82c28013e0b02004f82c88013e07ee004f821e8013e0d8e004f81be8013e0c7e004f82c78013e0056004f82378013e0036004f83e08013e09ca004f82458013e10de004f82568013e0656004f81608013e16de004f818c8013e0cca004f83438013e05ee004f80f68013e0a36004f82998013e10be004f82158013e0fda004f80568013e07e6004f80438013e1206004f833c8013e0cae004f846e8013e00ce004f80b18013e0bc6004f80d28013e1212004f80128013e0a060392801bc006c006f002b001bc124c006f048b001bc08c4006f04ad001bc11d4006f0471001bc194c006f06d5001bc2a4c006f02c105b7400d6003600358015800d6092600358245800d6046200358256800d608ea00358238800d60d3a00358279800d609a60035856c800d60daa00358549800d605820b6e8015c006c005702310015c009c005706c10015c00d40057069d0015c0cd4005705990015c00ac006f0bcf001bc1604006f057d001bc15e4006f00370027c0bcc009f0a2b0027c1a0c009f003b0027c0104009f06850027c1a6c009f04970027c123c0aa100378360800de0d3a003785e7800de0b02003782be800de0af200378295800de0a5a0037853b800de0862003782a3800de088200378233800de15d20037819a800de09760037832d800de08ea00378238800de006e004f834d8013e091e004f81138013e15de004f81938013e092e004f824a8013e0d0a004f80278017607a6005d840980176032e005d805a8017614ce005d841b82d52009f057d0027c21ac009f04310027c1104009f04670027c1a74009f04ad0027c05bc009f00110027c2cdc009f0b3d0027c1094009f01a70027c068c009f077b0027c02d4009f02fb0027c299c009f0c7d0027c2f2416a900378360800de0d3a003785e7800de0b02003782be800de086200378220800de08ce00378296800de0a5600378329800de0cb600378199800de006e004f841b8013e1096004f828d8013e16aa004f84358013e016a004f85f68013e0192004f80d38013e07a6004f843c8273a006f06c1001bc1a74006f0bcf001bc1604006f057d001bc10c4006f0441001bc14b4006f052b001bc194c006f0335001bc0ccc006f085f001bc143c006f0197001bc069c006f00370027c2a4c009f05510027c0cac009f048d0027c29fc009f051b0027c2ce4009f0bed01e9400de0af200378218800de08ce0037834e800de0cb60037823a800de08e20037823e800de092e0037824a800de044e00378342800de10d600378193800de081a00378409800de166e03d28015c00d40057069d0015c16540057001b0015c194c0057065b0015c0ccc005702310015c009c005704a90015c129c005704ab0015c21bc005704ad0015c11d4005704710015c11b40057046b0015c11a4005704730015c1f040057002b001bc00dc009f03a10027c19dc009f03f70027c180c009f03ff0027c1ac4009f06210027c1624009f08710027c278c009f05850027c16b4009f05810027c17b4009f057d0027c15e4009f0b770027c15dc009f0ac30027c013c00bb0075002ec01cc00bb007d002ec017400f7047d003dc125c00f70495003dc2c1c00f70549003dc089c00f709af003dc1a1400f703b5003dc299c00f702f7003dc2dbc00f705b1003dc0c9c00f70091003dc0b0400f70a85003dc0bec00f70059003dc0f8400f70899003dc139c00f700db003dc220c00f7080f003dc0d3400f700e7003dc038c00f70a65003dc1f6c06cd005d800d80176006a005d825380176004e005d83e0801760956005d8254801760462005d834e801760cb6005d8329801760056005d801b801760c06005d833b801760d62005d8310801760b12005d82c2801760b02005d82ca8017610de005d8438801760b5a005d82f68017613c6005d81d0801760afa005d82bc8017616ee005d82bb801761586005d80278017600f6005d8065801760b32005d82568017608ea005d8237801761526005d85ee801760582005d84fd8017616de005d828d8017609ee005d815d80176085a005d82478017606ce005d80498017600ba009781988025e0a6e051c8049c0bcc012700410049c28ac07250037800d800de04620037801a800de0d3a0037832d800de0ca600378015800de094e00378013800de0f82003782ca800de0b3200378254800de095600378437800de09ea00378218800de0c8e0037801b8024e1266009383678024e0746009383588024e0c42009382c48024e10e2009384f18024e0b0a009382d68024e0b02009382f68024e0afa009382bc8024e16ee009382bb8024e1586009380278024e01960093803d8024e00ba009381798024e0aaa0093801d8024e0086009383428024e069e0093824b8024e0fa20bdc802ec15f400bb0579002ec08c400bb069d002ec196c00bb0653002ec00ac00bb0599002ec12b400bb0475002ec11c400bb046f002ec143c00bb0305002ec108c00bb043f002ec2a4c00bb0bdd002ec1a1400bb02c1002ec27ec00bb0b6f002ec146c00bb04f7002ec2ce400bb02bb002ec123c00bb0517002ec2f4400bb069b002ec2e4400bb02f7002ec314400bb0779002ec00140d2d) (ReplayFast.packedGroup 3 0x4f82be8013e0af2004f83688013e0d36004f80ed8013e0d06004f80578013e10de004f80f28013e0b76004f842f8013e0a4e004f80098013e0fda004f81f98013e011a004f808a8013e0cae09c2801bc00d4006f001b001bc00ac006f0493001bc08c4006f0027001bc12b4006f04ab001bc12a4006f046f001bc129c006f07c1001bc1394006f00370027c1af4009f06c70027c19dc009f037d0027c1ac4009f06210027c1624009f05850027c1604009f004f002ec188c00bb005d003ac2dbc00eb065f003ac198c00eb01fb003ac0ed400eb085f003ac01cc00eb08a9003ac251c00eb0393003ac140c00eb0671003ac076c00eb0aab003ac1b4406cd0073835e801ce144a0073840c801ce06ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f83108013e0b12004f82c28013e0b02004f82be8013e0af2004f83688013e0d36004f842f8013e0d8e004f81be8013e03b6004f8027801d60d06007584e8801d6128e03b4802ec122c00bb01e9002ec08340de9004f82c88013e0b1e004f82558013e094e004f82548013e0d7a004f833b8013e0d62004f83108013e0b12004f82c28013e0b02) (ReplayFast.packedGroup 0 0x4f82558013e094e004f82548013e0d7a004f833b8013e0d62))))
def a13 : List (Nat × Nat) := [(21,0xff07e030016e093), (26,0xff07e02dc126041), (27,0xff07e039016e093), (39,0x7101fe0f807603a81d00c105c02b81520a10498190040011), (46,0x1d00c105b82bc1520a4), (57,0x1c407c030417c0bb054824c122040), (73,0x7c033c17c09303c0104042019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bf0004c2d64001309b70004c296c1321000380058000e1816000380128000e0876000382558000e094e000382548000e0c42000382c48000e0b0a000382c08000e0916000380138000e08e2000382378000e0a96000383838000e0612000381878000e00060009832d8002615b60009844c8002614260009843380026001e000980988002610be000984ec800260162099e8001c002c00070c0b0001c127c000702d10001c08bc0007058f0001c164c0007063f0001c1a94000700af0001c0afc0007055b0001c18a40007031300a840006022a000181718000607420001825580006094e00018254800060cee00018358800060c42000182c4800060b0a000182c0800060afa000182bc8000616ee000182bb8000608e2000182368000608d6000182378000608d20001800180006001200018000800d6000a00358003800d60b460035834d800d618de00358383800d606fa00358187800d6087600358366800d6132200358478800d6081e00358016800d6027e00358433800d612d2003584ec800d60262003583c3800d61132063e800dc0bc400370315000dc12ac003704a7000dc12a400370027000dc19dc003706b1000dc188400370589000dc161400370581000dc15f400370579000dc122c0037000b000dc00ac0037051b000dc00140037001b001ac1a6c006b0c6f0342400ae0016002b824f800ae05a2002b8117800ae0916002b8255800ae0952002b834a800ae043e002b829a800ae129a002b83f1800ae1522002b8279800ae066a002b850b8176a00370c0b000dc00940037043b000dc0e84003704ab000dc129c003704a9000dc19dc003706b1000dc188400370589000dc161400370581000dc15f400370579000dc2ddc00370577000dc11b40037046b000dc11a400370003000dc002400370001000dc001c003706cd000dc168c0037001b0015c00b40057006b0015c25a4005707530015c04c4005704250015c2264005708db0015c1fb40769001b86058006e004a001b82558006e094e001b82548006e0cee001b83588006e0c42001b82c48006e0b0a001b82c08006e05a2001b83ab8006e16a6001b80858006e07c2001b844c8006e07ce001b84918006e1092001b82c78006e0d3e001b83f68006e1146001b80578006e10be001b81da8006e12e606388005c009c001704a90005c129c001704ab0005c21bc001708930005c12b4001704710005c11bc0017001b0005c08c40017002b0005c122c001704930005c00dc001705510005c153c001703350005c163c001705910005c1af4001706c70005c0e84001706770005c0fdc0017037d0005c1ac4001706210005c1624001705850005c16040017057d0005c15e400170b770005c15dc0017004f0005c146c0017003d0005c1b440017069b0005c0124001701e50005c1acc001701db0005c078c001705bb0005c1a0c001701330005c02bc001700750005c002c006b02e3001ac000c006b0009001ac0004006b0707001ac289c006b06cd001ac0c3c006b0757001ac2d4c006b08f1001ac2ed4006b030d001ac0f84006b0b65001ac0f9c006b02a7001ac0b6c006b02ad03864002e0056000b82458002e0036000b82498002e006e000b82a88002e066a000b82c78002e0b22000b835e8002e004e000b83638002e06fa000b81d08002e0956000b82538002e0952000b833b8002e0d62000b83108002e0b12000b82c28002e0b02000b82be8002e0af2000b85bb8002e0aee000b81188002e007a000b83688002e0d36000b80248002e0d66000b80ed8002e0d06000b81fb8002e10de000b80f28002e0b76000b80998002e00ea000b82ee8002e009e000b828d8002e006a000b80368002e12ca000b81f98002e0136000b808a8002e0eb6000b85cb8002e00160a26803ac009400eb00af003ac00b400eb0031003ac25a400eb067d0366401b60926006d82a8801b6066a006d82c8801b60d7a006d8363801b606fa006d8255801b6094e006d8254801b60cee006d8358801b60c42006d82c4801b60b0a006d82c0801b60afa006d82bc801b6007a006d8368801b60d36006d8024801b603b6006d8341801b6004a006d82c7801b6015e006d8437801b603ca006d82dd801b60266006d80f1801b60d66006d828d801b60856006d821e801b60836006d831f801b6095e006d823a801b608de006d8239801b6047a006d82b3801b60aea006d82b9801b60ae2006d82e6801b60ade006d82b6801b60ba2006d82e7801b60ad6006d803a801b600da007b842f801ee09e2007b8500801ee128e007b8009801ee0b92007b81da801ee0b66007b82e1801ee08f6007b82b4801ee0b7a007b82e0801ee084a05ca8036c0c0400db04ab0036c129c00db04a90036c19dc00db06b10036c188400db05890036c161400db05810036c0bfc00db02110036c228400db03f30036c003400db0b410036c05ac00db006d04e3401d6095600758253801d609520075833b801d60d6200758310801d60b12007582c2801d60b0200758173801d60d860075817f801d6042200758450801d607e600758006801d602d60075808a82242009b04fd02a5401260952004982538012613ee0049841a801260e3a0500801ec12ac007b04a7001ec12a4007b06bd001ec19dc007b06b1001ec1884007b0589001ec1614007b0581001ec15f4007b0579001ec1b1c007b037d001ec21bc007b0471001ec11bc007b02f3001ec24a4007b09f7001ec16ec007b003d0024c013400930049003ac0e4c00eb08a9003ac1a6c00eb04eb003ac074c0fad004f80158013e0916004f800d8013e0926004f801b8013e0aa2004f819a8013e0a9e004f818b8013e0962004f801a8013e0462004f80138013e08de004f823c8013e00e6004f82728013e1152004f825b8013e00ba004f8027801d605e6007584fb82aaa009f04ab0027c129c009f04a90027c1af4009f06770027c1ac4009f06210027c1624009f05850027c1604009f057d0027c15e4009f06d10027c1a6c009f004f003ac27dc0fe1) (ReplayFast.packedGroup 3 0x185bb800060aee00018005800061816000182458000610de0001800d8000607e60001808a8000600020003828d8000e000600098342800260d8e0009863a800260cb6000984388002613c60009856d8002601560009804e8002618d2000985098002610ce0009817b8002610be000984ec800260cae0c428001c009c0007048b0001c002c00070c0b0001c006c000703f30001c00040007051b0001c0454000702e30001c0bc4000703150001c0e84000704ab0001c129c000704a90001c19dc000706b10001c1884000705890001c1614000705810001c15f4000705790001c2ddc000705770001c0ba4000702d10001c08bc000702ef0001c10ec000700030004c0d9c001306fd0004c10340013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9856d800260156000985178002606ce000984338002600060009801880026179a000983ad800260eb20009807582262000709d90001c12ac000704a90001c21cc000708df0001c16ac0007001d02dc40006004e000181d0800060956000182538000609520001833b800060d6200018310800060b12000182c2800060b02000182be800060af2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x982538002609520009833b800260d6200098310800260b12000982c2800260b02000982be800260af200098174800260d8e0009863a8002618de00098199800260cb6) (ReplayFast.packedGroup 0 0x260956))))))
def a14 : List (Nat × Nat) := [(0,0x3fc1820b704981e00c202000f804401c009), (1,0x1c08d8611e049818407c03b010007c03200e), (4,0xf806082dc13a09303c018407602000f804401c008), (5,0x7f83f016e093), (21,0x7f83c41c00c105b82a413c093), (38,0x3e01900b80540264126090), (58,0xafc1110498170076037010007c03a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31d000dc196c00370333000dc0ba400370c0b000dc0b44003704a9000dc129c003704ab000dc21bc00370589000dc21c400370585000dc16040037057d000dc28bc00370579000dc0024003705bb000dc0fac0037059d000dc006c005b030b0016c133c005b002d001cc1a0c007300ab001cc00e4007b0337001ec3024007b0bf1001ec284c007b0625001ec17c4007b01c1001ec217c007b0185001ec17ec0bf100398000800e60d7a003984f1800e60b12003982c2800e60b02003982be800e60af2003981ce800e616ee003982bb800e60d0600398513800e6094e0039856d800e610ce0039832d800e618d20039817b800e6091600398005800e6093e0039819a800e60aa200398168800e6045e00398256800e6095600398254800e607ca003982ed800e6154600398596800e6175a00398190800e616f6003986218217a005b05890016c1614005b05810016c15f4005b05790016c002c005b02d10016c122c005b049f0016c0004005b06bd0016c0cd4005b05510016c12b4005b04750016c08bc005b04710016c1b54005b0b6f0016c0af4005b00090016c0e74005b0b770016c15dc005b03eb0016c1674005b04a90016c129c005b04ab0016c21bc005b05bb0016c0ba4005b065b0016c28bc005b09e30016c21c4005b00270016c00d4005b00370016c0f94005b0b050016c2cb4005b002d001cc076400730a09001cc0914007304eb001cc082415c9002d818e800b6095a002d8255800b6094e002d838a800b615aa002d836c800b602fa002d814e800b613c2002d82fa800b60be2002d80e081d8a00370589000dc161400370581000dc15f400370579000dc002c003702d1000dc122c0037049f000dc0004003706bd000dc0cd400370551000dc12b400370475000dc08bc00370471000dc1b5400370b6f000dc0af400370009000dc0e7400370b77000dc15dc0037031d000dc21c400370ad3000dc0ba40037065b000dc28bc003709e3000dc10c400370227000dc0c9c00370c69000dc0bdc00370c0b000dc009c0037086d000dc2264003702a3000dc195400370155000dc1b6400370325000dc096c0037028b000dc006c005b0b830016c00d4005b00370016c1a6c005b03e50016c048c005b0b050016c221c005b018b03bb4006e0afa001b82bc8006e0d0a001b82738006e073a001b85bb8006e0aee001b82548006e094e001b82558006e10de001b82dd8006e093e001b819a8006e0aa2001b81998006e095a001b81788006e0156001b85138006e004a001b800d800b6048a002d8511800b617be002d84f0800b6066e0c1e800dc15f400370579000dc1a14003702a3000dc0ba400370a2f000dc127c003706fd000dc08fc0037004d000dc318c00370c1d000dc284c0037086b000dc229c0037085f000dc25cc0ebd0009857c8002610da00098151827e20003000b0000c0b440003022f0000c122c000300270000c12a4000304a70000c12ac0003086f0000c12b4000304750000c11c4000306770000c1ac4000306210000c1624000305850000c16040003057d0000c15e4000300010004c16ec001306df0004c140c0013037d0004c1a0c001300390004c00240037069d000dc2be4003706d5000dc2a9c003703e1000dc2dbc003702a3000dc0af413f10009825580026094e0009825480026004e0009833b800260d62000983108002600160009816880026045e000982568002616b2000980f28002606ce0009836880026154e000982cd8002616e20009814682a420003000b0000c0004001302f30004c015416b10001818a8000609560001825380006095200018013800060cee00018358800060c42000182c4800060b0a000182c0800060afa000182bc8000605d2000180058000618160001824f8000605a200018117800060916000182378000608e600018000800260726000980048006e0036002d819a800b60cb6002d8553800b615b6002d8433800b6006a002d81b3800b6006e002d8434800b60b36002d8616800b60216002d8517800b6085e002d8011800b61452002d80ec800b607e6002d80e282a0a004703670011c12ac004704a70011c12a4004706770011c1ac4004706210011c1624004705850011c16040047057d0011c15e4004703a10011c0df40047043b0011c103400470ad50011c00b400470023001ec182c007b0899001ec003c111900378005800de05a200378117800de095a003785b8800de051e0a90801ac076c13e9001b82c98006e0d3a001b83688006e0fb2069a8004c0e84001304ab0004c129c001304a90004c19dc001306b10004c1884001305890004c1614001305810004c15f4001305790004c2ddc001305770004c11c4001304730004c0b9c001307950004c13ac001308690004c076c00130b050004c0d9c001309e3036840006004e000181d0800060956000182538000609520001833b800060d6200018310800060b12000182c2800060b02000182be800060af2000185bb800060aee0001800580006000200098513800260026000984f1800260d42085e8000c12ac000304a70000c12a4000300270000c19dc000306b10000c1884000305890000c1614000305810000c0ffc0003000b0000c302c0003022f0000c122c0003086f0000c000400130009000dc0df40037001b001ac2534006b0301001ac00d4006f002d001bc00c4006f0609001bc219c006f09d9001bc237c006f08ed001bc027c006f00b1001bc163c006f0c69001bc1524006f085f001bc2284006f0aa7001bc21c4006f0057001bc0bdc006f0837001bc0034006f05ad001bc0fcc006f051b001bc16c4006f015304c5400d6060200358254800d6094e00358255800d610de00358449800d6095a0035847a800d60eb2003585b2800d6001a0035810c80ed2003704ab000dc129c003704a9000dc188400370589000dc161400370581000dc0ba40037069d000dc13cc003700ab000dc28bc00370adb000dc219c003709d9000dc23b400370031000dc2a5c00370b53000dc044c1131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x398168800e6065a00398360800e608da00398235800e608d200398252800e615f6003981c4800e60b520039856f800e60156003982c2800e606ba003982c0800e6081a003982be800e6145e003982bc800e616ee003982bb800e610b20039800a800e60072003d8189800f61416003d85d6800f6088e003d806b800f60642003d85bd800f612c2003d842f800f600ee09da801cc02ac007308ed001cc2d5c007300c5001cc0c4400730625001cc1b640073029d033d400b60016002d8168800b6045e002d8256800b616e2002d814682a420037000b000dc122c0037049f000dc0004003706bd000dc0cd400370551000dc12b400370475000dc08bc00370471000dc1b5400370b6f000dc0af40037) (ReplayFast.packedGroup 2 0xe6091600398005800e6093e00398000800e60d7a0039819a800e60aa200398016800e615f200398281800e6095600398253800e6095200398310800e6123600398358800e6095a0039823a800e6045e00398238800e60daa003985b7800e6057a0039832d800e618d20039817b800e6066600398174800e61816))))
def a15 : List (Nat × Nat) := [(0,0x1fe0c105b824c0f0011), (4,0x6ae08003f41f40eb0708304126041), (13,0x6ae07f830416e0930300104040011), (17,0x7141f00b804e02601260780308140076038018008002200e), (22,0x3fc1c80e1067830416e093), (26,0x3e01c00c5060827c132093), (27,0x3fc1c80cf06082dc13e093), (28,0xd5e0ff07083301820b70498104040011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa19000dc07cc003701f5000dc07bc003707c7000dc12240037073b000dc0a8c003702c3000dc1294003706e5000dc1c240037074d000dc0c3c00370b03000dc1e1c003700b1000dc051400370149000dc23b4003709e501b74004e00020013835e8004e0cb6001386348004e05ee001382458004e00160013824f8004e066a001382a88004e0666001381748004e1816001381688004e045e001382568004e0956001382548004e086e001382188004e00360013818a8004e03860013802a8004e0096001381788004e015600138009801ae066e006b800a801ae0bb6006b8614801ae175a006b82c0801ae0642006b85bd801ae145e006b842f801ae017a006b806581e2a0027000b0009c302c0027004b0009c02ac002702f10009c006c002700550009c0004002701c30009c0c54002704310009c10dc002706bd0009c196c00270c690009c0bdc0027048b0009c127c002703350009c1544002702e90009c0b440027022f0009c009c002704ad0009c3024002708370009c00ac00270a410009c02f4002700bf0009c032c002700130035c2eb400d703210035c2dc400d703bf0035c30840f15001382188004e00aa001380558004e03860013821b8004e05d2001385208004e017a001380a58004e018a0013835e8004e17be001381788004e062a0013827a8004e0956001382548004e0626001382ed8004e182e00138009801ae009e006b808a801ae02220b8c8027c10c4009f01c30027c02f4009f014b0027c0c54009f06bd0027c0ccc009f0bb90027c1384009f0c710027c2abc009f0be70027c1604009f057d02bc4004e09ea001384768004e0026004f84968013e0f6203c28025c00040097001b0025c070c009703150025c10c40097000b0025c302c009704370025c122c0097049f0025c1af4009703350025c15440097065b0025c0ccc009702e90025c08bc009700270025c11c40097046d0025c11ac009704730025c012c009f006b0027c3024009f08370027c013c00db00350036c00dc00db035f0036c1d2400db01210036c103400db07110036c238c00db03130036c2d1c13ad004f80008013e0d7a004f832d8013e045e004f80358013e1812004f841b8013e0096004f800d8013e00aa004f80e18013e062a004f82188013e0016004f86058013e086e004f82458013e093e004f819a8013e0aa2004f81748013e05a2004f8027801b60716006d8015801b60706006d8548801b6182e006d81c7801b61482006d8054801b60626006d81c4801b6017a006d80a581ec200d7001b0035c0c5400d7048b0035c002c00d7049f0035c000400d706bd0035c0cd400d705510035c0ccc00d702d10035c08bc00d704ab0035c12a400d703370035c01ac00db004f0036c176c1521006b800d801ae0216006b8000801ae0d7a006b819a801ae0666006b819b801ae00aa006b80e1801ae0cb6006b8634801ae0916006b8005801ae093e006b82a8801ae05d2006b8168801ae045e006b8013801ae095a006b8236801ae08d6006b8028801ae0b02006b8517801ae00d6006d83a4801b616f6006d8102801b61522006d80ea827ba00d700270035c0c5400d706bd0035c0cd400d700350035c15f400d705790035c1a6c00d701210035c070c00d704310035c002c00d70c0b0035c10dc00d704710035c08bc00d704750035c122c00d7065b0035c089c00d703270035c127c00d702d10035c11cc00d704eb0035c1c4400d7023f0035c0c4c00d707870035c2ee400d707bb0035c051c00d70c110035c109c03510051819a8014606660051819b8014600aa0051818a801460d82005182c5801460b0e005182c18014609560051825480146094e005182c280146151a0051855e801461852005182c48014605ce0051858280146002e005183108014609d6005182bb8014612360051811f8014616ee005182bc80146184605c68025c006c0097048b0025c002c0097049f0025c0004009706bd0025c0cd4009705510025c009c009706c10025c012c00a300510035c00dc00d701d90035c1a1400d703770035c235400d705790035c309c00d7057d0035c2c1400d70a8d02c04014600960051811f80146004e0051824580146045e005180058014605a20051824f8014605d200518000801460d7a0051819a801460cb6005186348014600360051818a80146007a0051802a801460386005182a880146095a0051823a8014608e20051836a8014616de0051818e80146044e005181938014606660051825580146095200518253801461706005181c8801460af2005182ce801460afa005182c0801460b0a005182c4801460c420051802780146152200518189801460bb60051819b80146182e005185528014602420051835e801460666005182f880146022a0051863880146033207168027c1b04009f0b830027c15e4009f057d0027c1604009f0a8d0027c1b2c009f05770027c12b4009f0b7b0027c2dc4009f03830027c0e2c009f0ac306144012e0036004b818a8012e0002004b835e8012e0cb6004b86348012e0916004b80058012e093e004b819a8012e0aa2004b81998012e05d2004b81688012e045e004b83608012e0b16004b82c38012e0b06004b82bf8012e0af6004b82568012e0956004b82548012e048a004b85ef8012e066e004b80248012e09d6004b849a8012e0bb6004b85048012e175a004b810a813e2009302050572400f60d82003d82c5800f60b0e003d82c1800f60afe003d82bd800f61716003d8122800f613ea003d849c800f609d6003d810282b9200370001000dc1af400370335000dc002c00370027000dc006c007b02f3001ec010c007b0051001ec012c007b0039001ec27d406c100398360800e60b16003982c3800e60b06003982bf800e60af60039836f800e60a060934800dc002c0037048b000dc127c00370001000dc1af400370335000dc1544003704ad000dc11d40037022f000dc11c4003706d5000dc2dbc003702bd000dc0b440037001b001cc213c00730039001ec0a8c13f1) (ReplayFast.packedGroup 3 0x4b81088012e0406004b828d8012e0a66004b839d8012e0866004b84ba8012e15ea004b82448012e0546004b81618012e064a004b83728012e130a004b83b98012e0e9a004b820b8012e0316004b81b78012e16ba03ac800dc0004003706bd000dc004c00370597000dc00540037010b000dc166c0037000b000dc122c0037049f000dc0cd400370551000dc0b440037022f000dc12b400370b71000dc2a4400370267000dc097c00370263000dc0c4c0037002d000dc253400370301000dc2d64003702f3000dc11d400370471000dc1b5400370b6f000dc0af40037065b000dc31a4003702f7000dc302c00370653000dc0ba40037046d000dc11bc00370469000dc129c00370473000dc01c40037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b82a88006e05a2001b81178006e095a001b85b88006e1522001b81318006e04d2001b84a68006e0602001b85ac8006e05e6001b823a8006e08e2001b836a8006e16de001b815e8006e063a001b832d8006e044e001b81938006e18d2001b817b8006e05d2001b80138006e08da001b82378006e08d2001b82398006e0036004b841b8012e136a) (ReplayFast.packedGroup 1 0x1b80008006e0d7a001b80098006e0b2e001b800a8006e0b36001b80058006e0916001b824f8006e066a))))
def a16 : List (Nat × Nat) := [(9,0x1fe0c105b824c082011), (13,0x7f830416e093040018403e011), (28,0x3fc1fa0e1060824c03c01c), (30,0x2000f807003141820be05e02e014e0930480078038018), (36,0x2f81620a7050024c12008f), (39,0x10007c03301820be058024c0f206102f014008203e01e00c004001c), (40,0x65d0e283e01c80c105f027c126080030813c082011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x349003dc17c400f707b1003dc06640ee5006d8218801b608d2006d8253801b6094a006d81a1801b60546006d832a801b6023a006d836c801b6064a006d818882f0a005f022f0017c002c005f048b0017c27bc005f02f30017c2534005f001b0017c0c54005f049f0017c009c005f00010017c00b4005f03350017c1544005f04ad0017c11d4005f04710017c1b54005f0b6f0017c0af4005f065b0017c089c005f03270017c0ccc005f0c0b0017c0b44005f04a90017c129c005f01e30017c077c005f08c70017c1c84005f0c150017c01b4005f04e70017c0a8c005f06550017c1b64005f04870017c0c94005f03110017c0954005f025b0017c1bb4005f002f003dc070c00f70077003dc1e4400f70bc3003dc065c00f70199003dc0c4c00f70bad003dc14f400f70979003dc01ec00fb0b43003ec2dc40715007b821b801ee0156007b809b801ee17ae0b9a803bc047400ef012101ad400be094e002f833b800be0726002f81b3800be06fa002f81ed800be0d62002f84b0800be019e002f808f800be005e007780a1801de10ce007783ed801de13b2007780708137200db000b0036c253400db00010036c009c00db04a90036c006c00db03150036c129c00db022f0036c122c00db09ef0036c078c00db07210036c305400db02d10036c231c00db01df0036c302c00db04370036c0bcc00db049f0036c00b400db03350036c154400db04ad0036c11d400db04710036c1b5400db0b6f0036c0af400db065b0036c089c00db03270036c0ccc00db04ab0036c11b400db04690036c129400db066b0036c1b6400db07230036c0a7400db02a50036c130400db04c70036c121c00db03250036c1ba400db0a910036c0c4c00db05db0036c0cdc00db02750036c302400db0be50036c2f5c00db01c90036c304c00db09530036c02f400db0b450036c0c6c00db00c50036c065c00db02e70036c1dcc00db03930036c23b406f9001b80058006e0916001b824f8006e004e001b80008006e005a001b819a8006e0aa2001b82568006e08ea001b81178006e08e2001b836a8006e16de001b815e8006e063a001b832d8006e044e001b81938006e1816001b81688006e0952001b82538006e0956001b84378006e09ea001b800d801b613de006d84a6801b605e6006d821b801b600d6006d80ef801b603ce006d8463801b61802006d85c4801b607da006d8427801b60b76006d81f5801b606f2006d821a801b6081a006d8055801b610e2006d843d801b6004a006d8036801de07be00778335801de103a0077836c801de01860077814e801de054a007781f4801de14b2007780e0802f200db04350036c0cd400db030b0036c139c00db02a30036c195400db08990036c19b400db06d90036c0c9400db01550036c0c4400db07770036c063412c1006b81a3801ae17c2006b8151827e2005b092704544006e0002001b80058006e093e001b81688006e045e001b82458006e095a001b823a8006e08e2001b819a8006e0daa001b82a88006e16de001b815e8006e0026001b81a38006e005a001b82cd8006e17c2001b8151827e20027021d0009c083c00e10001800580006093e0001816880006045e0001824580006095200018253800060956000184378000609ea000182568000608ea000182388000600020013835e8004e066a0013832d8004e0daa001382a88004e18d2001381138004e16de0013817b8004e064e0013818e8004e057a001380098006e16b2001b84a68006e0b36001b82cb8006e05e6001b81808006e16e2001b801b8006e005a001b85488006e04c6001b800d801ae1712006b8427801ae0b76006b81f5801ae002a006b82c4801ae10e2006b8596801ae00ae006b843d801ae0b3a006b82c2801ae07d2006b82c0801ae0bea006b82f8801ae0afa006b82bc801ae18ea006b8342801ae007a006b83b2801ae063e006b836c801ae0e76006b838a801ae040608fa801ec05f4007b096b001ec2d741131001b80008006e0d7a001b80098006e0b2e001b82cd8006e0016001b82458006e093e001b819a8006e0aa2001b81688006e045e001b82568006e16e2001b85488006e04be001b80168006e006e001b84a68006e0602001b85ac8006e05e6001b823a8006e08e2001b836a8006e16de001b818e8006e0cb6001b81138006e064e001b86348006e05ee001b81748006e004e001b83608006e0216001b800d800f61706003d8365800f6108e003d82bc800f60aee003d82be800f60b02003d82c2800f6151a003d82c4800f6160a003d8348800f600d6003d80b3800f6027e003d80a3800f60332003d8556800f6162a003d801e801b60a36006d8176801b6179a006d80fa801b618be03868035c006c00d700010035c1af400d700130035c166c00d705970035c002c00d7048b0035c127c00d703350035c154400d702d10035c08bc00d704ad0035c2dc400d70a910035c09a400d7002d0035c00dc00d7094d0035c196c00d70c690035c0bdc00d704750035c11c400d706d50035c2dbc00d701bf0035c049400d706930035c012c00d7002b00384006e0002001b835e8006e0026001b82cb8006e0216001b82cd8006e0016001b82458006e093e001b819a8006e0aa2001b81688006e045e001b82568006e16e2001b85488006e04d2001b81898006e129a001b81808006e16b2001b81798006e08ea001b82388006e0daa001b85b78006e063a001b832d8006e18d2001b817b8006e1816001b82548006e094e001b82558006e10de001b800a8006e0036006b80df801ae024a006b8025801ae00e2006b817c801ae043e006b844a801ae0cf6006b841d801ae123e006b8058801ae0aee006b8438801ae13c6006b8621801ae02f6061e8025c0c040097031d0025c11c4009704750025c122c009706bd0025c196c009702270025c0c9c009703350025c15440097046f0025c0bfc009708370025c26d4009702110025c2254009705330025c0ecc0097091f0025c1224009704170025c21c4009703250025c2bd412fd) (ReplayFast.packedGroup 3 0x89b0015c1614005704370015c0c5400570c090015c2a94005708370015c00ac010f010f0043c29041771007d8000801f60d2e007d82bc801f60afa007d82c0801f60b0a007d82c4801f60d82007d8013801f60016007d8016801f61406007d800d801f60916007d824f801f6066a007d82a8801f605a2007d8117801f6095a007d8189801f6146e007d85d6801f616e20344803dc0cec00f704ab003dc129c00f704a9003dc1a5c00f70579003dc15f400f70581003dc161400f70589003dc188400f704ad003dc0d2c00f7059d003dc070c00f70431003dc0c5400f7031d003dc0cd400f706c1003dc01b400f70309003dc139c00f7089b003dc19ac00f706d9003dc1c8c00f7029d003dc0c9400f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d10015c127c005700270015c00b4005703350015c1544005704ad0015c11d4005704710015c1b5400570b6f0015c196c005702270015c0c9c005702bd0015c006c005702f30015c0d340057007d0015c01ec005701d90015c24ec005700ab0015c31bc005703390015c0484005706970015c15e40057057d0015c16040057006d0015c0c240057) (ReplayFast.packedGroup 1 0x57000b0015c253400570c0b0015c0004005706c10015c162c005705870015c160c0057057f0015c15ec0057002f0015c08bc0057048b0015c27bc0057))))
def a17 : List (Nat × Nat) := [(0,0xff06082dc126011), (9,0x7141fe0c105b82c4126091), (13,0xff06082dc126060), (21,0x1fe0c105b82c012604e), (22,0x7101fe0fd07c0304126010), (23,0x1fe0c105b82c0126091), (30,0x6ae0e285c40ec071033813c060026010007402200e), (37,0x1dc0eb06082f81780b705882bc12608e03c81c00b0026), (53,0x2000fd07d03ac1820930480180082010), (59,0x19009804981e40c2059), (61,0x1c508003f41f40eb07202f013809304801e40ec06102f0104040010), (62,0x1fe0c105b824c12005f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1002bc247c00af021b05af400c606020031818a800c6000200318005800c6065e00318364800c60b2a00318196800c6061e00318092800c60242003182ac800c600ee00318015800c606b20031830a800c609ce00318183800c6046e00318218800c609da00318365800c606ba003180a5800c600420aa08016c0c04005b00010016c002c005b032f0016c1b24005b05950016c11bc005b002d0018c0c1c006302350018c08dc006302310018c28e400630031002bc049400af0121002bc015c00db04310036c10dc00db00890036c160400db057d0036c15e400db06970036c1a0c00db069b0036c123c1889005780928015e062a005780008015e0016005781978015e0d92005782ca8015e004e005784318015e0682005781dc8015e070a0057854e8015e02ce0057800b8015e00ae006d80a2801b610ee06ae8018c002c0063032f0018c0004006306c90018c1654006300490018c0c54006305990018c196c006300270018c1b040063058b0018c161c0063002f0018c218c006305bf0018c0d04006303b90018c0e14006305850018c15f4006300170018c314c006305790018c0b34006302330018c31d4006305a90018c0dcc0063013105da400b60016002d8197800b60002002d8364800b60b2a002d8024800b60602002d818a800b60b32002d819a800b6004e002d8360800b60b16002d82c3800b609ea002d8256800b608da002d8234800b6005a00318025800c6005e00318431800c60b7e003181cd800c6068200318320800c60b0a00318546800c61406003182be800c616e2003182c4800c60af200318619800c618ea003185bb800c6051e00318131800c604be003181b9800c60aee003181c2800c6144e00318556800c60062006d809f801b6147e006d851a801b609ba006d8058801b60662006d8317801b60622006d8098801b60772006d8498801b618b6006d8154801b60dce07348017c10c4005d004b851c8012e057e00368024c1b0400930a0d0024c042c009305810024c1a5c0093057d02bc400de14720037824c82a4a005f06470017c10dc005f07870017c052c0169002d8180800b60016002d8197800b60002002d8364800b60cb6002d8196800b6004e002d8256800b608ea002d8238800b608de002d8187800b60026002d8015800b6091e002d8383800b60daa002d8583800b603e6002d800d800b6009a002d829582dba005701210015c0494005703590015c1a6c005704310015c15e40057057d0015c1604005705850015c0224005705890015c0c140057043705fb4006e0242001b80928006e0002001b80058006e065e001b83648006e0b2a001b82cc8006e08de001b828d8006e0036002b82c0800ae10c6002b82be800ae0af2002b834d800ae091e002b84d7800ae0a32002b8341800ae161a002b80558311200370001000dc002c0037032f000dc1b2400370599000dc0ac4003702bd000dc0c740037011d000dc049400370595000dc196c003706c1000dc12b4003704ab000dc12a4003704a7000dc161400370abd000dc059c0037089b000dc162400370187000dc051c00370199000dc188400370bfd000dc1a440037059d000dc19340037091f000dc0b340037029d000dc1c9c003707cd000dc0c9c00370b07000dc0bdc1629001380908004e023a001380928004e061e001380058004e065e001380008004e0d92001382568004e08ea001382388004e08de001381a08004e0d2e0013832e8004e06860013819c8004e0862001382bc8004e091e001383838004e0afa0013836a8004e0396001382c08004e16de001384d78004e01120013821b82c320003000b0000c009c000306c10000c162c000304ad0000c11d4000304710000c11bc0003048b0000c08bc0003049f0000c302c000300010009c00b4002703350009c196c002706d50009c154400270c690009c089c00270b6f0009c0bdc002703270009c0c740027001b0009c00ac002703010009c2f7c002700130017c1a5c005f034d0017c01f4005f05790017c15f4005f05810017c1614005f0abd0017c2834005f05890017c1a44005f002f001bc2d64006f02f3001bc00dc0093030f0024c04940093011d0024c0484009301670024c1684009303390024c051c009301990024c1c1c00930b150024c072c0a3500378013800de001600378000800de005a00378015800de17be00378009800de0d820037834b800de0af2003782be800de0b0200378546800de0b16003782c3800de0b06003782bf800de0af600378245800de093e0037819a800de0aa200378117800de18160037832d800de18d20037800d800de00fa00378506800de005e003782cd800de006e0049849d80126107e0049816880126095a004985b8801261522004981348012616b20049817980126095600498253801260952004982c2801260b120049831080126157a004981a5801260b3a004981a68012606020049817b8012608ea00498238801260daa004985b7801260092004b80388012e067e004b810f8012e0162004b85d48012e0692004b83c58012e029204d88024c0c04009308370024c012c0093051b0024c06fc00930beb026c400be069a002f8180800be062a002f8360800be0b16002f82c3800be0b06002f82bf800be0af6002f821b800be047e002f84fa800be0092002f819c800be162e002f8275800be0242002f849d800be01560bb88015c006c0057000b0015c122c0057049f0015c009c005700010015c00b4005703350015c1544005704ad0015c11d40057022f0015c11c4005706d50015c2dbc005702bd0015c196c005702270015c0c9c00570c0b0015c0b44005706c10015c162c005705870015c160c0057057f0015c15ec005704a70015c27bc0057094d0015c0bcc0057002f0015c1a5c0057034d0015c15e4005701c30015c15f4005705810015c161400570a8d0015c280c005705890015c01f40057007b0015c31bc005701d90015c0ce40057093b0015c0484005700ab0015c00ac00db0ba10036c051411a5) (ReplayFast.packedGroup 3 0x118147800460d06001185078004601620011857b8004604660011800880f2200db062f054e4015e005a005780188015e06020057818a8015e0002005780058015e065e005783648015e0b2a005782cc8015e0c8e005782188015e00ae006d8025801b60ca6006d821b801b6005e006d805a801b60112006d8563801b601e6006d858f801b601e2006d8065801b60b02006d848f801b60436006d8109801b616be006d80548217a00af0431002bc000400af0647002bc00b400af0031002bc0c0400af0315002bc002c00af032f002bc1b2400af0595002bc166400af0307002bc08d400af0231002bc13b400af0a39002bc032c00af014b002bc00bc00af0167002bc2b1c00af00f3002bc2c7c00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11825580046094e001182548004610c6001182c2800460b1200118310800460b2a0011825680046079e001182ce8004617520011816680046073600118360800460b16001182c3800460b7e001182be800460af2001185bb800460aee0011863a8004606e6001182cc800460c82001185b880046151a0011832d80046004e00118025800461866) (ReplayFast.packedGroup 0 0x4600020011800580046065e00118364800460c86))))
def a18 : List (Nat × Nat) := [(0,0x7f830416e093), (8,0x7f83c417c0b7049817808003001780b4052020), (9,0x3fc17c0b704982400f206102c80c0040010), (13,0x7f83ac17c0b7054024c0f206102c80c0040011), (21,0xe283fc1800be04c024c0f80790308164060020), (22,0xff05b82c412609003c81840bc020), (23,0x30012607903081780b005002080ec060020), (24,0xff05b82c412609103c81840b2020), (27,0xfd07d02f812603a), (36,0x38a09304801840a204f), (37,0xff07e82f812603a), (43,0xff05b82c41260790308178082020), (54,0x3f41f00f00700300126040)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x301002bc29541491002b821b800ae0862002b8323800ae0112002b82c0800ae10be002b80548242a00370001000dc0c1c00370237000dc294c0037090b01c14005e0016001781978005e0002001783648005e0cb6001782478005e160e0017817b8005e0c8e001783718005e002e001b828d8006e135e001b852b8006e060e001b811b8006e12160382800bc11c4002f046f000bc123c002f0707000bc0b8c002f06e3000bc002c002f032f000bc0004002f06c9000bc196c002f0b07000bc0bdc002f02ed000bc191c002f0599000bc0cd4002f01f3000bc072c002f0031000bc021c002f0017000dc0c1c00370237000dc242c0705001782188005e0002001783238005e0016001781978005e0d920017832d8005e08ea001782388005e0096001781138005e086e001781938005e016a0017805f8005e032e001783ad8005e0e2e001781a48005e02ba03428009c00040027000b0009c0cbc002706c90009c1654002701350009c0c5400270c470009c1664002704710009c11bc0027030f0009c0474002701210009c1abc002705890009c16140027085d0009c16040027057d0009c15e400270b830009c1a6c002702370009c14640027048f0009c1c1c002701cb04d740046062a0011800080046001600118197800460d92001182ca800460b320011832d80046066a0011819680046004e001182568004608ea001182388004608de001180088004e005a001383238004e0862001380188004e00f60013803e8004e00da001381878004e023a001380908004e010e0013802b8004e0056001380258004e091e001383718004e0e0e0013821b8004e0daa001380098005e05c60017805a8005e16de0017805f8005e0036001783ad8005e106e001780e58005e002e03ba8043c294c010f0087004bc20dc012f051b004bc29b4012f0099004bc156406c5008785208021e0ab2008781ab8021e011603628036c01f400db006d0043c002c010f032f0043c0004010f06c90043c1654010f03350043c1664010f00110043c00c4010f007b0043c009c010f03150043c00b4010f04310043c191c010f065b0043c11d4010f04710043c1e1c010f0087004bc052c012f0a53004bc012c012f0437004bc143c012f00b7004bc02ac012f008d004bc146c012f048d004bc20dc012f0227004bc2904012f0383004bc0b241231008d804c8023614ba008d828c80e3a00fb000b003ec0cbc00fb0001003ec1b2400fb0595003ec0cd400fb0599003ec004400fb0031003ec01ec00fb0027003ec0c5400fb002d003ec10c400fb0647003ec196c00fb04a9003ec129c00fb0aa7003ec14ac00fb052d003ec298400fb071d003ec01c400fb014b003ec01f4011b00770046c021c011b0a530046c292c011b00990046c20dc0a35008780058021e065e008780008021e0d92008782ca8021e066a008782cc8021e0022008780188021e00f6008780138021e062a008780168021e00ae008780178012a00fb000b003ec0cbc00fb0001003ec1b2400fb0335003ec123c00fb06e3003ec154400fb0a6b003ec0c1401690071818a801c60f0e00718270801c6023a00718357801c6024e03d28036c002c00db032f0036c000400db06c90036c165400db03350036c166400db00110036c00c400db007b0036c009c00db03150036c00b400db04310036c191c00db04ad0036c2dc400db006d0038c294c00e30a910038c0a3c00e302690038c01f400e3014b0038c059c00e307870038c160400e300710043c15f40af1007d8005801f614a6007d8025801f6086e007d8000801f6065e007d8364801f60b32007d832d801f60a1e007d805b801f60156007d8349801f60706007d804c801f6106e051a803dc0c5400f70ac7003dc247c163d00718013801c6001600718000801c6062a00718016801c614a600718256801c6065e00718364801c60b32007185b8801c6066a00718018801c608ea00718238801c6061e00718090801c60d3600718247801c60dc60071836a801c614b600718520801c616de007180fc8183a00db04ad0036c000400db000b0036c0cbc00db06c90036c166400db0b710036c0cd400db00110036c00c400db00270036c0c5400db002d0036c10c400db06470036c0ccc00db04ab0036c12a400db04a70036c015c00db004b0036c2a4400db04370036c0a3c00db00b50036c022400db014b0036c160400db09bf0036c15f400db08670036c15e400db06830036c02ac00db00210036c320c00db07b90036c00bc00db091f0036c19ec00db01810036c046400db086d0036c1ac400db05b90036c049c0b55005780058015e065e005780008015e0d920057819a8015e0b32005780088015e0062005780138015e062a005780168015e0c8e005782ca8015e0956005782548015e094e005781838015e046a0057811b8015e0462005785e38015e0a2e0057851c8015e10ce005780628015e0296005780b38015e0b02005782be8015e10be005782bc8015e0d06005780108015e19060057800c8015e005e0057833d8015e10ee0057808c8015e0d62005782d5816e2006304690018c129c006302cd0018c0ab4006306490018c186c1441002d8197800b60d92002d82cc800b6066a002d8256800b608d2002d8253800b60c82002d8036800b616e2002d8166800b60c360a208008c0c54002300010008c002c0023032f0008c1b24002305950008c16640023065b0008c009c002306c10008c162c002305870008c13d4002304ad0008c12ac002304a90008c11c4002304a70008c0c040023002d0008c00c4002300570008c218c002305bf0008c0f3c0023039b0008c190c002306410008c161400230a8d0008c28340023057d0008c1674002305890008c15e4002306210008c31d400230b770008c0dcc002305770008c01b40023021b0008c084c002302210008c0b34002303a90008c217c0023051b0008c2ea4002304330008c004400e30ac30038c312c00e303070038c08dc00e304dd0038c1a0c00e301310038c08cc1261) (ReplayFast.packedGroup 3 0x411002bc26f400af057d002bc217c00af0b07002bc2f4400af0a37002bc15e400af00a9002bc244c00af048d002bc0c9c00af09e3002bc1a6c00af0081002bc1ef400af0067002bc019400af051b002bc1c5c00af0465002bc101c0bd1001b81808006e0062001b85438006e0706001b804580e3a002f0001000bc191c002f0011000bc004c002f000b000bc0cbc002f06c9000bc1664002f0595000bc03d4002f00f7000bc03f4002f0315000bc311c002f0313000bc196c002f0335000bc009c002f04ad000bc12a4002f04a7000bc123c002f0b07000bc0bdc002f0017000dc1c7400370251000dc14ac0037024f000dc2dc40037001b002bc012c00af09af002bc2eb400af02cd002bc00ac00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x170009c10c4002700010009c191c002700110009c004c0057000b0015c0cbc005706c90015c1664005705950015c03d4005700f70015c03f4005703150015c311c005703130015c196c005703350015c0ccc005704710015c0bac0057004b0015c10dc0057001b0015c02d4005700890015c00ac00af014b002bc065c00af0581002bc0bdc00af) (ReplayFast.packedGroup 0 0x27))))
def a19 : List (Nat × Nat) := [(8,0x3fc16e09303c81840bc020), (9,0xff05f02dc15c09303c8184082020), (13,0x3fc1fa0de067831417c0ae049810406201e), (22,0x7f83f41f00e006002c0126040), (24,0x3fc1fa0f10678314160093), (56,0x1abc2c00cc064024c10007903081780a0020), (61,0x38a0f004981840a204f), (67,0x78036016e09302080d8062018), (70,0x7f83c019e09302080c405201e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4382df8010e079e004383218010e0c82004385c08010e0772004381b98010e0b0a004385468010e1406004382be8010e0b3a004385b88010e004a004382c48010e0af2004383948010e0c42004385058010e06560043815e8010e0b5e0043851f8010e0b4e004380528010e00ce064a8015c08dc005700010015c002c0057032f0015c1b24005705990015c0cd4005704690015c129c005702f30015c010c005706410015c00ac00ab02cf002ac0a3400ab0053002ac0dcc00ab0611002ac2a3c00ab0279002ac0d6400ab0747002ac123c00ab0925002ac0a140949004381798010e04620043851c8010e046e004381838010e0022004380018010e0002004380058010e0d82004382c58010e0b0e004382c18010e0afe004382bd8010e08e2004382378010e0c8e004382188010e14a60043821b8010e01720043802180156071a00558029801560a820055849a80156091e00558292801560cb2005583088015615e20055817180156038e00558187801561806051a8021c0044008704310021c0004008706470021c0bcc008700030021c002c008704710021c11bc0087003b0021c010c00ab0041002ac011400ab084f002ac014c00ab033b002ac150400ab0617002ac156400ab04d1002ac20e400ab048f002ac149400ab083d002ac0c3c00ab051b002ac0b8c1805005382378014e08e6005382518014e0512074e8022c002c008b032f0022c0004008b06c90022c0cd4008b04690022c129c008b05890022c2a9c008b05850022c1604008b057d0022c15e4008b06850022c1a6c008b04a30022c17cc008b048f0022c24940949002782548009e094e002782558009e10de002783108009e0b76002782c48009e0b0a002782c08009e0afa002782bc8009e0d0a0027837081a5a002300030008c00040023000b0008c0cbc002306c90008c1654002305990008c009c002304a90008c129c002304ab0008c21bc002304ad0008c11b40023046b0008c11bc002304690008c11cc002304d70008c19dc002303ed0008c1ac4002302cf0008c0a34002306210008c2a9c002308710008c2dc400230a910008c16b4002301510008c0c1c002302350008c08dc002302310008c294c0023032b0008c0af4002306030008c0e4c00230a390008c1694002300190008c17b4002304370008c019c0023075d0008c032c002300a70008c02840023064b0008c1074002300250008c02ec0023037d0008c0bcc002304a30008c0a240e9d000380008000e0016000381978000e0d92000382ca8000e0b32000381998000e004e000382548000e094e000382558000e10de000382568000e08e2000382368000e08d6000382348000e08e6000380228000e00220003826b8000e0cee000383588000e0c42000385538000e10e20003856d8000e16e2000382d68000e10ce000386168000e0006005381c98014e046e005381478014e0f2a0053828c8014e00960053802a8014e1232005385488014e05ce005383018014e069a005381988014e059a005382f68014e01520053828b8014e07e6005384cd8014e134208988001c009c000700450001c0044000703a10001c12ac000704a70001c12a4000706770001c1ac4000706210001c1624000705850001c16040007057d0001c15e400070b770001c15dc000700010001c002c0007032f0001c1b24000705950001c2b6c000708670001c30b40007086f0001c2a9c000708710001c16b4000709e30001c11b40007046b0001c11a4000704d70001c196c00070a0f0001c000c00a70b070029c0bdc00a700530036c012c00db04370036c02ac00db00550036c091c00db00570036c031400db00bb0036c320400db05ed05164015e141e005782558015e0952005782368015e08d6005782348015e11be005783b58015e10ee005780148015e0b56005782d18015e003e05b8802ac009c00ab046d002ac11ac00ab0001002ac11a400ab04d7002ac002c00ab032f002ac1b2400ab0599002ac196c00ab0335002ac0c0400ab0031002ac0fcc00ab0a7b002ac026400ab0837028d4000e0002000380058000e065e000383648000e0b2a000382558000e094e000382548000e004e000380228000e00220003833b8000e0d62000383108000e13c6000381d08000e0b12000382c28000e0b02000382be8000e0af2000385bb8000e0aee000385078000e15b6000384338000e08da000382358000e08d20003826b8000e0b320003819a8000e08fa000381818000e091e0003830a8000e00060055851c8015604620af28001c0c54000704370001c02ac00070003002ac031400ab00b7002ac02ec00ab062f002ac0c0415cd005380008014e0016005381978014e0d92005382ca8014e0956005382538014e0952005380138014e008a005380088014e0cee005383588014e0c42005384f18014e0742005382c48014e0b0a005382c08014e0afa005382bc8014e16ee005382bb8014e141e0053856d8014e10ce005386168014e10de005385538014e10e2005382d68014e08da005382358014e08d20053826b8014e060e0053811a8014e0462005385298014e0c060053851c8014e048e005382f6828b2008b03150022c002c008b032f0022c0004008b06c90022c0cd4008b06c10022c162c008b05870022c160c008b057f0022c15ec008b04690022c129c008b02f30022c004c008b002b0022c0154008b00530022c011400af0bb7002bc24ec00af0939002bc211400af07d3002bc123c00af09250252400ae05e6002b8009800ae0016002b8197800ae0002002b8364800ae066a002b8013800ae09ea002b861b82e02002700010009c002c0027032f0009c1b24002705990009c08dc14550011800080046001600118197800460d92001182ca800460b32001180138004608e200118239800460022001381898004e002e0013811b8004e0f2a0013828c8004e04d600138009800ae0c820c32800bc0c54002f0c47000bc210c002f0683000bc28dc002f0579000bc1624002f057d000bc16140b01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13b0031c03d400c7090b0031c244c00c702f70031c101c00c700630032c019400fb0b07003ec174c00fb048d003ec1f5400fb051b003ec103400fb06b5003ec2e9400fb081d02f2401b60056006d8118801b61472006d811b801b6046a006d8183801b60022006d8001801b60002006d8005801b6065e006d8364801b60b2a006d827a801b60796006d81e0801b61712006d8623801b606f2006d8218801b614a6006d821b801b60032006d805d801b6018a08ec802ac0a3400ab0469002ac129c00ab0565002ac2b840949004381978010e0d92004382cc8010e051a004381678010e1472004382ca8010e0d82004382c58010e0b0e0043827a8010e095a004382558010e0952004382538010e10c6) (ReplayFast.packedGroup 2 0xc703070031c00ac00c700010031c002c00c7032f0031c1b2400c705950031c294c00c702310031c28e400c704370031c004400c704310031c02ec00c700c50031c009400c7050d0031c0ccc00c700c30031c158c00c700c10031c191c00c705990031c196c00c702eb0031c006400c70ba70031c23b400c7))))
def a20 : List (Nat × Nat) := [(1,0x7f82dc126061), (8,0x7f82dc126078), (9,0xff05b828013e093), (11,0x38a09e04981840be04f), (19,0xe040fd0498180038010), (21,0xff05f82dc126021), (33,0xff07e83d81c20c005d02b813c09c049810007c020), (34,0x1ab81fe0b7050024c038018), (41,0xfd070828013a093), (42,0x10007f83901c20dc0678314140093), (43,0x3811b0cafc11e049817809e03e01d808003e004), (49,0x7f82fc16e09302080bc03e01d), (54,0x1fe0e005f82dc138093)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f82bc8007e0d0a001f80008007e10c6001f81798007e0076001f800981a0a000b00430002c1604000b057d0002c15e4000b000b0002c0064000b004b0002c000c000b00010002c0cbc000b06c90002c1664000b02ef0002c00ac000b0005000fc213c003f0029000fc007c008302f30020c004c008300450020c0104170500298055800a60152002981c6800a60a3203c0800fc010c003f0581000fc15f4003f0579000fc000c003f0005000fc0e74003f0b77000fc15dc003f04ad000fc0fac003f059d000fc002c003f032f000fc0004003f06c9000fc213c003f0871000fc1664003f0a3b000fc2dc4003f04a9000fc129c003f04ab000fc21bc003f05bb000fc0064003f004b000fc00ac003f0437000fc0044003f0431000fc191c003f02ef000fc1654003f0335000fc13d4003f0471000fc02dc003f00bf000fc0314003f0185000fc0054003f038d000fc0a3c003f0519000fc004c003f0919000fc075c003f0baf000fc2a44003f001b000fc0d1c003f0937000fc2ea4003f08bd000fc0b34003f0899000fc2a6c07d10015825380056109e0015856d8005610ce001584f1800560956001582548005608da001582358005608d20015862380056141e0015846f800560ed60015843b8005600520015842d800560b460015800f816e2000b000b0002c0064000b004b0002c0004000b002b0002c10dc000b00110002c10c4000b06470002c128c000b00430002c1604000b057d0002c15e4000b032f0002c1b24000b05950002c1664000b04ad0002c11cc000b02cf0002c0a34000b00530002c1b84000b0b990002c144c000b02f30002c1a5c000b069b0002c2e0c000b00150002c02ac000b00b70002c0304000b00c50002c065c000b08f30002c21dc000b00050031c2a9c00c70b7105484001609560005843280016002200058218800160002000583238001600320005800580016065e00058364800160cb6000581998001608ea00058238800160d4e0005849580016089200058420800160eaa0005819380016000a006381138018e091a051a8021c0064008700030021c00040087000b0021c0cbc008706c90021c1664008706c10021c12b4008705850021c2f3c008705890021c2dc40087084f0021c0b3c0087028d0548400ae0d82002b82c5800ae0b0e002b82df800ae18ea002b82be815e200330001000cc1b040033058b000cc161c00330043000cc0064005705bf0015c31cc0057057d02bc400660086001980158006604620019851c8006604560019811b80066046a00198183800660022001980018006600020019800580066065e00198364800660b320019832380066086200198529800660032006381c68018e059e006381468019200330437000cc02ec003300bf000cc128c00330595000cc1b040033058b000cc161c00330583000cc13d400330473000cc006400c703c10031c217c00c705c70031c0e6400c706e10031c2e6400c705810031c15e400c7033f0031c2e1c00c70b770031c2ac400c70015051940066086e0019805d80066018a0019805f800660946001982ca80066066a001981998006608e60019800c8018e10ee00638031801f613c6007d8201801f60802007d806b801f6109e007d843a801f61416007d8495801f60dc2007d85cc801f60672007d800e8237a00c705950031c10dc00c700bb0031c031400c700190031c21dc00c70ba70031c02fc00c704ab0031c12a400c7046d0031c11ac00c704690031c129c00c70063003ec162400fb0adb003ec161400fb0867003ec160400fb057d003ec15e400fb0b77003ec15dc00fb006d003ec311c00fb085b003ec237c00fb076b003ec16e400fb0029003ec007c0b45006d82c4801b60b0a006d82c0801b60afa006d82bc801b60f92006d8370801b605ca006d834b801b6165a07568031c10dc00c705950031c006400c70ba70031c02ec00c700c50031c02fc00c704a30031c166400c704730031c213c00c707c90031c1b8400c70b990031c0b9400c700630036c160400db057d0036c15e400db0b770036c1a5c00db069b0036c15dc00db07570036c21d400db00ef0036c2d2c0d7d006382568018e17fa006382ce8018e0956006382538018e0952006383108018e0d82006382c58018e0b0e006382c18018e0afe006382bd8018e086e006382ca8018e0032006385d38018e16ea0063805d8018e018a0063843b8018e08da006382358018e08d2006385e78018e157a006385018018e0bc2006385058018e1256006384698018e12260063846f8018e0ed60063800f8018e0b6a006382058168a0087002b0021c08c400870a390021c08ac008702370021c08d4008703070021c0044008700010021c002c0087032f0021c1b24008705950021c1664008706c10021c11b40087046b0021c11a40087006d0021c0b3c0087028d0021c010c00c706470031c10c400c70a530031c10dc00c700bb0031c031400c700650031c018c00fb08d5003ec1a1400fb0371003ec15e400fb0019003ec15f400fb0877003ec160400fb0585003ec2a3400fb0a03003ec162400fb0a0b003ec24ac00fb08df003ec1dac00fb001f003ec00a40b450065821b80196065e00658364801960b2a006582cc801960d82006582568019609560065825480196094e0065842280196070600658341801960d96006581c880196108e006585b8801960af2006582bb801960b3a00658394801960afa0065815e801960b02006585b7801960b0a00658546801960632006582c480196158600658310801960d22006585d48019600ce09128031c002c00c700010031c0c1c00c702350031c08dc00c702310031c08ac00c7002b0031c01b400c700430031c294c00c70a390031c10dc00c700110031c10c400c700bb0031c031400c700c30031c0cbc00c706c90031c165400c703330031c1b0400c7058b0031c161c00c705830031c009400c705630031c018c00cb085f0032c171c00cb08510032c160400cb05790032c161400cb05890032c282c147d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x298173800a604d60029834b800a6016a0029805f800a616ba00298014800ee059e003b80ee800ee175a003b834d800ee0a56003b8296800ee110e03d28014c010c005305810014c15f4005305790014c0004005308630014c002c005300190014c012c005304370014c0cbc005306c90014c0cd4005305990014c1a0c005305190014c0a3c0053001b0014c007c005304710014c11cc005307950014c0b9c005300110014c10c40053085f0014c02a400530ba70014c2ddc005305770014c2464005306970014c0014005306850014c1654005306470014c02d4005300bf0014c2d74005300030014c213c0053060d0014c2cb4005308990014c123c1835001f80028007e0086001f82c08007e0afa) (ReplayFast.packedGroup 2 0x6e003e001b80058006e0032001b80258006e0002001b80218006e10c6001b821b8006e0022001b82188006e0c8e001b80028006e0b02001b82be8006e0af2001b83428006e065e001b83648006e0b2a001b82cc8006e066a001b82568006e08e2001b82398006e0d06001b81478006e0f2a001b828c8006e0026001b848c8006e0036))))
def a21 : List (Nat × Nat) := [(2,0x7f82dc13a093), (10,0x15f838a11e070024c0c004f01f00ec04001f), (12,0x7f82fc16e093), (13,0x7f82dc12601e), (15,0x7f82dc126021), (21,0x600274126040), (33,0x32e83fc16e093), (54,0x1ab838a11007e838413a09302780c004000e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x9611260025828f80096127e002583f980096185e002580d88227a000f04a70003c2b6c000f08670003c0044000f08710003c2a9c000f065b0003c1624000f05850003c1604000f057d0003c000c000f04a90003c12ac000f086f0003c1634000f04ad0003c11d4000f04710003c218c000f048b0003c001c004b00250021c2b740087085f0021c2b8c008708370021c20ac00870acd0021c2b2c008705490021c146c008702f70021c0c9c00870b6f0021c0c74008700330021c0034008705bb0021c235c008706b70021c1fcc008709b30021c054c008708010021c03741019000d829c800360f2e000d8170800360d36000d84358003613ba000d835a80036001a06968019c127c006702df0019c2b44006702430019c08240a65002582538009615b60025843380096002200258003800960b12002582c28009610c6002582458009613c60025819a80096004a0033821d800ce00060033827a800ce074a003385bb800ce0aee00338507800ce00ae003380198010e014a004380a28010e003a004385c28010e001e004380218011611320045842e8011615be004581f880116158a0045809882d42008700ff0021c0294008700790021c12a4008704a70021c12ac0087086f0021c2a9c008708710021c16b4008705890021c1614008705810021c0c24008700d90021c0114008704b300214003e001e005b829c80fc2008b00030022c214c008b03ff0022c16c4008b00d90022c122c008b065b0022c12a4008b04750022c11c4008b0acd0022c0fe4008b05d70022c2b8c008b01890022c0554008b02250022c27b4008b02f704054010e0006004384298010e0916004382548010e094e004382558010e10de004385538010e10e2004382d68010e0ca60043832d8010e0b12004382c28010e0b02004382568010e08ea004382388010e16de004382d28010e0a92004385718010e13da004380338010e0eba004383b48010e0c96004382318010e05ee0043802d8010e01f6004381128010e0a36004385968010e05720043853280d42003b0653000ec278c003b0025000ec10ec003b046d000ec11ac003b0469000ec1034003b06b5000ec00740087081d0021c2264008709550021c1ea4008705a30021c10741779000f84f18003e074a000f85bb8003e0aee000f85078003e0ca6000f82558003e163e000f80078010e0622004380148010e0266004383e28010e0db603fa8007c10ec001f04f50007c11c4001f046f0007c30ec001f04dd0007c2e14001f030f0007c045c001f06590007c2264001f0b5103594001e0b12000782c28001e10c6000782458001e0b36000782548001e094e000782558001e10de000785538001e10e2000782d68001e13c60007832d8001e066a000780128001e0876000782c08001e00060007827a8001e095a0007823a8001e08e2000781838001e0162000780598001e159a000781148001e0a920007842f8001e10a6000781d28001e05ee000785b78001e106e000781ff8001e16ee0007828d8001e0b62000782bb8001e141e0007800f8001e07e20007858f8001e00520007861d8001e12d2000784038001e170a000782108001e084a000780038003e1132000f842e8003e001e0043833a80d42000f04710003c11bc000f01590003c045c000f04dd0003c051c000f07810003c0b8c000f00070021c1acc0e3500298188800a6026600298098800a607f60029800d821b2003f051b000fc15f4003f04a9000fc129c003f04ab000fc21bc003f0893000fc0b84003f0797000fc14e4003f09dd000fc286c003f086b000fc1b14003f036b000fc0d44003f093d000fc043416c5001b824f8006e05be001b82658006e05460744800cc129c00330adb000cc219c00330653000cc278c00330aa7000cc196c00330025000cc10ec00330589000cc161400330581000cc000c003304f5000cc12b4003304ab000cc12a4003300c5000cc052c0033000b000cc0c1c003300ab000cc02c4003300b3000cc218c0033085f000cc214c003303a5000cc122c00330acd000cc20dc003306b1000cc2ddc00330549000cc15dc00330b6f000cc283c00330011000cc237c00330019000dc16ac003705b9000dc00740037044b000dc2e1400370539000dc0fc400370b1f000dc137400370787000dc0c4400370133000dc04c400370331000dc0fec0037086d000dc127c003704cb000dc0a8c0e89001982538006615b6001984338006610a600198358800660022001982c4800660b0a001984318006602960019855380066004a0019827a8006608e2001982358006608de00198234800660032001b800d8007e081a001f85c28007e0a72001f81f88007e163e001f80958007e09ba001f84048007e061e001f80748007e0e0e001f83718007e10da001f827381bda00370025000dc10ec00370805000dc201c0037081d000dc0fec00370311000dc21b40037049f000dc0b7c003704cb03d9400660656001980cf8006607f60019824f8006605be0019856880066099600198121800660e4a00198100814ca002304ab0008c12a4002301390008c04ec002305ab02dc4002e019a000b80628002e0956000b82548002e000a000b85bb8002e0aee000b85078002e10ee000b83b58002e027a000b809d8002e10a6000b82dc8002e0d6205aa8002c104c000b041500514000e065e000380058000e0002000383648000e0666000382ca8000e00060005800880016003200058025800160086000582c0800160afa000582bc80016000a001b84318006e0d0a001b83238006e0862001b821b8006e003e001b800d800a6015600298012800a6016e00298061800a6018a002982b1800a6007600298020800a6154e0029801480116073a0045800a8011616ee05768020c0bc400830a0b051f400ee088e003b82248201a005300010014c002c0053032f0014c1b24005305990014c0a34005302cf0014c0064005304ad0014c2dc41521
def a22 : List (Nat × Nat) := [(1,0x3fc16e093), (2,0x4e817403e01e00ec04601a), (3,0xe046ae2e807142380b7049815c09e04001d808003e01d), (5,0xd865d00a083f817409302780f807803b010007c034004), (6,0xbf05d008e03e41c20c105f02e015e09302000ec03e01d), (7,0x357174038a16008e03f81f20c105c026412607e02f015c09e03e01d808003e01d), (8,0xe046c3049817c09e01f), (12,0x357174038a14108e02dc12604f01d808003e01d), (13,0x1fa0f9075837019a0c1), (14,0xd5c57e0e284e8238118049815c07c03b010007c03a019), (15,0x63407f03e41c80e106783141820be05c02bc15009303f013c08003c01b007403400e), (18,0x1c08dda5d00e283f81f80e0060824c0f806a03201840ae050027810407c020), (20,0xd5c0fe07c83ac18209303f01840ba01d), (25,0x1fa0f9072030417c0b805782a0126040), (29,0x4700aa04501d808003e01d), (32,0x1abcba011e04e024c0a804f01f008003e004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1605 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1605 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1605 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1605 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1605 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1605 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1605 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1605 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1605 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1605 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1605 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1605 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1605 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1605 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1605 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1605 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1605 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1605 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1605 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1605 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1605 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1605 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1605 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1605 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1605 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1605 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1605 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1605 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1605 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1605 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1605 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1605 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1605 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1605 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1605 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1605 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1605 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1605 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1605 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1605 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1605 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1605 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1605 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1605 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1605 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1605 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1605 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1605 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1605 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1605 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1605 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1605 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1605 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1605 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1605 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1605 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1605 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1605 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1605 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1605 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1605 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1605 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1605 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1605 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1605 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1605 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1605 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1605 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1605 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1605 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1605 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1605 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1605 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1605 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1605 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1605 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1605 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1605 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1605 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1605 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1605 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1605 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1605 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1605 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1605 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1605 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1605 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1605 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1605 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1605 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1605 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1605 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1605 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1605 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1605 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1605 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1605 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1605 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1605 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1605 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1605 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1605 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1605 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1605 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1605 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1605 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1605 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1605 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1605 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1605 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1605 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1605 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1605 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1605 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1605 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1605 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1605 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1605 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1605 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1605 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1605 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1605 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1605 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1605 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1605 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1605 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1605 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1605 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1605 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1605 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1605 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1605 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1605 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1605 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1605 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1605 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1605 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1605 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1605 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1605 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1605 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1605 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1605 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1605 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1605 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 32, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1605 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9312) : outRef i%2≠0 → outRef i/2<1605 ∧ newAt (outRef i/2)=i := by
  by_cases he0_73 : i<4672
  · by_cases he0_36 : i<2304
    · by_cases he0_18 : i<1152
      · by_cases he0_9 : i<576
        · by_cases he0_4 : i<256
          · by_cases he0_2 : i<128
            · by_cases he0_1 : i<64
              · have h := routePg0 ⟨i-0,by omega⟩
                rw [show 0+(i-0)=i by omega] at h
                exact h
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
            · by_cases he2_3 : i<192
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
          · by_cases he4_6 : i<384
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
            · by_cases he6_7 : i<448
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · by_cases he7_8 : i<512
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
        · by_cases he9_13 : i<832
          · by_cases he9_11 : i<704
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · by_cases he16_17 : i<1088
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
        · by_cases he27_31 : i<1984
          · by_cases he27_29 : i<1856
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · by_cases he34_35 : i<2240
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
            · by_cases he38_39 : i<2496
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
          · by_cases he40_42 : i<2688
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · by_cases he43_44 : i<2816
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
        · by_cases he45_49 : i<3136
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
          · by_cases he49_51 : i<3264
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · by_cases he52_53 : i<3392
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
          · by_cases he54_56 : i<3584
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
        · by_cases he63_68 : i<4352
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
  · by_cases he73_109 : i<6976
    · by_cases he73_91 : i<5824
      · by_cases he73_82 : i<5248
        · by_cases he73_77 : i<4928
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
          · by_cases he77_79 : i<5056
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
        · by_cases he82_86 : i<5504
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
      · by_cases he91_100 : i<6400
        · by_cases he91_95 : i<6080
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
        · by_cases he100_104 : i<6656
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
          · by_cases he104_106 : i<6784
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
    · by_cases he109_127 : i<8128
      · by_cases he109_118 : i<7552
        · by_cases he109_113 : i<7232
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
          · by_cases he113_115 : i<7360
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
        · by_cases he118_122 : i<7808
          · by_cases he118_120 : i<7680
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
      · by_cases he127_136 : i<8704
        · by_cases he127_131 : i<8384
          · by_cases he127_129 : i<8256
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9312 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9312 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9312 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9312 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9312 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9312 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9312 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9312 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9312 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9312 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9312 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9312 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9312 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9312 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9312 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9312 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9312 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9312 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9312 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9312 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9312 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9312 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9312 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9312 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9312 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 5, newAt (1600+i.val)<9312 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1605) : newAt i<9312 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
