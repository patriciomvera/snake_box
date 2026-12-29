import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x19f4fea43c067193ce4d8932e4b647224d7932a4b544403870e142e1415d052413a4d693264b409a82680670f180668f110660f0e184a4c892ce4b20deca540b3ca500b34a4d097025f212c18d20fc18b20ec2580dd82460dac46a118c2b111900ea0db836d0a8829d0a7024d0930163 else (if page < 2 then 0x2e68b9d6064ba42e8d8592804a0d5afca08281d8162828a0960bc6af5ae171e5abc6a95e1978c123c492591438f5b4e4ba09d163b09c653491b535d32951ce936a4cd92e0a60417ca5a5204a5f4179469297546693664cc92dc80a2160f1f214137b215cf1e215535819a06773f74658 else 0x947e515942e4fb93864d392f984b4e1938f4e1538e4e4a51493ea4e0934a4bd928d2a64a9d7e84aa17e95fae54592511f648397b9640991844bd73144998e940956c940818e6408d6c763fe4df93464bc5f7d7e05f88cda3314cdb3318cd75e74cd9617179f950a49091c4b9b2e78ba5)) else (if page < 4 then 0x860a10f6c1e1076c161027e55da67ea9ce47399f5a71a9b807181b696db1c53739dae47365c7a71bda66698dc636985a606e15b79695da556951ad56b3e58095fa57494a6521945e50d93f64e393564c095fe57d95ce55794a251694324fc938a4d492fd86a52554a0525149f95f2572 else (if page < 5 then 0x64198f16215870614583a5fbd2b44855132419d0263c9cedb37a4cde2e9ca65284085e1fb06b712703920bb027606923208c6e31f8c86322906e455915a4518af61f987fa3c087121c985ba16c85b6084780de04781dcf86fe632f56c95c582bdfe252c139d7786141862dbf38619bf1 else 0x21cc86c21ac86a21987751dd07721db18a11da8c6531747122cb47052c609601bd8958252088116845a4166858615cc5411510534148c52214904fa13e44f813d84f313b04eb137c4e313704d8134c4d213144c413084b812d04af67259bb66d19a1667998365c996364dd9276470001))) else (if page < 9 then (if page < 7 then 0x255c9562584954254c95b253894d253094b251c9462514942250493b24e893924dc93624c893124b492924a0924239c8e623948e923888d923608d723548d3231c8c623108c223008bf22c48b022bc8ae227489c226c89a2264898225c895223c88e223087e21ec87a21e487821d8875 else (if page < 8 then 0x2f60bd72f54bcb2f28bc82f34bc62f10bc32ef0bb82eb8b302cb0b2b2ca0b272c84b202c7cb252c5cb162c54b142c4cb0c2c24b032be0af62bccac02af8ac32ae8ab12abcab32aa8aa72a7ca9e2a74aa12a6ca9a2a4ca8f2a38a8d2a2ca7929e0a7729d8a7529d0a7329b0a6929a095c else 0x464917345c916f45ad16743550c9431d0c643350b042b50a841f0fb03eacfa33e88fa03e90f983e30f513d60f3b3ce8e8039f4e723180c5c316cc663164c583148c513140c563124c483118c433108c3d30f0c3b30e4c3230c4c2f30b8c2930a0c273098bef2fb4bdd2f70bdb2f80bd9)) else (if page < 10 then 0x3848e1104087e004007da03fc7d81ba82d30ad02b20a9029b067417905d4167059411203b00e103602c2062016803959a4663d96b663196a6521943650594965198a4628189f62758a9628989b625d895625189a5d297465ced7395cf16fb5be96f95bdd6955a4d6794689197467118c else (if page < 11 then 0x6989a596959a5c606d81f63b581e63b197b65b596965a10623c8cf253c9190063f8ed63b64ed863958eb63a18e42984a636174a62616d858216967060c181a1fa58176054768618183760c581d60618140328b8c51a8b90444535b27cc7eb3b687e253bc7e71f992c33b40ecc3b28e20 else 0x96be5ae96b65ac96ae5a866990307300a2d770dcc16aa47f828807f62009f20311c3114930abd1fe8bc93610fa1463487121919843bb48ba360550f494243990de43083ae42d90ae44c90c642a90223ef8f7a3da8a6a2447c7e0e66a360e16a320df69d1f2c6f09bbd6b8dade6b45acc)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x1cdec20856f3533ca1854490f396dd93828100094e9c7f96a2c6ce0040e04380c6e51b786d41b4801c00447c11f087bb1ee87b91ee07b61edd1ae43a0fb962e57fa5dfcb3e25997161ba593a65680515aa999066359946595964659a298518a2424d419b966c65b596d25b396c65b0 else (if page < 14 then 0x70f20ce8691c3f85e89d907fd37051c89826674323970138d4e221f153249bc85415a97c2520101f22364f15be677398d396e565c2d009686ae5a6e73222e2679d7f000c98c76f7a45f2da52701a6d5ad04da38f26bcf3f77fdc3731c8d4b917a2ec841973662245895bd54c86351029 else 0x534d4ca2bf04343608d8a36002163a44ea90d2034708553bb4f10367542950c0f983ec10b97d949592530f9042c11002f6079c78207903121e7c31a6c95cc97109b4107aa41f6d49b4e7131bba0a1c14b0531c4971418638b8c286087983d6c4dcbd83d59cb7445b44830a35f8e39c40)) else (if page < 16 then 0x2d3cee13b8988607d149d1e7421b27d949e4eccf083b048331f44a4820d5048291cefc20a07ca1f2ceb920a47a335e22016f613c30425b277105b4d6bfd5a76ea5ba88f557d6352896e3554b781dfd3c14ed879735f817a2e445b90b0ceab1ead1220c74236001012b04b117b4efd513 else (if page < 17 then 0x96f81e363447808188b7b01d17f13a280f21df197397045c01f858c95fd17f760117936108414525c8031ff440454389a55fe188a8f4d0e93ee91af5aad7805c5d71843a8fbb5e0585746c16ac2214f413d082010b98c8d28757f65ffe0cd53313891fb83214611627280cea053090f7 else 0x4dcd958523804e3bbd8d2491c8112d4023f74f25ba711c81b6c00d792074ead52587fb63e4d94530c7e3533613a74e49e65318d9115782d670402783f0c7a23c84f2008e8145418100137ad07d62dc60e8331cba600cf2c637823c3d154d23cb8c9932157ae1a218f81be49d7275898c))) else (if page < 21 then (if page < 19 then 0x77f9d8d76860f08818e8d1fc47ed31fc0334e9444d201cede3558d490b68ff217e86c332f035152a08462e2d4762de53752878b7c26c840a32747a804bd0f26e905bb355cd541e9c0fa0b00eaf44509f74e418d65e51c486805a7e0815e0d26a15052674d903f89872204c9830b182d7 else (if page < 20 then 0xcc9227285d39628c4d6e2f30b5326e0193315094f805c6982668e9b0cdc2b949449975704b740b1d38a287d3b11e2938152454924e0c7954ec0b9f62957293185d3d3348b1b5ff8cd026c5dbd40ad5c32600a167721ddb669594d13904fc13288a22528b332a0088746b594a5fccfb7 else 0x3d11cc62754fff5e55bed86a0cd663757ad2620b631060fe117ec6383204edc080078120345bd40a096d2720b642d94b662dbc78f0921e2d2e1813e35405f41fbc20c3ba4e943be89773288a2e074c32d0fbce93633878e1e1c3e02c4824a67548081ff8796205c66c40c4b4d3b98fec)) else (if page < 22 then 0x61f11855fd496262b4c742d05a086abe1fc87edaad6d961c16ac0e0f3840bab8efa1f56829b3d673e4273bc9a2a1e619454939f2307acffe1e787186c54d7617f0b9c4ea14bd4ee6098773d3bc0e915bc0cd018931780af74dc9a16e5cf3d1f19fe46f7d95170d912402c613151c5234 else (if page < 23 then 0x1834e9025ad79165647ad6e75e3a4dc5e56360de3978ed12378fdd126d458ca32ec7892629eee8319594192db5625e4b7228cdf4c6f4d9673ce13564d5405a5ff14d06775f0d652c0fb2001bc86d8c87f67e9a3368ca1ca2cdcbe131345af772cb1d220086729e889e319cc4c2ea8969 else 0x971868946011bf5cf57754e3184137997765ddc615686c1050499b1c6ca11297f953724e1df87833ca660d7588f19fd4c52d58b551e4cb51207910943f417f0cee08e0d313911ffc7a12d79cd2)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x648a5dd9774f0d97765dd97765dd97765dd97765dd1ea8c1d1e8ddef9774eef97765dd97765dd1fa4a1c2d594a626c87b397765dd790a5dd97765dd2ed845797765dd83965dd2e747a56914a09288cc989774efe26cd2109774656669486c5e21e4386465dd97765dd9774001307de0c else (if page < 2 then 0x97765dd20c65dd97765dd06265dd97765dd97765dd97765dd97765dd97765dd77d65dd97745c397765dd09e25dd97765dd97765dd97765dd10be5dd314e5dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else 0x97765dd97747f297765dd97765dd97765dd97765dd977589c97765dd97765dd97765dd97765dd97765dd97765dd97744b297765dd97765dd977592197747f697765dd97765dd97765dd97765dd97765dd97765dd97765dd307a5dd97765dd97765dd97765dd97765dd97753b8261e5dd)) else (if page < 4 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd22ca5dd97765dd97765dd97765dd977478c97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd977480e97765dd97765dd97765dd97765dd97765dd97765dd else (if page < 5 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd1e9e5dd else 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd17025dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd4b1e5dd97765dd97765dd))) else (if page < 9 then (if page < 7 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else (if page < 8 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd642e5dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd)) else (if page < 10 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else (if page < 11 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else (if page < 14 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd)) else (if page < 16 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else (if page < 17 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd))) else (if page < 21 then (if page < 19 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else (if page < 20 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd)) else (if page < 22 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else (if page < 23 then 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd else 0x97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd97765dd)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0xe20310178047880c405e029e203101780b7101780b40232f094cbc23f2f08ecbc233c40de031017cb423f2d08ecb4233c40da031016ed01680ac01b880b405600dd603b015802f580ec05e02bd603b01680afb01780b40572908fca423b2908ce9014809c013880a404e009ce037013801f380dc05e027dc05e027003e701b80a404fb80a404e007dc05e029013e101080740231f08ec7c2331d08cdd00e805401b6c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806ec806402a009b201900b8026b80dc03e017dc03e017003d701b806402fb806402e007dc03e01900bd1018804401344062011006d1008803c0134402200f006e202f008803e100f804401f3c03e00f005de01f008803ed00e803400b3403a011006da01d0088036d00e80340176804401a00be804401a00b920190088026900c804401348064012007,0xa300a0209d409a609790963094d0937092108f308dd08c708b108830855082807fa07cc079e0771075b0745072f070106d406a60678064b061d05f005c30595057f05690553052504f704ca049c046f0442041403e603b8038b035d0330030302d502a70279024b021e01f101c301960169013b010e00e100b40088005a002d0000) else (if page < 2 then (0xc205d0268077081740aa01dfa06102e8157e81740b601dc205d02d8077e81840ba05bf20590248067c81840b2019f206102c8127c81640aa019c205902a8067c81840b2055f205902b8067081640ae019f206102c815f881840a2011e20610288127881840a204de205102681270814409e011e2061028813f881bc0a204fa204f023803e8813c09600fda05102681168813409600db604f026812e92119d2051024802748144092045a204902380268e145a38427f80fc076037fc07603700ffe03b01b80be7611f9d847676119bb03d80ec0377607b01d80aeec07602b00ddd81ec07e03bbb01f80ec0377603f01d80aeec0f603d01ddd80f407601bbb01f80f40773708fcdc23b3708ccd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc0ee03f01bdb80fc06e017b701f80dc04f6e03901b805edc07e03901bf101880a4023c406202d008f101880b4053880b4052011,0xaec0abe0a900a620a340a0609d809aa097c094e092008f208c408960868083a080c07de07b007820754072606f806ca069c066e0640061205fc05ce05a00572055c0546051804eb04be04a80492047c044d041e03ef03c0039103620333030402d502bf02a90293022f020001d101a201730144011500e600b70089005b002d0000) else (0xbc84def212fbc84b6f2129bc847ef211dbc8467c81d40d2059fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dee212fb884a6e211fb88476e2119b88447881a40a2031e206d02880c7881b40d2051e206f02880c7881bc0d2051e206f0368146de147b7843f881bc09e02ffe07103780bff81c40de04ffe071037819ff81c40de06bfa07103680b7e81c40da04de206d03280b7e81c40da065f207103480a7c81c40d2049e206903280a7c81c40d2065f206903380a7c81a40ce049f2071034819ec211fb08476c2119c205d02c81470817c0b2051c205f02e8147f817c0b601fbe05b027807ff81840be01fc205f027807f0817c0ae01fc205f02b813f0817c0b601ffe06102f816f0817c0b604fae851eba10fae8427e817409a01dfa05d02a8077e81840ba01d,0x9880972095c09460930091a090408ee08c0089208640836080807da07c407ae07980782076c0756072806fa06cc069e06700642062c061605e805ba058c055e0530050204d404a60478044a041c03ee03c00392036403360320030a02f402c60298026a023c020e01e001b201840156012800fa00cc00b600a0008a005c002e0000))) else (if page < 4 then (0x5d82bc15a0abe705b82bc14f6e0af053821f9c16e0a9053db82a414e087b705782a414f820a104e82670414209f048e0828413e099df04f826c11fbe0a104f823e8413e09b04bd0827413608da104c825c113a20a104882368412208d044d0824411e089a1048823c11b9e0af04f823f3c15e08f043e782bc12208fed06682b411b9a0ad04e82373415a08d042d6827411a085cd056824411b9a0910468216b412208d042e482a4132089c9054824411352099044821724122089042d48244112085c9054822410f52091044821efe179bf85c6fe161bf84eefe137bf84befe12dbf84a6fe11fbf8476fe119be85e6fa171be8586fa14dbe84eefa12fbe84b6fa129be847efa11dbe8467e81d40da05dfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bbc85c6f2161,0x9630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b705880559052a04fb04cc049d046e043f041003e103b203830354032502f602e002ca02b4029e02880272025c02460230021a020401ee01d801c201ac01960180016a0154013e0128011200e400b60088005a002c00160000) else (if page < 5 then (0x39c0cfca065df02fee8177640b3ae057d1028d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c680362c0171200987003c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f9060c041fe0fd060c041fe0ef06fc041fe0f7077c041fe0fb077c041fa0f5076ff83ec1d60bbff077833c15ffe0ef07382bffc1de0e7067fe83b419a0adfd076839415be20e906482a7a41ca0c9054f4839c1920a9ff06f833c13fa20cd06482474419e0c9048e8833c19a091df067832c11f9e0cd065822f5419a0c9062e082f81780b805802800810006082f81780b80580102020c10588287e817c0bc05d82c815409afb05d82ac077ee0b705380df041620ad048e082c415a0a9eb05d82bc157760af055822fac1760ad055dd82b415608b,0x982096d09580943092e0919090408ef08da08c508b0089b08860871085c08470832081d080807f307de07c907b4079f078a07750760074b071b06eb06bb068b065b062b05fb05cb059b056c053d050e04df04b004810452042303f403c5039603670338030902da02ab025501fe01ce01780149011a00eb00bc008d005e002f0000) else (0x32013809802400700315c09c04c00b8038018ac04e026005801c00c54027013002800e00627813809800f0070031fc0f803f01e0027f80f803e01e0027e60f0038004ff81c007e030004fe01c009303c0183e01c0078030004ff813c09303f007be013c09303c007be013c07800f004fe013809303c0073e013807800e004f801380930300073f813009303f0063f013007c00c004fe013009303c00638013009303000627013009300e0063f01f009003e01e0021f00f304801e0021e60f004801c0021e60ce0480138021fc0c804801f8090010fe05702400fc02e0087982b812002e0087982b012002c0087f02a012007e0140043f015009003e00a0021e60a804800a0021fc09e04801f803c010fc04f02400f801e0087c027812007800f0043c013c09003800780219809e048013003c010ac04f024005801e00854027812002800f0043f013809003e0070021e609c0480070021e009c04801c0038010cc04e024009801c00857027012002e00e0042b01380900160070021f809804801f0030010f804c02400f001800878026012007000c0042a01300900140060021380980480070030010f3048004c02101040ff81fff40fbf607bf903cfb81dfcc0e7e2071ef037f681b7ac0d7d2069,0xe720e290de00d970d4e0d050cc90c8d0c5e0c220be60baa0b6e0b320af60aba0a7e0a420a0609ca098e0952091608cd08910855081907d00787074b070f06c6067d064105f805af0566051d04d4048b044203f903bd0374032b02e202990250020701be0175012c00fd00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x7f03e013007e03c0063f01f009803e01e0031fc0f304c01f8031fc09803f01cc031f809803e01cc031f00f304c01e0031fc0f004c01f80e0018fc07802600f807000c7c03c01300780380063c01300730380063f81c009803f0180031f80e004c01f00c0018f807002600f006000c7002600e606000c7803801300700300063f819c09803f0138031f80ce04c01f009c018f806702600f004e00c78033813007002700638019c0980300138031fc0cc04c01f8098018fc06602600f804c00c7003301300600260063f819009803f0120031f80c804c01f0090018e006402600c004800c7f02b813007e0170063f015c09803e00b8031f00ae04c01e005c018f3057026005c018e005702600c002e00c7f02b013007e0160063f015809803e00b0031f00ac04c01e0058018f005602600e002c00c7002b01300600160063f815009803f00a0031f80a804c01f0050018f805402600f002800c7802a013007001400638015009803000a00319c0a804c0138050018fc04c01f0046018f804c01e0046018f004c01c0046018e004c0180046018fe04f02600fc01e00c7e027813007c00f0063e013c09803c00780313c0980398078031e009e04c01c003c018e004f02600c001e00c67027813004e00f00632013c09802400780315c09e04c00b803c018ac04f026005801e00c54027813002800f0063f813809803f0070031f809c04c01f0038018f804e02600f001c00c4e02600e601c00c78027013007000e00638013809803000700319c09c04c0138038018,0x1197114e110510c9108d105110150fcc0f830f3a0efe0eb50e6c0e230de70d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a7b0a3209e909a00964091b08d20889084007f707ae0765071c06d3068a064105f805bc05800544050804bf0476042d03f103a8035f031602cd0284023b01f201a90160011700db009200490000) else (if page < 8 then (0x1c00ac04f018005801ece056027809c02c00f6402b013c048016007bf815009e03f00a003df80a804f01f005001ef805402780f002800f7982a013c02800f7802a013c070014007b3815009e02700a003d980a804f013005001eac054027805802800f7c02780f002300f54027805002300f7f03f013807e03e0073f81f009c03f01e0039f80f804e01f00f001cfc04e01f00e601cf804e01e00e601cfe07802700fc07000e7e03c013807c0380073e01e009c03c01c0039e60f004e01c0039fc0e004e01f80c001cfc07002700f806000e7c03801380780300073801380730300073c01c009c0380180039f00ce04e01e009c01ce006702700c004e00e7c03301380780260073f819009c03f0120039f00c804e01e009001ce006402700c004800e7f02b813807e0170073e015c09c03c00b8039e60ae04e00b8039c00ae04e018005c01cfe05602700fc02c00e7c02b01380780160073cc15809c01600738015809c03000b0039900ac04e012005801cfe05402700fc02800e7e02a013807c0140073e015009c03c00a0039e60a804e00a0039e00a804e01c005001ce005402700c002800e5702a013802e0140073f813807e0118073f013807c0118073e01380780118073801380600118073f813c09c03f0078039f809e04e01f003c01cf804f02700f001e00e4f02700e601e00e78027813807000f00738013c09c03000780399c09e04e013803c01cae04f027005c01e00e56027813802c00f0072a013c09c0140078039fc0fc04c01f80f8018,0x117d113410eb10a2105910100fc70f8b0f420ef90eb00e670e2b0def0da60d5d0d140cd80c9c0c530c0a0bc10b850b3c0af30aaa0a6e0a2509dc0993094a090108b8086f082607dd07a10758070f06c6068a064105f805af0566051d04e10498044f040603ca038e0352031602cd0284023b01ff01b6016d012400db009200490000) else (0x79838015c0600177e033015c07c02600bbe01980ae03c013005dc00cc057018009802efc06402b80f804801770032015c06002400bbcc1e00ac03800b3f81c00ac03f0180059f80e005601f00c002cf807002b00f006001679838015806001670033015806002600b3f81900ac03f0120059c00c8056018009002cf305702b005c02cfc07c02a00f80780147983c01500700147f038015007e03000a3f01c00a803e0180051f00e005401e00c0028f307002a00c0028fc06702a00f804e01470033015006002600a3e015c0a803c00b8051e60ae05400b8051fc0ac05401f8058028fc05602a00f802c0147f03e00fc078011f983c00e0023f807001e00c0023fe07e02780fc07c00f7f03e013c07e03c007bf01f009e03e01e003dfc0f304f01f803dfc09e03f01cc03df809e03e01cc03dfc0f004f01f80e001efc07802780f807000f7c03c013c078038007bcc1e009e038007bf81c009e03f018003df80e004f01f00c001ef807002780f006000f7002780e606000f78038013c070030007bf819c09e03f013803df80ce04f01f009c01ef806702780f004e00f78033813c070027007bf019809e03e013003df00cc04f01e009801ef006602780e004c00f70033013c060026007bf819009e03f012003df80c804f01f009001ef806402780f004800f78032013c070024007bf815c09e03f00b803df00ae04f01e005c01efe05602780fc02c00f7e02b013c07c016007be015809e03c00b003de60ac04f00b003de00ac04f01c005801e,0x1163112710de1095104c10030fba0f7e0f350eec0ea30e670e1e0dd50d8c0d500d070ccb0c820c390bf00bb40b6b0b220ad90a9d0a540a0b09cf09a00964091b08d20889084d081107d5078c074306fa06be0675062c05e305a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce008500490000))) else (if page < 10 then (0x27011ca023aa015002d500e8057a015002d500c80572015002f4032015a804e5806c0172c01e00bac01e00bac01a00bf006802e3809c00f1c01e0079c01e0078e009003ce009003c50128016500680165004801740120059802e6007b003d8017f81f80f303f01f3f81f00f303f01e3f81f007e03c01cff01f00f303e01e3f01f007c03c01cff81f80f003f01f00e1fc0f807801f80f0070fc07c03c00f80780387e03cc1e007c0387c03cc1e00780387f03f01c007e03e0183f81f00e003f01e00c1f80f807001f00f0060fe07001f80e6060fc07983800f8060f807983800f0060f807001e00e6060fe07803800fc0700307e03c01c007c0380183e01e00e003c01c00c1e60f007001c00c1f80f806701f00f004ef307803380e004efe07003380fc0600277c038019c078030013bcc1c00ce030013bf81c00cc03f0180099f80e006601f00c004cf807003300f00600267803801980700300133f81c00c803f0180091f00e006401e00c0048e006603200c004c0247e03e015c07c03c00bbe01e00ae03c01c005de60f005701c005df00e005701e00c002e,0xcca0cb70ca40c830c620c430c220c030be40bd20bb10b900b700b500b320b110af00ad00aaf0a8f0a6e0a4e0a2e0a1009fe09ec09db09ca098e0952091608da089e0855080c07c30787074b070206b90670063405f805bc0580053704ee04a50469042003e4039b0352031602cd0284023b01f201a90160011700ce008500490000) else (if page < 11 then (0x4a823410b4a089042ca822410b16085ea06502afd03a8157e81d40cbe40ea055f2075032fd03c81d7d81cfb81cfa81cf5812c0579c08e027de067013e9033809fb81a40cfbc0d2067ca045012ed03280974819404bb40d2065e6065d6065ce065b604b00ddf02d806fd817c0b7740b601bf605d02ddf02e816eb811c02f7c0ae047ee05902bf502e8156c815402bd40b2055ba05902adb009f302df302bdb02bf302adb02ad702ad10188064026012008a004f405a01dfa03d01dfa03b00efa03b016f901c80df901b8067a8057a8096500af501efa015e402bd80dc0679405a025ca029012da029012d6023,0x75f073d071b06f906e406c306a206810660063f061e060a05f605e205c105a0057f055e053d051c04fb04da04b9049804840470045c043b041a03f903d803b70396037503540333031202f102d002af029b02870273025f024b0237022301cc01ac018b016b014b012a010a00f600e200cf00bb00a8009500750054003300130000) else (0x65c31ae362fde342fcdfa2e9df82e8da62bff6907f03f00fc07cb882dc0f207403881b80b003e01b80c005e02aee05d82c015e0a60474e80f403e01e00ec05401aee06782f815e0a90530247b817c0b0057829811d9c09e048023c1140868f013c07c02000f806802d1e02c815c07c02000f806ac208003c81d80b002000c805a3c05e02d80f807602000f805bd01820bb05b82901290106082780fc07c030007af00f807602000f807402c0140065c00f207103701a00c20500184041820ae04e01f80f002e00e4780bc03e010007c03401680830415009e03f01f005001eb002000c205e02e01400410106082a00fc07c03000a2020c105701f80f80600177e028413e07c020007003101060828413c07e03c00780380188083c418207e03e01e25c06e01f00c005e02a0137c02a014209f03c0100050018b001e40e206102f01600a0020bf02000fe07a03b017807d7004001c40d806802800c3dc1d20e7ef074839fd41da0e5e90728297d41d20e5ed0748397cc1d7e60e5e7072f9836fcc1afe60d5db06ae082f4177820b905bfa02f01700b205202539415a0a5ad0528217941520a5a90528216b41520a59d04a8216741320959b046822e3c11a08ba7047821e5c11e08797044821e3c112087,0xe7f0e670e4f0e370e1f0e070def0db00d180ccf0c780c220bd90b900b390ae20a7e0a1a09d1097a090b08a7084307ec0788073106da0683062d05bc0572051b04b8045403fd03a6038403620340031e02fc02da02c502b0029b02860271025c02470225020301ba0198017601540132011000ee00cc00aa00880066004400220000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2700b8044012008003c0140060027e03901bc0d4066032013805c0229b01bc0ce03e01c00dc064016ae01f00c005d02d01500997c04001f40f407103280f38813608f015c070026010007c0357e04001fc0e606e01f4b00e206501d80bc05bbb0d5fd042020f206081f80e4070bc01f40f20710248067901c40d4069014808802400a0030013e81e80f207603881b00b003c01c4001fc0f407602f00f804001f00d005bcc1780b8054827410bc80d406603201680ac054011004b901a80cc064011004801400600251c0e406a03301900454503901a80cc0640115bc0e405a02b01500254b03901680ac05400943c0e405a02b01500250903901680ac05400952c04401200500180090901100480140060025e40e803c01c00c8048014be81d007803801900900292f03a00f007003201200525a07401e00e006402400a4a40e803c01c00c80480148f81d007803801900900291903a00f007003201200523a07401e00e006402400a6362fc82b805d7e8ba20ac0165fa2e882a0051c08dda0e00306da35783581a805602a6b0343833809d6a0afe09c00e5a82bf8260031ac0d0e0cc02657e2aa8248025da8e7e0f207801c80e1d58e820f00385540450210014004d1065d0640123b483f81f007e03c76907e03e00f8078ed60f803c76a3a083c80e5da0e7e0f203975707901cb880bae200eb880b6e200dbb583f80fddac1f807cd60689d5c687d1065fd0c65dcbc637,0x108a101b0fac0f480ef10e9a0e290ddf0d950d7d0d240cda0c5e0bef0b720b290aba0a4b0a0109b7096d092308d9088f084507fb07a4074d06f6069f064805f1059a0543051104df04ad047b042f03fd03cb03990367033502e902b702780246020701c801a30171013f011a010400ee00d800c2009d007800600048003000180000) else (if page < 14 then (0x3b01780b00568290119d80bc05802b41540a4fc07803b41d40e405676030415a0a904673833c17c0b705802bc155c4049808003318030815c06e02000c8022fc08003f81e80c205701f00defc08003f81d80c205b01f00ef8806102a807c03a019e2024c0f31c01d807c03a019006740381de010007903a01c40ce037bc02000f2071033816006fc407e83c41820afbe02000fa07302e00f2f011807c02dc10007902c00e006e0250100067c41ca0b705782a70417c0b8058027c13a040d805c028013209604a74037681c40de064017d54017807c01e004e202cef008003e81e40ec06801c7702f81600af04d822fb819e0be05b82bc152091e806ed03501980c9c08d63c40628116d30270039698130018d604f026012e086b705782a4122085ee05f02c015e0aa0477f83cc1dc0de05f66027012008d0450213cc1c006002d01580a95500140060027983c00e006a0330193cc17c0bb0568268117ac41e71c030815407601f00ef983c017609e02000c7cc1e00ae05400c4023e60ce04f0102aa0214014006fc07983c01da0cc8003c81d80c205e02800dc03e019bf00f306082e012802c014798304123780b005682a814808cba00f304f007a000f207603a01840bc05c02c00e0041c08d5e0f3e2030417fe40ea07202dc1520a7e006701a80cc064030013bcc1c006a03301900c1c009003501980c80600087003300d406603201800997c04001f40e806c02e00f3ab1c0c0d40660324b00e206501e00c005a02a,0x111e10d5108c104310070fb10f810f2a0ec60e620e180df50dab0d930d3c0ce50ca80c5e0bc60b8a0b340aeb0a9f0a600a4a09f309aa0954091508fd08da08b508900854081807cf0793074a070106cf0686063d062505db05920549051a04e804ac043c03e303c10378034602c902a40281023801e20199014300ed009600570000) else (0x17c04001f40f407403600f2f808003e81e80e805c01e5700f805d02d015009801c9701b807c030017809801d6004001840bc0580280082c008003081780b805801058010006102e01600a00209401a007002901300900112803400e006002901300925806c01e00c005a02a0124b00d803c01680a804800c9600f006002d01500900192801c00c00520260120022f008003c81d00d005801c5e010007903b01d00d0038a601b00b805002681280197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d2e03700f805e02a013003ae008003881b80d80680285c010007103701b00d0030b802000e206e03601400611e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e88014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140065b82bc1520a40488223b81820bb05782b411de20cd06082b415408cd806082dc13e0990444600b002000c80580110107f03f01f00f00707402e01600a90530223a01700b00548290111d80dc068033418808cca055026811c08c045d280d404e026012c0154602b01380900470035180cc04e024011c00db80d0066832818808cec06e034019a0ca0465f010007d03d01b00b9fe0fa07b03b81bc0bea5016809c04c025802a5006801800a404c008bc02000f207603401634016009104702301117c0b005782a814c08eee05f02c015e0aa05364026012008904302138014209e04e0260121700b00548298148088e805c02c01520a60527c03c01d20e60720323f01e00ed0750390199d80bc05802b415408c,0x142513ce1377132012c91272121b11c4116d111610bf106810110fba0f630f0c0eb50e5e0e070db00d590d020cab0c540bfd0ba60b4f0af80aa10a4a09f3099c094508ee0897084e080507bc0773072906df0696064d060405bb0571052704dd0494044b040103b8036e032402da0291024801ff01b6016d012400db009200490000))) else (if page < 16 then (0x4700fa05501d808003e01d9401a00ca03801800a404d280388194070030014809be01c007803501980c80608c016006e02000f80640117c04001f40f206c03580ee3804d01e008003a01a00a4a006e03001680a404c008bc01fc0f207102480dc0337c04001f40e807103580eef008003c81d80e804901c5e40ec06e034019c08c026bc81d00d806803281100497903b01780b0057023005af207402e01600aa04400a5fc0f405e02e016c09401abf81d80bc05802b811802d7d03d01b80d806b02500aafa07a02f01700b604a00d4640ec06e034019c08c0268c81d80bc05802b811802d1903a01700b005502200523a07402e01600aa04400a47c0e806c03401940880248f81d80bc05802b811802d1c02e00ec04001f00e8052c007f03881840b004f0107101fa0f106082e0161760b0056829012208bbc02000f207303400e23802d0100074034005b805682a414c0910447283341780ad05502339c1700b00548290111e60be05b82a413e08780030417609f04c81037c13c09c04d822b6813c09c04d822bf01f00f50720353880cf027c001e40ec07403081780b005001c00823c05e01f00dc04001f00d0067e81e80e206102f0134078020b002000e206102f013404001d8c012407002000c80580297804001e40ec07103280e2f008003c81d80ba05501c4600c205701b8080032014b002000c205c02b81400411801b8080032014008801ef808003e81d00b603b00ec700c204d00e80680280118e017007802000e80500172c03881b007602f01680923807b02d80f004001d00a5f00fa07a03a01c40c202d8e01f40c202000e80500194803401600a0049022002210048014004001200600243809c01e008003c01400687013805c010007802800d6e03f01bc0d406602700baf008003c81d80e805801c5f810007f03d01d80dc03e,0x150b14b4145d140613b01359130212ab125411fd11a6114f10f810a1104a0ff30f9c0f450eee0e970e400de90d920d3b0ce40c8d0c360bdf0b950b4c0b020ab80a6f0a2609dd0994094a090e08d20896087307f60792073006cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 17 then (0x1cf8ddb1801c008003201300476a35781a80cc0648003081780b005001c008003201600a7101dc0cf05802bc15409fb002000fe06102d816004001daa802f008803c009abc1c006002d01580a9da8d5e023880140060020008803800bc08d5e013e046af039f6a381c780bc04f01f008003e016008d8010006102f0154040015ed46af03901a80cc064e040f302d01580a9ac40b405602a6b103f81840be054e046af030817c0a804fe046af03c81840b40598f01840b603e01d808003e00ebe02000fa07103581700771e030816c07c03b010007c02d1e02f00f807602000f807402d1e03f818407c02000f806801d7e04001fc0e605e01f71023c07f02d808003e019dd805a02b0153a003800d406603201837603681ac0d4ba60ac0165d305400a2fd82b805d97c190048d120ce02768906601335703300997e015802cbf00a80146ae067013b6d83680b58d015c02ed0c0c802457f04e0260038018ba20ac05400b00517e81580a801600a3811abc23006102d00dc0400190044e80d605b01f00f007600be205f823c08003f815c04001f8f01840ae03e01b808003e01ae046af02d01580a9c08d5e0d702d0153f01e00ea07202f01600ad0550292f808003e81e80f205c01e5e00f207603a01c40b00378c016006e02000e806402d1c01e008003a01a00c803358033815c04e017710182041bc02000f2074038812403328038819c06e0300148092f808003e81b00c205501e71025c07103380f805e02d,0x110110e9109f10600fe30f8c0f280ee90e9d0e780e210dfc0dd70dbf0d5b0d040cb80c790c470c080bbc0b700b0c0ab50a5109ed0989093f08e808b6086a0838081307ee07c907a4077f075a0735071006eb06c606a1067c0657061805d9059a052704d0046c040803c9038a031a02c3026c021501be017f015c010500ae00570000) else (0xbf02000fe071033817807c037d620f003876a35781ec0cc06402b01500775f812403700c805c0140049701c40d603e01d80c005e026d6206a0330192e008003881a00ce06102780c38807f03d01d80dc05e01f00e004c0168f82000fa06c02e00ec04001f00ed540148064014009e203fc1e40af0568248123d5cd63c407903b01cc0b0056823388136097019c07003001780a802dc407b02f81700a904f821ec008003881840b805b027808388136033815c07002f00b4b00fa07101d80bc05a024eac7030be02000fa0710330170077ac438811e030815004001f00d005bab1c0c0fa071036819b880fe07c83c80fa020be02000fa07a0308154079fc0ac04e02600fc02c00adf00fa07a03a01b00c203ce203f01e00b805782b4153c405782a8152092048f1026c06702b80f804c019ed474035785f010007d03881a80cc05c01e7100fe07d0107983800c00400087a02e00f807602d0100074017780ad05502a412208ce046af2aa04600c205a02a00dc040019007802a5c07103700f806e02f01500a6000fa07a03a017007602000f80740298d015c0a801b809f1b174415c0a801b809eaa009c01a00a004d5408e00ec05a02b0100074034006c680ae05600ec057c409403d81b00c104f82640d0030014f203801b40d40660320130058022c680c105880b8059ac41c00608003e81c40dc04d018008003a011cd05e02c015a0aa0527702ec1600af056827c11dc08d5e07f030817c0a98d019a0bb01700b0051d58e0607f03881bc0c95500320110050026fd17441d80bb05780b00517c04001f40e606c01e63407602ec05c02c0144d80ce05701f00e006e032013007f8817e08f02000fe05b01f008003fda8d5e071037819009f7004001f40e206e02680c0023da8d5e07d03881b40cd1802c00e0040019009d8010007f030815c0a002000cd8010007d03081540a002000cc700fa05b01d808003a019,0x15dc1578155314ed1494143013fe139a131c12ab126c121511fd11a6113510de107a10230fcc0f590ee60e9a0e500df90da30d4c0cf50cab0c540bc70b970b5b0af90ab00a1609b2093508f608aa086b07f807b9073b06cc068d066805f805af0559050d04c10475043603dd0393034702d60265021901b50169011f00bb00570000)))) else (if page < 21 then (if page < 19 then (0x7101fe0f10608247880c10580264123c406082c013a091e806082b41520a6e203841820b0e06023bf04781fc0bb03f81c40dc06101f00ec03e01900b4ec1a00b004e024411c03c01c008003a01a00c805afc11e05d82dc10007f038813c076037010007e3010801c00a004001d00c805802000600275638185f02f007d03c81d80e203b01c4001f40e807103580f8076030017803bb01a007c03701900c0052026012005a000fa07a038819407803801800a404d0007d03d01d00c205c02c01400780208003c81d00d006102f01600a00380104e825807a01f00ec06002d012002ef012805b82000f206501b80c00532c08e00c005a02a0100074034011fc079039017c0b40590270064025c00cd05f02e015c09c030010003fa007803801800b40540290130032020ec06e03041760ad04e82300776004001f40c2057010007402f0007d03a016c07c03b0150076fc08003f81d80dc06b01f00eec007d03881840b00500100076fc07f03c81c40dc05e01f00de000fe07a02b80dc04001f00d58010007d03081780b002000edfc10007903b018406e01f00cc780bc03e01d808003e01d0077101c0080038818006002f00fc001f40e805b01d808003a014e406a03300a404a012005001a000f2071037019407602f016f283341920b8054827412408a80030816009a03c00e8050023fc0ec071030816009e03e0107d03a01c40c205e02680f00411c030816c07602000e80525003801800a404c011002cb0076030016809002200b9601c40d603b01800b40497c04001f40f206b01d80b6f008003e81e40ae03700cde010007f03c81d00d0037e060fc07981c40da0660326b1030817c0a804fe203f41e40e605802b4119c407702c015e0920470213d01780b805902b41320858c01840aa0380100064011c407c824788074030815407802400f8067811abc38817e04001fc0dc05e02a00fb8807f02d80f005402000f8067880fc04c024c0f8020e806ed0e202000fe071032017805a029eac7030e205f810007f03881900bdc409b01fc0ce03e01c00a402dc08d5e5540e2046013806101800b405202000e80663803b016808003a019005cb0076030016809003a00b,0x18f718ba187d1840180417d417bc1717167215da154f14cf145213d6135912dc125f11ee117d110c109d102d0fbe0f4d0ee90e860e220dbe0d5a0cf70c930c2f0bcb0b670b040aa20a3f09dc0979091708b5085e080707b00759070206ab065405fb05bc0565050e04b80461043e03da035a02f602ac022c01b9015500ae00570000) else (if page < 20 then (0x5e406002d015008003a01a0067d03a01c40dc06102680f00616104001f40f405c0100074035d00d805b82c015209904400de7407f03580f807602d00d5800fa071030815c09a020bf01c4060824812202800f71023c07f02b808003e01db002000c205c02b807c0332801b80c005202400c801eaa83c81e009e04901c003d748aaa0f004c02480e0018e203c819e0c1056827c13b8d03880fc05c01c4062011b002000c205502800740332803400dc06002f01480923805c01d808003e01d00647007602000e806402200bb801f40e206e03401400611c04e01840b603b00e8067fc1e20c105e02dc1600408f82000fa05b01d808003b1c02680ec04001d00c802ef008003f81e40e805801bc780fe05701b808003e01abc01e40e807103081240711802c00dc04001f00c8052f008003e81e40b005701bdf010007d03601840b603bbe02000fa074030816c0777807c01f40f206102b80de3005802b80dc04001900a5e00fa0790388160092038be02000fa06c02a8076aa83f01c009203e0182f807d03d01c40c204daaa0fc04f02480f801ee203c815e0ad04902475783800fe05f02a007ed415541c009c03000735881a80cc06402d0153811abc0c205f02a007e3006102a80dc03e019e806483041520a4048cb00fa06501800b4055fe0fd06082dc1600408c016006e01f00e80663807d02a808003a01acd05e02b41540a9048fe83341820ad05502479f83f81f807e03e73f07f03c00fc070ba409c048007002174813c09000f0042e902601200180085d204f026003c018aaa0e004c01800315fc1f809c03e0072e9027813801e00e5d204e0260038018aaa0fe05701f805dcfc1f80f003e01c357824c0b405602a55507f02a00fc028,0x13d3136f130d12a9124611ef1198113f10e81091103a0fe10f880f310ed80e810e2a0dd30d7c0d250cce0c780c210bca0b730b1c0ac50a6e0a1709c00969091208bb0864081a07ce0784073806ee06a20656060a05be0574052b04e10498044e040403bb0372033302f402b50276023701f801b9017a013b00fc00bd007e003f0000) else (0x2fd17441d80c105500b0051dc0c105f02dc15e0a9047702357858010007d030814009e02000cf6a35785c010007d03881b80a0030014eec030817c0a804fcd05e02ec1600ad052022fd419a0c105d82bc15bbb00fe05f02a007fb51abc0fe07103781935783f80e206f032013ff81840b603e01e00ec05402000e8067811abcaa81c40bf818407c02f00f8077811abc38811e03081680a802000f803bab1c0caa81c404001f40e205c01680a6000fa074038817005a02000e80680230007d03d01d00c205802680f0040011f804001e40e806102e015c06e02000fd601f40f206501c00c005a02a014809af011805b82000f205801b80800320088003c81d80e805801c008003201600a4001e40ec07403400f806e032013005a5011804c00c0052026010006402c0118003c81c40d806502800f006002d0154740ec03701900c405e02000f80680337808c02dc100079034016006e02000cf02357955038812903080bc03e01de046af2aa071025e061017807c03bc40bf01fc0e206102d80c403e01de205f023808003e818404a02000ef0235784600c205a01b807c032014aa805002780ec06001d00c8044013c407c83241700b005782a413e0928003e81e80aa03c01c00c804801daa811c01d808003a01a00c804400d0007d03a01840bc05b02800ec041c08d5e118030816806e02900c8047811abc23006102d00dc03a01900b7102f011804001e40c202000c8022f012804001e40ec06801800a404d0007903b01d00d003001480980490007903b01b80d006702c011804d7809203e01d80dc04001f00e80678019a0be05c02700c0040017807e000fa07a03a01b007c03b015006af016007c02000f806402c00e0044e01d406002d015008003a01a0065c01f00f006e01f00e806803200ef207603a01a00b00300148098049c0cba055507902480d40660324001840ae05001b807c032014c205701f00dc03e01a00c80538809e030815c03e01900a003b8013809203501980c806000e5540e2047807c01f00c8044013c405802bc14c09f0490218109c403f81c40ce030014809002d1e03f818407602000f807402d1804c017c0ae0370100064029c404001e40e806701f00a402d7004001e40e206c03080a40232e038819c07c03701800bc0550007d036015407602000f8077e010007903b01940600290135d81fc0f207101d80dc05e029,0x1b261acd1a7719f71977193818e21899185a180e17c2174616c6164615c6154914cc144f13d2135412d7125a11dc115f10e110630ff00f7d0f0c0e9b0e280db50d440cd40c610bf10b7e0b0b0a9a0a2909b9094908da086a07fa078b071b06ac063d05d70574051204ae044b03e50381031d02b9025501f1018d012900c600630000))) else (if page < 22 then (0x6b0067027812407f030817eb813c09203f81840be05401776a2d381680ac054aaa0fe04c01f80315541fc0e003f0182e8027803d74013801caf04f824811e084ad049024411a086ff07903bc1c80aff207883bc1c80afec05d82c015a092046021b241520920450227c81da0e606682b73415a092046821ae8169c045748b52022ba45a704f008803dfe0f2077839019fe40ef072033c15f9e0af049023c109e40ea05f02dc1640b0054829812c088920450218109e40ea0730392fc04a015009804801e40e20300136f033c17c0bb05b828013e0920424001f40f205701b8080032014e7e0f807903c00f0070b802000e206e0328140061e80c105c02c815a0a904a4600f2061010006402c008b802000f207103701400600298003081780b805001e008003a01a00a4780bc03e010007c027a00c10488238118088b002000c205c02c013c0411c03e818405a02000e80680237c04001f40e806c0268076000fa07a03c81d80d806801e00e2f808003e81940b804501e5e010007d03c81a00ae038e204001820a0e506482c0152091bc02000fa079034016007110038814005202000c804401d0006082f815a0a90204700b802000e80680191802c00e004001900a001fa083e01e409e03c007aaa071023c02f015808003e004e805d82e015a0a905202481231803c815406e02000f8067ac1820b005702b4148091046022afd029410a02c0145b82000f206501e00dc0640300148053880fa05e02bc15a09ae203e81780af04d022f5783c01b40d606a02480e1760b005682a814808cd5e0fc03881b40cc064016f02357955023c06102a00f806e02f010007c009d80c105682a8153d00e046af0bf02000fe06e03201780a803e01ddc0100071037019408a030,0x140f13b61353131412d512961271124c121011d41198115c110610ca108e1052102d10080fc90f8d0f510f150e980e690e3a0dc70d570cf40ca80c510bfb0ba40b400ac30a790a3009d90975091e08ae0857080007d00794073d06d9068f064505ee05a2053c04d90482041203d30356030c02c20269022001c7012d00f100570000) else (if page < 23 then (0x155023a06c030813406002000e8046000e206e034014007003001480980491c02680ec04001d00d00675783f81c006102f815009fc0c1e00708e81d00780380118053cc17c0bc05b82c015a0a9046822b880f307402c015a0a90494001fc0f407903a01780b003e01bff83e81ec0f2072035019e0be0496b10b003e010006102f01680a0020e203c81d80e405802b4152092e203c81e20ad054824ba01c08d5e1c40be05e010007d03c818405bc407903c415e0ad0497101820b805802781380980486082e015a0a905302238181c80d406603271007e01f8c012406e02000f80640291c030813407802d0100074033fe0b7049f4030416e0af0548293880f806082f81760a904982440812c03600f005a02a0120047a01820b005682a41111c02e00ec04001f00e8067e81e40e206102480e004001d9d01fc0d603e01e00ec05e01ae203d817c0af054825b880fa05f02f011e08bed073f35781cbf81f00a503f01e0058028bc02000fe0790308154070037bc02000fe07902c0154070037aa81c4097047807c030017808003e01100700135883e00c205a02c8153ab1c0c2f808003e81e80e807103300f3401980b805802ac1520a60488238110084d806082dc13e09904a6b108083040fc0709600f005e02d015004400b1e030817807c03b00f807402dc405782a414c091047022f241240910450226e8037018208c00e0063c81c80cf06082f815e0a90490238109e40e406782f81760b00578248109e40e4067830417c0b005782b4124084fd07903b41cc0adaaa0fe04e01f803955415809e016007bc81e009e04901c00d4066032007ae80240021e40e606682f015a0a9048f903c013809203801a80cc06400e5d0060828412401c00c5d2060828403c01c00c5d0060828412401e00e5d0060828412401e00c55507f02780fc01eaaa0e004f018003d55415009e014008803d740130018,0x15a5153214b5145e140513e01396132612cf125f11ef117c111810ce10410ff70f930f4a0f0b0ee80e910e2d0e0b0dc20d510cfa0cb10c5a0bf80b940b4a0b000ace0a780a1409b0091608ca084a07c00777073806e1067d062605ea059e052104b1043403f803b9037a030a02e5028f021f01d30187013b00ef00b0007100250000) else (0xb083a410007d03c8160071c407f83cc1820710308138060011ff07c03cc1de07802700bb8817109703e01e608003e81e40e206e03080c005fc407f83cc18207c030813b880ff079837c18204ebc03cc1c008003c81d80e8071035018006fc081e607903081680b3c407e03e01e60f0070030413c09204000878810007f83cc18204eff07c830409da007803801800b40540290130074023fe0f2072030415e0a904902441091801c00dc05202000f806400b5503880ad0548248122005e203c81700af054824812208e0447903341780b805b82b415209104476a35781c80e206d03300b7880fa05782b41357e03f81e80f206102f00f806f7803e81e40ec06102c00df880f305e028013e09d04cf603041600ad05502932e071008002e01400780390007d03a01c40d603b01800b4019c00cc05601f40e206d0306ae0e203c819a0c1057028013e09d04901f40e202f008df010007d03881940b803ced46af2aa07100fa07903901a80c202000f8077b51abc38817c03e81e40e406a030808003e01dbe82dc10007903a01600780370190080032014e046af0e205f40f406b03081700ac03c010007c03b0007903a01a40ce05801f00e006e03200b76a35787102f012c04001e40ec072038816006002ded46af0bc04b010007903b01c80e206602c00ec070030016f101fc0be05702b413007e030810005c02000e804400f1c030816c07602000e8033880c10580282000e206c03401400780300168090019da8d5e17804001f40f207103680df811abc23c06102a00f807601f00e805b811abc38811f03c818404c02000f8074029c08d5e1c408f81e40c205a013007c03b6e0af054824812208f,0x134812f11280122a1185112e10e41059100d0f820f380f090e8d0e1d0db90d600cef0c7f0c260be90b850b2e0ad70a8e0a3509c5096f08bb086407ca0730069805f1056704c003ff034d02f602c6024901d6015600c900490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1516 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9670 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x20000000000000000000000000000020000000000000000000000000122000000010000000100000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9671 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9671 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9671 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9671 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9671 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9671 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9671 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9671 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9671 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9671 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9671 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9671 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9671 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9671 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9671 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9671 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9671 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9671 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9671 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9671 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9671 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9671 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9671 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 44, refAt (1472+i.val)<9671 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1516) : refAt i<9671 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
        · have h := seedPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9671, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1516) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9671, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1516
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f810b8007e04c2001f85548007e175e001f80b48007e003e0299842f80a6609f20299814c80b16003202c5803980b16033202c585238192205330613014cc147c0533060f014cc142405330615014cc017c053300af014cc1ac405330555051f4007e0c1e001f85d78007e02d2001f834d8007e059e001f80218007e0202001f83098007e0172001f82b68007e0a3e001f83088007e0b3a001f80c38007e0f36001f84a78007e127a001f84b18007e0322001f80ca8007e00be001f802d8007e04ae001f85c78007e0d62001f834e8007e003e095c8130c183c04c306130130c02e404c3056d0130c184404c302770130c03c404c30bc90130c2c0404c309d50130c253c04c3093d0130c095c04c304f70130c2cc404c30a9d057a4085e0ada021783078085e0a32021783098085e0c22021781338085e012a0217845b8085e0d9e021785d78085e0502021785e48085e12f2021784578253a03ab02f100eac111c03ab05a700eac169403ab05a300eac2a3403ab060700eac180c03ab05ff00eac17ec03ab05f700eac2b8403ab05f500eac18ac03ab060f00eac184c03ab048300eac02e403ab04b700eac15b403ab051900eac2ddc03ab080900eac185403ab061100eac05cc03ab017b00eac05f403ab01a300eac271403ab0bc900eac0754042f0299010bc0a14042f0079010bc024c042f0045010bc22dc042f02170130c09c404c306a90130c0a2c04c30b8d0130c0984058b03d50162c098c058b080f05844085e096e021785bb8085e0ada021783098085e0346021784e28085e1792021780be8085e02f6021780bb8085e02e6021780ba8085e0b4e021782d28085e0b46021785468085e0c0e021783018085e0bfe021782fd8085e0c1e0217828c8085e0d36021781678085e0a3e021782848085e0c22021782ce8085e0c2a021780098085e0202021780218085e148e021783be8085e0c9a021780588085e015e0217812b8085e12b6069c8009c0bc4002704470009c169c002705a50009c168c00270a8d0009c181c002706030009c17fc002705fb0009c17dc00270ae10009c17d40027062b0009c183c002706130009c120c002700b90009c1a6c002702cf0009c18540027059f0009c18440027059d0009c1a44002708090009c0f54002706630009c0afc002702170009c2b34002702090009c2f1c00270af50009c11cc002708af0009c004c058b0b2d059c40afe04c602bf858580afe161e02bf850a81cca053305fb014cc17dc0533060f014cc184c05330483014cc02e40533056d014cc1a6c053302cf014cc147c05330611014cc167405330691014cc202405330615014cc1a140533077f014cc1fd405330101014cc02bc053306b1014cc0f5405330019014cc22dc0533028b014cc1d2c053309a7014cc004c05330473014cc1a5c05330209036c40a2e0c22028b82ce80a2e0d22028b840480a2e0c2a028b813880a2e0db206a8800cc170c0033001903ab407560c2601d580d180756138a01d580bf807560bf601d582fb807560c1e01d5824180756017201d585bb807560a3e01d582d6807560b5601d580268075600f201d58142807560d4201d5837d807560d0a01d584018075603aa028b813c80a2e0202028b842f80a2e11920b24803cc05f400f30179003cc120c00f3069b003cc0b3c00f300790145c170c051707790145c09ac051708af0145c21cc05170a850145c24b408bd00798241801e60d3600798167801e600f2028b800c80a2e0d4e028b823980a2e0eae028b813582a12040306130100c2f3c0403051f0100c1a4404030bcd0100c1ae4040302870100c2f14040302450100c0904040302970100c1ab4040306090100c1814040306010100c17f40403069b0100c169c040305a50100c168c040306150100c167c0403060f0100c1424040306110100c2d5404030bc30100c0d14040302d10100c0b3404030b150100c15b4040302350100c17dc040302c70100c17ec040300b90100c17fc040306030100c181c040302990100c060c0403017d0100c068c040309c50100c20b40403028b0100c20040403004d0100c04ac040301690100c0b1404030a570100c1fa40403053f0100c18d4040308d30100c200c040300af0100c0a14040308bb0100c281c04030a7f0100c0afc040302710100c080407730b73037c40a2e0c26028b82b680a2e0fda028b834d80a2e162a028b82fb80a2e0bf6028b82ff80a2e0c06028b830380a2e0d26028b828f80a2e0d5a028b830480a2e0c0a028b830080a2e0bfa028b82fc80a2e051603b9830880ee60b3a03b9834880ee6101203b9830a80ee6089e03b985ae80ee60d0a03b9809880ee6020203b983a980ee6132e03b9813880ee60db206a8814cc1a6c05330b15014cc17dc053305fb014cc17fc05330603014cc181c05330693014cc0b440533056d014cc0a640773028b01dcc183c077309c301dcc1b94077303b90231c113c08c704630276c2d7409db01310276c1d4c09db016505e84118e0c260463828f8118e0ada046384fe8118e0c1e0463805c8118e0c220463802f8118e030a046383f68118e0fba046385148118e0332046382a58118e09da0463838c8118e11ee0463832b8118e012a0463807482eba089f0139049040ee60c1e03b9828c80ee60d5a03b9830480ee60c0a03b9830080ee60bfa03b982fc80ee60d3603b9840480ee60c2a03b9813880ee60d5203b9803d80ee600fa03b985c680ee6058a03b9815f80ee603de03b985b880ee6132603b9814080ee601e20aa881a2c2f3c068b069101a2c2f34068b06b901a2c2f14068b024501a2c0904068b029701a2c1ab4068b061101a2c2d54068b059d01a2c2024068b061501a2c183c068b0bc301a2c0384068b0bd501a2c09c4068b06a901a2c2794068b007f01a2c021c068b008501a2c2e34068b06d901a2c17fc068b0bd301a2c098c068b01ef01a2c180c068b051901a2c18cc068b023501a2c0d140773046301dcc113c077303b905ebc03c417af0b7105ebc2f5c1295) (ReplayFast.packedGroup 4 0x1383078004e1786001385e78004e0402001385bb8004e088e0013824e8004e151a0013825b8004e05e20013811a8004e0c0e001382b68004e0906001383018004e0172001382ff8004e0bf6001382fb8004e15c2001382fa8004e0c56001380ea8004e13860013800f8004e07aa001380098010e04ee004380788010e1792004385808010e161e004384e28010e175a004382c68010e0dae004380c98010e178e0043857a8010e04b208508009c12dc002705a70009c1694002705a30009c2a34002706070009c180c002705ff0009c0bc4002704470009c17ec002705f70009c2b84002705f50009c18ac002701d50009c183c002709c30009c007c0027056d0009c146400270b770009c184c0027051f0009c184400270aa90009c2ebc002701690009c0254002700970009c004c008709c50021c010c042f00fb042f4004e07aa001381458004e05e2001382238004e0b4e001382d28004e0b46001385468004e0c0e001383018004e0bfe001382fd8004e0bee001385708004e0bea001383158004e0c1e001383098004e09060013805c8004e096e0013828c8004e0d36001381678004e031e001380c98004e032a001380cb8004e0332001383bc8004e0026021784398085e125a045e8021c147c0087077d0021c1a14008701850021c154c0d61001f82fd8007e0bee001f83078007e0c26001f82418007e0172001f82b68007e0a32001f85bb8007e0d36001f81678007e0a3e001f82848007e0086))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x13835c8004e050e001385e28004e048a001381238004e04820013814b8004e0b4e001382d28004e0b460013830a8004e0b3e001383088004e16aa001382ce8004e0c26) (ReplayFast.packedGroup 0 0x1383488004e179a))))
def a0 : List (Nat × Nat) := [(9,0x3880ff07983040c204e), (12,0x4b80dc03e01780a804c011), (60,0xc685540bc83cc1e00ec06082b80e006e01f00ec070026), (325,0x3880f3078030413a031), (351,0x5d02aa071023c118060828412405801f007002c011), (551,0x1c0c1f80f303e81c40da066)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f80bc8007e027e001f809e8007e1066001f83438007e003e0199857a80666127e019984ab8066604e2019984f28066612f60b14800fc183c003f0519000fc1b3c003f028d000fc15b4003f0613000fc147c003f0611000fc2d54003f0691000fc0894003f09e7000fc1c6c003f0a17000fc0a44003f079b000fc007c10250017803b8005e0c26001782b68005e0fda001783078005e0dca0017828c8005e0a3e001780098005e0c2a001782cf8005e0c22001785aa8005e0b3a001783488005e002e019983468066602ca01998303806660c06019982ff806660bf6019984158066600fe019980bc80666050a0199809f80666027a0199845480666106601998343806660e72019980ff8066603b20199857181c0202f3056d00bcc1a1402f3077f00bcc150c003d007f8140801fe026e007f8418801fe14fa007f85a9801fe0b260ad6800bc183c002f0519000bc184c002f051f000bc0a4c002f0611000bc2d54002f0615000bc04e4002f0131000bc1e94002f0ba1000bc19dc002f0aa9000bc2abc002f028d000bc0244002f0095000bc025c002f0291000bc150c002f00b1000bc02bc002f0533000bc1c6c002f0871000bc09ec002f0607000bc20bc002f0603000bc0894002f05ff000bc17ec002f082b000bc17dc002f0af5000bc005c00ff0b15003fc26d400ff06cb003fc20cc00ff0831003fc020c14b9001784f28005e0ea6001780b08005e0ba60017800b81d6a00ef08a7003bc184c00ef056d003bc1fb400ef060f003bc1b9400ef0013003bc01dc00ff007f00bcc09f402f30aed00bcc2b6c1015007f8346801fe02ca007f811a801fe0c0e007f8415801fe0c0605fe803bc05e400ef0255003bc184c00ef056d003bc1fb400ef060f003bc1b9400ef0519003bc147c00ef0013003bc142400ef0611003bc2d5400ef0691003bc202400ef0615003bc09bc00ef007f003bc006c00ef007700ccc24fc0333013900ccc04fc03330aad00ccc05940333026300ccc181c0333060300ccc17fc033305fb00ccc17dc0333083300ccc2bd403330b0b00ccc2c2403330aa500ccc1ee4033304f100ccc22dc0333083100ccc2b3c0333013700ccc000c0333005700ccc01540333064500ccc1f14033309dd00ccc21f40333079d049d405e60c26017982b6805e60fda01798307805e60dca0179828c805e60a3e01798009805e602f201998342806660efe019982a180666033201d1813e80746026201d1856d80746155201d1855780746105e01d18299821c20333068900ccc1a340333016500ccc007c03330adb00ccc181c0333028100ccc04d40333013700ccc180c0333082900ccc17fc033305fb00ccc20c40333059504d4405e6002601798142805e602720179809f805e6027a01798344805e60d1a017980b2805e60d0e01798118805e60c0e01798301805e60bfe017982fd805e6106601798105805e6039a08e6803bc08fc00ef023d003bc184c00ef056d003bc1fb400ef060f003bc1b9400ef0013003bc185400ef059f003bc184400ef0b55003bc1a4400ef007f003bc24fc00ef001b003bc0a1400ef0139003bc04fc00ef013d003bc1a3400ef0687003bc2b6c00ef0165003bc181c00ef0603003bc17fc00ef05fb003bc01dc02f305f700bcc20cc02f3026b00bcc2bd402f3059900bcc1efc02f308a300bcc074402f302130566405960cde0165831b8059616ba01658294805960a5a01658297821c200ef007f003bc095400ef060f003bc184c00ef00b9003bc09bc00ef0519003bc17ec00ef05f7003bc20cc00ef0af5003bc010c00ef08b7003bc20c400ef0019003bc04dc00ef007700b2c2aa402cb0acf00b2c09dc1159004383088010e0b3a004383488010e11c60043857181be2003f07c5000fc2aa4003f0aaf000fc2d74003f0533000fc18dc108d001b803f8006e0c1e001b83098006e0172001b82b68006e0fda001b828c8006e0a3e001b830a8006e0c22001b844a8006e0d0a001b83bf8006e0a86001b80578006e0036001f83678007e0ea6001f804a8007e02ca0018800dc01fc0037093f000dc183c0037056d000dc1b9400370611000dc04c400370135000dc04dc00370b5d000dc18dc0037066f000dc181c00370603000dc20a4003705ff000dc17ec003705f7000dc20c400370af5000dc006c003f0277000fc14cc003f0847000fc039c003f0b01000fc071c0e69001b83378006e0c0e001b83018006e0bfe001b82fd8006e0bee001b857a8006e00fe001b83078006e0c26001b805c8006e04de001b82b68006e0c22001b84e48006e0be2001b84238006e1116001b80818006e106a001b85798006e16160ba28009c1a44002708090009c184c0027060f0009c2f0c002705a30009c1694002705a70009c210c00270bc50009c0a5c002702410009c091c002702450009c2f34002706b90009c0a1c00270013000dc125c00370637000dc230c003704ad000dc12ac003704a1000dc08d400370519000dc15b40037047f000dc02e40037001d000dc1b940037001f000dc113c00370aa9000dc006c008701310021c1fb40d15001d8404800761186001d803f800760c1e001d8309800760172001d8256800760ada001d80c18007602f2001d80be800760346001d83f6800760086001d840080076009a001d809580076140e001d8235800760ef2001d84ed800760ea6001d813580076003a01998142806660e2e019985428115a008704ad0021c169c008705a50021c168c008708430021c18dc0087044f0021c1a2c0087013103a94007e0c1e001f83098007e0172001f82568007e0ada001f828f8007e1012001f84618007e0b4e001f82d28007e0b46001f84218007e0c6e001f83728007e089e001f800d8007e0fda001f83428007e0efe001f85e58007e0a66001f82a18007e02d606b4800dc01fc0037056d000dc068400370199000dc1d4400370753000dc0a0400370131000dc04dc0037068b000dc115c00370969000dc23dc0037001b000fc099c003f0ba7000fc25e408d5) (ReplayFast.packedGroup 3 0x1f83f68007e0c1e001f83728007e0026001f83088007e16aa001f83468007e02ca001f83038007e0c06001f82ff8007e0bf6001f82fb8007e003e01798140805e6026a0179809b805e6105201798418805e602f2019984198066600f60199809f80666127e0199800d8066613e60b1480bcc181c02f3060300bcc17fc02f305fb00bcc17dc02f3061500bcc167c02f3061100bcc167402f3059100bcc082402f309a900bcc1cb402f30b1500bcc2b9c02f3001b00bcc29d402f3013d041a4007e0c1e001f82b68007e0dca001f83098007e0fda001f80b28007e0c0e001f83018007e0bfe001f82fd8007e0bee001f81378007e0a32001f828f8007e0526001f83088007e0b3a001f83488007e1012))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a5000dc24e400370ba1000dc19dc0037001b00bcc2aa402f30aaf00bcc0a3402f3029100bcc150c02f3053300bcc1c6c02f3087100bcc181c02f3082f00bcc180c02f3022500bcc17fc02f305fb00bcc17dc02f3083300bcc2c5402f30af500bcc082c02f3097b00bcc28ac02f30af300bcc04141069001f800b8007e00ee001f83098007e0ada) (ReplayFast.packedGroup 1 0xbc183c002f0519000bc184c002f051f000bc004c002f0611000bc2d54002f059d000bc1a44002f0809000bc01dc002f0017000dc007c00370139000dc04c40037))))
def a1 : List (Nat × Nat) := [(9,0x1c407f83cc18204e), (11,0x1c40be05e01fe0e006082000fa07903881b80c004e), (14,0xe205e41f80f3070030410007903881b80c002f), (33,0x1c407b03b019a0c105682a413e092), (63,0x17e01dc0cf06082f816e0af04901e40e2069), (178,0xd5e0e003501980c8060)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaab006dc164401b701c5006dc2da401b707bd058e4006e0c22001b82ce8006e0d22001b84048006e0c2a001b82cf8006e042a001b81208006e0526001b84bb8006e12f6001b84ab8006e171a001b80f88006e020a001b84be8006e0d36001b848a8006e052e001b81318006e0c26001b83078006e0402001b81048006e0062001b81018006e007a001b80af8006e01e6001b80f68006e0416001b816b8006e06ce001b81a18006e069a001b800d8036e00fa00db806d80726026a01c98197807260eaa01c980e480846050a0b688105c00f40417060f0105c184c041705090105c2d64041704750105c122c0417048d0105c059c14a102098453808260c1202098302808260c02020982fe808260bf2020981e7808261312020981e980826077e020983f78082602e60b588101c14740407003103f940806092a020182488080606a602018244808060fde020180b982d6203f703a100fdc0cbc03f7045300fdc00c416f501c981498072612ee01c984048072612f601c98308807260b3a01c983488072612ae01c985c68072603e201c98082807260c2a01c982cf80726042a01c9814b8072604c601c9830980726155601c980e4807ee03c601fb828e807ee006201fb8079807ee0fe601fb823c807ee08d201fb803d824fa01e709770079c184401e7059d0079c1a4401e708090079c185401e7059f0079c085401e702970079c25ec01e701e30079c2e3401e701f10079c041401e7097d0079c245401e702630079c183c01e7003d0079c05d401e700f300fdc07b403f7007b00fdc172c03f7048100fdc0d0c03f707ef023a407b60c1e01ed80cc807b6127e01ed85ac811d201e7046d0079c0ce401e704650079c03cc134501e381db8078e075e01e3803d824fa0393091500e4c18540393080900e4c1a4403930b5100e4c16a40393069b00e4c2e340393061100e4c16740393022d00e4c247403930a8500e4c2bbc039301e300e4c0784039301dd00e4c072403db01f70599407560c2601d580188075612ee01d584048075612f601d58308807560b3a01d583488075612ae01d5828e80756051201d584be807560d3601d5848a807560c2a01d582cf80756042a01d5814b80756171a01d58131807560e6201d585aa8075603aa01ed80f6807ee0b2201fb80e8807ee153601fb82d4807ee0b5e01fb8473807ee150a01fb8577807ee03c601fb80f0807ee03ba01fb80e4807ee03ee0b3280f6c116403db045b00f6c0cbc03db045300f6c15b403db013d00f6c2dec03db0191055a407460c2a01d182c8807460f8e01d080eac11b403ab046900eac11bc03ab0ba500eac1fcc03ab056d00eac0644156901d1830880746122a01d184bb807460b3a01d1834880746101201d1830a807460b3e01d1810a807460e6201d185aa807460d3601d185c6807460b2201d185b4807460e0601d1854b8074615de01d180f08074603ee07c08082c0a24020b09770082c229c020b06090082c1814020b06010082c17f4020b05f90082c25ec020b097d0082c1a6c020b06110082c1674020b06910082c2024020b06150082c167c020b02150082c0a5c020b0b8d0082c098c020b06d10082c184c020b05150082c095c020b01d10082c0754020b04f10082c0b5c020b03430082c2644020b007b0082c01f4020b0a2b0082c0ce4020b032f0082c0d4c020b05910082c2b14020b0a9b0082c1f1c020b05b10082c2da4020b02850082c08e4020b07030082c0da4020b0a970082c2ad4020b010500f6c094403db019104ef4075612ee01d58308807560b3a01d5834880756101201d5830a807560b3e01d5810a80756052e01d584be8075612f601d580e88075604ae01d5814480756114e01d58304807560c0a01d58300807560bfa01d582fc807560d3601d5848a807560da201d5816f80756076e01d584c58075615e601d5803d8075600fa01d58515807560c7601d5831c807560b2201d5856280756153601d583e3807560b6201d585b480756047201d58381807560e6201d583d980756046e01d58101807560b4201d583da8084203a308a700e8c182403a3060500e8c180403a305fd00e8c17e403a3019900e8c13c403a303b700e8c24fc131501998453806660c1201998302806660c02019982fe806660bf2019981a180666127e099080bcc0d6402f304f101e34052e0d7a0bbe80a4c1b64029301f100a4c07bc0293099700a4c13c41325011b81318046e0a3e011b85858046e1612011b807c8046e09e2011b801a81cfa01ab011b0432401de0bf600778415801de13ca007782fb801de1066007784da82c52003f060f000fc1844003f0519000fc1e94003f0097000fc0244003f028d000fc04c4003f0aaf000fc2aa4003f056d000fc248c003f0139000fc0a1c003f0615000fc167c003f0691000fc184c003f051f000fc1bac003f0293000fc2e84003f0677000fc14cc003f0291000fc150c003f00b1000fc02bc003f0871000fc1ad4003f0847000fc181c003f0637000fc180c003f0867000fc17fc003f060d000fc17ec003f071b000fc007c00ef07b1003bc052400ef00d5003bc20ac00ef007700a5c20cc029708a900a5c1ce4029701ff00a5c26d402970a9100a5c2d0c0297070f00a5c07ec029701ed02f3401de0bf6007782fb801de04fa00778308801de0b3a00778375801de14a6007784f2801de01060077858a801de10620077835e82efa003f027b000fc21c4003f0607000fc180c003f05ff000fc17ec003f05f7000fc211c003f0637000fc219c003f060d000fc1ad4003f0551000fc153c003f054d000fc09f4003f060f000fc184c003f0509000fc20bc003f0225000fc2bd4003f001b000fc1e14003f014b000fc1964003f04ef000fc133c003f04d1000fc007c00ef0507003bc190c00ef0647003bc1d6c00ef0b4f03c34007e1056001f82fd8007e0c2a001f82cf8007e0d22001f84198007e1152001f858f8007e03fe001f85488007e171a001f82bc8007e0b2e001f85458007e03ce07b6800dc01bc127d) (ReplayFast.packedGroup 3 0xf380f8803ce12fa00f3800d803ce01b600f3837a803ce048200f38149803ce12f600f384ab803ce020a00f3848a803ce00fa00f380cc803ce03c600f38555803ce038a00f280f1c25ec03c7097d00f1c245403c70b8d00f1c098c03c7061100f1c167403c7069100f1c202403c7061500f1c167c03c7021500f1c25dc03c7060f00f1c184c03c7050900f1c0e8403c7045900f1c173403c701fb00f1c00c403c70167052840726038a00f280ccc01ec0333060f00ccc184c0333050900ccc078c0333046d00ccc11a40333047100ccc00c40333020300ccc059c14a100f38308803ce0f8200f385b4803ce03f20b1c806dc0b5c01b70343006dc066401b7007b006dc01f401b70339006dc0cbc01b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91500ccc2e340333026300ccc18540333059f00ccc0854033305cb00ccc12040333082b00ccc0edc0333047900ccc17fc0333003100ccc080c0333060300ccc00f40333004100ccc181c03330a9900ccc26cc0f5900f385c6803ce04c600f38308803ce0b3a00f384bb803ce0d2200f38404803ce0c2a00f382cf803ce042a00f3814b803ce0d36) (ReplayFast.packedGroup 1 0x333097700ccc20240333097b00ccc18440333059d00ccc1a440333095700ccc184c0333060f00ccc02ec0333))))
def a2 : List (Nat × Nat) := [(13,0x3880fd06403041600ae04881c40c001f), (15,0xe205f02f00e006082000fa07903881bc0ca060), (59,0xc681c407e03c817009203880c405c02c), (106,0x8f016c09e03e010007c02c011), (109,0x7101fa0f207003241700b0057027813009104001c40c0018), (121,0x7101fa0c105802b812207103000c405e01f), (130,0x1c406082c015c09e04881c40c0015), (141,0x5d008e030414209203e816c07601e), (164,0xba40c105f02e01600a104f810002a010), (165,0xff07903901820b705782a4124091), (188,0x38019c09c04c018009c015), (204,0x7101820b005702440f8060017007c032014), (228,0x7101fa0f207203241700b005682a4124091), (232,0x7101f80f007203301820b005702b4152091), (234,0x1c407e03041600ae04881c40c002c014007c03a014), (257,0x47009a03b010007c03a014)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d58481807560f2601d582a0807560bbe01d5801f80756016e01d583a1807560bda01d584768075604d601d584658116a0333060f00ccc008c0333061300ccc00c4033300bb00ccc26ec0333051700ccc00f40333004100ccc1d0c033307ad00ccc1d3c0333024d00ccc15040333054700ccc094c033308c100ccc2ee4033308ed022d403ce0c2200f385aa803ce0d3600f38475803ce101200f3830a803ce0b3e00f384eb803ce12fa00f385c6803ce03e200f3848a803ce0b3a00f38348803ce042a00f3814b803ce04c600f384bb803ce0c2600f3807980666033201d5830e80756088a01d5817580756094601d582368075610ce01d5809f807560c6e01d58502807560cde01d58303807560c0601d582ff807560bf601d582fb8075615c201d582fa807560c5601d580e880756108e01d580c38075601f201d58440807560322071c80e8c183c03a3002300e8c184c03a3003100e8c02ec03a3051700e8c074403ab003d00eac00fc03ab009b00eac1f0c03ab090300eac1d3c03ab067500eac137c0d6501d1830780746004601d1830980746006201d1805d807460a2e01d1828480746101e01d183a180746141a01d182f1807460a7601d182ec80746013e01d1804c80746001608b280ccc183c0333097700ccc2e340333026300ccc18440333059d00ccc1a440333080900ccc18540333059f00ccc08540333029700ccc2454033301f100ccc275c03330b5500ccc1a6c033308eb00ccc03cc0333002300ccc184c0333003100ccc145c0333051d00ccc14240333056d00ccc2b2c0333093d00ccc040c0333084700ccc21c40333063700ccc181c0333060300ccc17fc033305fb00ccc20cc0333001f00ccc005c0333018f00ccc192c0333074300ccc09940333050300ccc09340333073b04184005e10120017830a8005e0b3e001783088005e13ae001785bb8005e027e001782ce8005e0d220017810a8005e052e0017844a8005e0c2e0016800fc183c003f0517000fc184c003f0509000fc1844003f0173000fc1934003f0743000fc0994003f0503000fc0934003f073b04184005e10120017830a8005e0b3e001783088005e13ae001785bb8005e0c26001782ce8005e0d220017810a8005e052e001782b68005e0fda001783078005e0176001785c68005e04c6001784bb8005e0a12001783728005e0d060017800f8005e0a0e0017800b806660c8605e48082c04fc020b056d0082c184c020b060f0082c02ec020b02950082c1844020b059d0082c1a44020b08090082c1854020b059f0082c0854020b02970082c2e34020b02630082c25dc020b05090082c0104020b01750082c0644020b063f0082c1794020b06e50082c1fb4020b08950082c141c020b067d000b4040e0c26010383078040e15320103801e81ffa01e706130079c147401e7060f0079c142401e706110079c10ac01e70af50079c109c01e703ff0079c15b401e70acb0079c17dc01e7013f0079c24f401e705fb0079c17fc01e706030079c181c01e708710079c03b401e70b9b04de4036e12f600db84be8036e171a00db80f88036e0d3600db848a8036e0c2200db82ce8036e0d2200db84048036e0c2a00db82cf8036e042a00db814b8036e04c600db84bb8036e0c1e00db83098036e0a1200db80828036e01b600f38215803ce085a00f3857a803ce063200f381c5803ce085200f3828f803ce118a00f382b6803ce159600f3849e803ce0bee00f3830b803ce085e00f382fd803ce13ae00f382ff803ce084e00f38301803ce0c0e00f38337803ce10e200f3831b803ce01da00f38081803ce173600f38409803ce11b600f38058803ce0dca00f380ba8268201b70105006dc25ec01b7097d006dc245401b70611006dc167401b70691006dc202401b70615006dc167c01b70215006dc0a5c01b70b8d006dc098c01b70977006dc184c01b7060f006dc02ec01b70957006dc036c01e701d10079c078c01e708c50079c182c01e704930079c0f4401e704b10079c219c01e702030079c00c401e706370079c00f401e700410079c2a6401e70a7103d64036e12ee00db84048036e12f600db83088036e0b3a00db83488036e12ae00db80828036e114e00db83048036e0c0a00db83008036e0bfa00db82fc8036e12fa00db848a8036e0c2a00db82cf8036e042a00db814b8036e171a00db81318036e0c2600db83078036e052a00db84eb8036e033200db806d803ce01e601d5849f8075600f601d5803e8075603aa01f981e7807e6131201f981e8807e6077e01f985ac807e602e6066a8082c25ec020b097d0082c2e34020b01f10082c098c020b09770082c1854020b059f0082c2024020b06110082c041403f301ed00fcc275c03f303cb00fcc13c406c501ed80f1807b609e201ed81e9807b6118a03d080f1c0da403c708c501b5407460c2601d1830780746096a01d181b58074607a601d1830680746096601d1824a807460ada01d1856580746040601d1843380746127a01d1801e807460c6e01d1854c8211a0333061300ccc183c033304a300ccc2ddc033304a500ccc0f2c0333048f00ccc0d8c0333063700ccc15b403330acb00ccc080c0333093d00ccc00f403330a9904234036e12ee00db84048036e12f600db83088036e0b3a00db83488036e12ae00db85c68036e03e200db848a8036e0c2a00db82cf8036e042a00db814b8036e04c600db83098036e051200db80828036e0e6200db814a8036e01e600db806d824fa01e702970079c172c01e704810079c0edc01e704790079c15b401e7013d0079c080c01e70191055a4036e171a00db80f88036e020a00db81448036e12ee00db84048036e12f600db83088036e0b3a00db83488036e12ae00db803d8036e00fa00db80ea8036e075e00db81d08036e155601d0800dc2e34003701f1000dc04140037097d000dc1a6c00370611000dc167400370691000dc202400370615000dc167c00370215000dc0a5c00370977000dc0a4c0037001b006dc036c01e701990079c03cc127d) (ReplayFast.packedGroup 4 0x17810a8005e052e001781318005e0c26001783078005e0a3a0017800f8005e06ce001781b18005e1602001781928005e131e001784c88005e06d20017819c8005e0a32001782b68005e0bee0017805d8005e00620017809f8005e127a001782fd8005e140a001782ff8005e0c06001783038005e0cde001784388005e0c6e001780158005e020a001783a08005e0f86001780058005e0d660017800b8075602ee01d580bf807560e9e01d5826f819d2002f060f000bc00ac002f0613000bc02ec002f0519000bc1844002f059d000bc1a44002f0809000bc1854002f059f000bc0854002f0297000bc2e34002f0263000bc005c03ab09c900eac064c0bc500f38307803ce0a3200f380b9803ce031e0016800fc184c003f051d000fc1844003f0b55000fc036c003f069b000fc23ac003f0809000fc1854003f059f000fc275c003f0295000fc25f4003f0b8d000fc07c4003f0915000fc1674003f0691000fc0854003f0297000fc098c003f0977000fc183c003f0509000fc145c003f00f3000fc176c003f060b000fc1294003f09bb000fc12c4003f046f000fc008c003f0867000fc0744003f0637000fc19bc003f0607000fc180c003f05ff000fc17ec003f0199000fc211c003f0571000fc03b4003f0a99000fc007c03ab076500eac190403ab028100eac04dc03ab026500eac2d4c08b501998307806660046019983098066600620199805d8066613760199828b806660a3a019980cc807560f9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1782cf8005e13ae001781378005e12ee001784538005e0c12001783028005e0c02001782fe8005e0bf2001784be8005e171a001780f88005e122a001782ce8005e0d22) (ReplayFast.packedGroup 0 0x5e0c22001785aa8005e01b60017834d8005e11d6001784048005e0c2a))))
def a3 : List (Nat × Nat) := [(11,0x1c407f83f01820b0048818003a014), (13,0x1c407e83041600ae04881c40c001f), (109,0x7101f80c105802b8122060), (121,0x38187102320ff079030416007d03c818007802d00f806802c014), (129,0xe201f40f2055010007c03a019), (204,0x1c407e03c81c00b8057824812207c030016c05a02000f8074032014), (232,0xaa81c404c015c05a02000f8074032014), (241,0xe203f81f80e004c0180040018), (246,0x1c407f03f01c009c04c0180040015)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10100f6c13dc03db003100f6c18ac03db01d500f6c213c03db074f00f6c179403db027b00f6c094c03db06d300f6c18cc03db063d00f6c08d403db06bb00f6c17a403db020f00f6c08340e3501d5828a807560a1a01d58309807560c1e01d580bb80756032601d58372807560fda01d5836f8075617420b5c807cc184c01f3060f007cc02ec01f30b8d007cc098c01f308c5007cc145401f3097b007cc245401f30611007cc167401f30691007cc202401f30615007cc167c01f30215007cc0a5c01f304f5007cc13c401f30023007cc2bcc01f306c3007cc17dc01f305fb007cc17fc01f30603007cc181c01f30199007cc2bec01f30819007cc183401f3061d007cc275c01f300f905bb40666138a019980c98214201f3097b007cc13c401f30af3007cc17dc01f305fb007cc17fc01f30603007cc181c01f3060f007cc008c01f304f3007cc13d401f30b8d007cc098c01f306f5007cc184c01f300bb007cc145401f304ef007cc142c01f3069b007cc184401f3059d007cc1a4401f30809007cc185401f3059f007cc085401f30297007cc142401f300f1007cc036c01f30851007cc00ec01f3085d007cc206401f30037007cc02c401f30609007cc25d401f30605007cc180401f305fd007cc17e401f30adf007cc18c401f3062b007cc1acc01f300f3007cc03e40333056900ccc2ebc0333017300ccc05fc03330ac300ccc136c013100f9827a803e610ba00f98304803e60c0a00f98300803e60bfa00f982fb803e60bf600f982ff803e60c0600f98303803e6103200f984ba803e601e200f9828a803e609de00f98285803e60a1a00f98308803e60c1e00f9830b803e6166a00f980c7803e6034600f9851a803e6149e00f984e6803e6049a00f98476803e6050200f98098803e60c4600f9831c803e60cc200f98555803e60e5e00f9814181a3a01e7060f0079c184c01e705090079c04ac01e701690079c013c14ad00db80788036e0c2600db83088036e0c1e00db801f8036e02ee00db80c98036e149e00db83728036e175e00db84e28036e0fda00db80988036e0ad200db85ae8206200770af3001dc17dc007705fb001dc17fc00770603001dc181c0077060f001dc008c007706f5001dc184c007700bb001dc185400770611001dc2364007707ad001dc1d3c007705e5001dc18240077027b001dc26b400770253001dc18cc00770605001dc25d400770601001dc17f4007705f9001dc2b7c00770631001dc18ac007706d3001dc18f400770235001dc1aec007705e9001dc083c0077020d038d4005e12f6001784be8005e171a001780f88005e0d360017848a8005e0c22001782ce8005e0d22001784048005e0c2a001782cf8005e042a0017814b8005e04c6001784bb8005e0c26001783078005e114e001783048005e0c0a001783008005e0bfa001782fc8005e01b60017800b800ee0a1a003b8285800ee0a22003b828a800ee03da003b85aa800ee13ae003b8475800ee007600f381e7803ce079600f384c4803ce079a00f384c5803ce15e600f381cb803ce07a200f381d7803ce09ea00f3830b803ce017600f38011803ce0bee00f3856f803ce027e00f382fd803ce136200f382ff803ce0c0600f38303803ce0cde00f3831b803ce01e600f98438803e6030e00f9801c803e60efe00f98514803e6032600f98135803e60bbe00f98465803e60a8200f9853280e8201e7013f0079c183c01e700230079c184c01e700bb0079c185401e7016b0079c039c01e709250079c041401e706670079c05cc01e7017b0079c05fc01e700b10079c02bc01e707f70079c1dac01e706750079c1d3c01e704e50459400ee0a2a003b8288800ee0a16003b8286800ee114e003b8304800ee0c0a003b8300800ee0bfa003b82fc800ee122a003b830a800ee0c26003b8307800ee09e2003b827c800ee06ce003b81b1800ee1602003b84c7800ee06ca003b84c8800ee06d2003b819c800ee0bee003b830b800ee0176003b8018800ee027e003b82fd800ee0bfe003b8301800ee0c0e003b8337800ee0c6e003b8079800ee10e2003b80b5800ee01f2003b8057800ee020a003b82f1800ee1392003b80bd800ee0346003b83b5800ee007606848082c05dc020b019304b5403e60a2a00f98285803e60a1a00f983bf803e60cce00f980c98178a01e706130079c03e401e7094f0079c299401e7026b0079c232c0c710017806d8005e12f6001784be8005e171a001780f88005e0d360017848a8005e0c22001782ce8005e0d22001784048005e0c2a001782cf8005e042a0017814b8005e04c6001784bb8005e0c1e0017800b803ce03c600f3837a803ce0a2e00f384da803ce01e601058082806660c160199825a80666085a019984dd806660962019982378066610ce019980b3806660046019980e880666033201d5831b80756108e01d582b88075601da0a588082c184c020b08c50082c2bdc020b04b30082c10bc020b060d0082c11c4020b01d10082c15b4020b01030082c219c020b093d0082c18dc108d00f381e9803ce118a03d0800bc036c002f0977000bc229c002f0609000bc1814002f0601000bc17f4002f05f9000bc25ec002f097d000bc2e34002f01f1000bc1a6c002f0915000bc1844002f059d000bc1a44002f0809000bc1854002f059f000bc0854002f0297000bc098c002f060f000bc184c002f0509000bc2d54002f09d7000bc23ac002f00170079c0f3c01e703cb0079c262401e7098b0079c2bcc01e703d10079c0ebc01e705190079c15b401e70acb0079c008c01e705f70079c147c01e7013f0079c17ec01e705ff0079c180c01e706070079c19bc01e706370079c007c01e706e50079c041401e708710079c03b401e70a990079c2e6c01e700f300eac02c40efd01058309804160a3e010583078041601760105828480416030e0105801c804160efe01058514804160c960105802e804160a0e0a16800fc184c003f051f000fc15b4003f060f000fc05cc003f01a3000fc2a64003f077f000fc061c10e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4ef00eac142c03ab050d00eac25ec03ab097d00eac1a6c03ab091500eac184403ab059d00eac1a4403ab080900eac185403ab059f00eac085403ab029700eac07b403ab052900eac03ec03ab053700eac13e403ab04fb00eac185c03ab098900eac209c03ab030d00eac0b5403ab030900eac17e403ab062b00eac275c03ab05fd00eac0c1403ab060100eac181403ab060900eac1b1c03ab01d500fcc07e403f7003700fdc02b403f700b100fdc1acc03f708d300fdc258c03f700f300fdc065c03f701a300fdc037c03f708d700fdc2aa403f702ff00fdc0a0403f7013700fdc056403f7083f00fdc1db403f701c500fdc2d34108101f984c4807e60bf201f982fe807e60c0201f98302807e60c1201f98363807e605aa01f98462807e6061a01f98309807e60c1e01f9805d807e60c2201f983a7807e60bca01f98369807e6060201f9841e807e6136a01f9811a807e60d9601f9817d807e614ca02f880f6c184c03db0b8d00f6c098c03db061100f6c167403db069100f6c202403db061500f6c167c03db021500f6c0a5c03db051500f6c183c03db00bb00f6c066403db097d00f6c03e403db0b0100f6c17dc03db05fb00f6c17fc03db060300f6c181c03db06c100f6c231403db04ef00f6c25ec03db091500f6c260c03db085d00f6c2bec03db081900f6c182403db060d00f6c187403db097500f6c181403db09d700f6c180403db0b7700f6c17f403db05f900f6c2b7c03db098900f6c18bc03db) (ReplayFast.packedGroup 1 0xeac03e403ab061300eac183c03ab00bb00eac2e3403ab026300eac231403ab051500eac144403ab))))
def a4 : List (Nat × Nat) := [(11,0x3880fc06082c0122060), (15,0x6af0e205e41c008003e81e40d806002b008003e019), (29,0x71023c0ff05f02c013806102a008003e01c00d0064024004), (109,0x6af0e2047c10007d03c81d00e206102b0150040019), (121,0x1c404001e40e807103380f802c007), (124,0x3880c105802440fa06102b007c032015), (130,0x756381847c0fa07903b01c4076038), (204,0x10007d03a01840b603e01d808003e016), (234,0x3880c105802440fa06102b007c02c015)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d0029c027c00a701290029c058400a701930029c1bcc00a709ef0029c1ddc00a707ed0029c093400a702790029c09cc00a700d70029c037c00a703c90029c188c00a701d50029c025400a707cf0029c158c00a707230029c222400a706c90029c02fc00a7014d0029c1e2c00a7005300f6c011403db005100f6c1f4403db078505404075615e601d582fb807560bf601d582ff807560c0601d58303807560cde01d5829680756122a01d5830e807560c3601d583088075616aa01d5830780756005601d5830980756017601d5828a807560a2201d58285807560a1a01d58284807560c2a01d5844880756013201d58444807560d9201d5814680756119e01d5813e80756052201d580578075616da01d5856d807560e3601d5810c8075603aa01ed8128807b6039a01ed83b580eca03ab071300eac08740e4100f984bd803e609e200f98579803e60bee00f982fd803e60bfe00f98301803e60c0e00f9828a803e6171a00f98131803e6022a00f98286803e6018600f98498803e6122a00f981e2803e601ca00f98279803e60a5a00f9834d803e60c3a00f9830d803e610ce00f98307803e6005600f9813a803e60a5600f98292803e60c2600f9805d803e60a1600f984be803e603e200f98284803e60c2a00f98359803e6049600f9835f803e601f201d580ea807b6112201ed804c807b6111201ed8146807b603da01f9845e807e6007e01f980c7807e6103601f980588233a03db097b00f6c2bcc03db05f700f6c17ec03db05ff00f6c180c03db060700f6c19bc03db091500f6c187403db086700f6c1b1c03db060900f6c181403db060100f6c17f403db061300f6c183c03db00bb00f6c1a6c03db061100f6c167403db069100f6c202403db061500f6c167c03db021500f6c0a5c03db0b8d00f6c098c03db0a6700f6c289c03db006d00f6c064c03db024d00f6c23b403db07ed00f6c18e403db06c900f6c2edc03db0b4500f6c0ecc03db067101dd40756013601d5804f80756117a0758807cc137c01f304db05134030e171a00c381318030e118a00c384bd8030e12fa00c3848a8030e04aa00c383088030e0b3a00c383488030e101200c3830a8030e0b3e00c3810a8030e052e00c385978030e0c1200c383028030e0c0200c382fe8030e0bf200c38061803e603f600f98278803e607ae00f984bf80f8a0187060f0061c00ac018701150061c184c018700bb0061c1454018704ef0061c142c018705090061c270c01870a5f0061c05ac018700e30061c05cc018701770061c05fc018707e50061c0404018707af0061c206c018707590061c0264018700d30061c2624018700370061c1384018704ff0061c13cc018706f30061c19fc0187064f0061c030c01f3004503c5401860c2600618307801860176006185c68018604c600618462801860a2a0061800b8018612f6006184be801860c22006182ce801860d2200618404801860c2a006182cf80186042a0061814b8018601f200618580801860bee006182fd801860bfe00618301801860c0e006180ea80186012e00618049801860052006180f68018603f200618597801860c1200618302801860c02006182fe801860bf2006184c48018609ee006180fd801860dd6006180308080613ae020185bb8080613d20201840c808060d66020184ea80806129e020182748215200c30b010030c17dc00c305fb0030c17fc00c306030030c181c00c306c10030c184c00c3060f0030c02ec00c308c50030c183400c303790030c2be400c30afb0030c2e7c00c306b30030c0184129d01fb848a807ee06de01fb84bf80dfa03f3001700fcc184c03f3060f00fcc02ec03f300f900fcc184403f301d500fcc025c03f3009300fcc07b403f3002900fcc25f403f30b0100fcc17dc03f305fb00fcc17fc03f3060300fcc181c03f306c100fcc145403f304ef00fcc143403f3097b00fcc245403f3059d00fcc1a4403f3080900fcc185403f3059f00fcc085403f3029700fcc2e3403f3026300fcc25dc03f3028900fcc1cc403f301f900fdc187403f7030900fdc0ca403f7086700fdc2bec03f7010100fdc13dc03f7003100fdc26b403f7018700fdc271403f709d500fdc253c03f7085500fdc1eac03f70a3b00fdc1f6c03f70b9900fdc13a403f700d700fdc19440e4d01f98309807e60c1e01f9805d807e601f201f98308807e603aa01f9804b807e6012601f980f6807e612fa01f98580807e60bee01f982fd807e60bfe01f98301807e60c0e01f9828a807e60a1601f98286807e612f601f9834d807e60b3a01f98348807e6101201f9830a807e60b3e01f9810a807e6052e01f985c6807e604c601f980fc807ee0c1201fb8302807ee0c0201fb82fe807ee0bf201fb84c4807ee020201fb85a4807ee0c4601fb80fd80806138a0201836f808060d0a0201840c808060c2e0201814280806027e0201809e8080611ae0201831d808060c5a0201813f80806039a08e680fdc17f403f7061100fdc2d5403f705f700fdc144403f7050b00fdc1a6c03f7059d00fdc1a4403f7080900fdc185403f7059f00fdc085403f7029700fdc184c03f7019700fdc068c03f706cf00fdc0a0403f7013700fdc18e403f70aab00fdc071403f70b4d00fdc052c03f7063b00fdc18f403f7013f03ca407e60c2601f98307807e6017601f9828a807e60a1601f98286807e610ba01f9807a807e6030e01f984e2807e6022201f9801c807e6033601f980d1807e60fb601f982f6807e60dca01f983d2807e60aca08f480f6c2e3403db026300f6c231403db051500f6c143403db097b00f6c25f403db069b00f6c245403db061100f6c167403db069100f6c202403db061500f6c167c03db021500f6c0a5c03db061300f6c183c03db00fb00f6c14dc03db04f900f6c262403db030d00f6c0b5403db030900f6c17e403db09d700f6c2ebc03db030500f6c060403db017d00f6c068c03db077300f6c200c03db077d00f6c04fc03db015700f6c053c03db00af00f6c210403db05c300f6c26d41079) (ReplayFast.packedGroup 3 0x5381288014e0a760053831d8014e0df20053804c8014e136a08b4801dc24540077061d001dc219c007706c7001dc182400770605001dc1804007705fd001dc17e40077052d001dc1a6c0077061b001dc184400770b55001dc145400770b8d001dc098c00770115001dc1434007700c3001dc24c40077060f001dc00ac00770525001dc231400770511001dc13bc0077097b001dc09540077059d001dc1a4400770809001dc18540077059f001dc085400770297001dc184c007704f1001dc13cc007700e5001dc2bcc00770399001dc0f14007705f7001dc2b7c007705fb001dc18c4007705ff001dc18ac00770603001dc181c0077066f001dc03e4007704cd001dc00dc0077003b0029c00fc00a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b848a800ee0b3a003b8348800ee1012003b830a800ee0b3e003b810a800ee052e003b85c6800ee04c6003b8284800ee0c3a003b8433800ee0d8e003b8304800ee0c0a003b8300800ee0bfa003b82fc800ee0076005385808014e1312005380808014e1656005380208014e013e005380948014e11de005384ef8014e128a005381428014e027e) (ReplayFast.packedGroup 1 0x3b8308800ee16aa003b8061800ee0c1e003b8015800ee022a003b8309800ee0176003b8285800ee12f6003b84be800ee0d36))))
def a5 : List (Nat × Nat) := [(29,0x7101fe0c105802440fa078030815c03e015), (48,0x1c407e030416009103e815803e015), (97,0x3880c105802440fa070030815c03e015), (253,0xe2030413009103f01e00e0018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6150071c167c01c706110071c275c01c703710071c13dc01c704f90071c07c401c7097b0071c014c01c705150071c142c01c7050d0071c005c01c7069b0071c167401c706910071c085401c702970071c273401c7034f0071c088401c700c30071c18f401c709b50071c08d401c701d70071c18ec01c706cb0071c17a401c7091b0071c0cd401c702670071c070401c701370071c020c01c70abb0071c094412a900c383078030e0dca00c383098030e006200c3805d8030e10ce00c383088030e149600c383698030e150e00c3805b8030e0bda00c3805f8030e012a00c383d28030e0f0600c38071823ea017f074d005fc01bc0ead004585c68011603e2004584be8011612f60045801d801160c1600458433801160d8e00458304801160c0a00458300801160bfa004582fc8011600a60045800b8011609f200458278801161602004582fb801160bf6004582ff801160c060045830380116135a004583378011604c6004584868011609de004581958011615be00458317801160c5600458404801160c2a004582cf801160c22004584eb8011606e20045827b801160d3600458022802fe0c3600bf828a802fe0a2200bf82ce802fe0d2200bf810a802fe052e00bf8309802fe0c1e00bf8135802fe00c200bf831e802fe153a00bf802d802fe149a00bf802f802fe025200bf80bb802fe067e00bf83d4802fe0dca00bf81aa802fe0d9200bf84cf802fe026200bf819a802fe00fa09e08022c0f7c008b04f101bb400ee002e003b84bd800ee12fa003b85c6800ee03e2003b834d800ee122a003b8131800ee118a003b801d8011600a6004582fc801160bfa00458300801160c0a00458304801160d8e004583738011610ce0045830680116153e0045837580116171a004580f88011612fa004584bd8011600a200458029801160bf2004582fe801160c0200458302801160c1200458474801160d8e0045828a801160a2200458285801160d3600458308801160b3a004583488011610120045830a801160b3e0045810a80116052e00458131801160c26004583078011613ae0045847e80116008a00bf842e802fe01ea00bf84e2802fe032200bf80ca802fe033e00bf80cb802fe034600bf8470802fe0dca00bf841c802fe11ae00bf8061802fe01f200bf841e802fe027200bf802f802fe11ea00bf8098802fe0eca00bf8078802fe05ee00bf805f8053604a20b8e809cc1454027309c5009cc066c0273019f009cc061c027300f5009cc14340273094f009cc17b4027302f7009cc1524027300f103ba403e60a2200f98286803e60c2200f984da803e6046a00f98030803e6108200f98365803e604d600f983b6803e60106083e8061c17e4018706130061c18440187060f0061c02e4018700910061c20f4018706cf0061c08d4018701370061c1b2c107d00bf8404802fe0c2a00bf82cf802fe0c2200bf84eb802fe0bf200bf82fe802fe0c0200bf8302802fe0c1200bf847e802fe12fa00bf85c6802fe03e200bf8348802fe0c2600bf8307802fe04d600bf8030802fe107a00bf846e802fe00be00bf8420802fe11ea00bf845f802fe026200bf8187802fe00fa09e08030c08d400c301d7035d4014609f20051827a80bda008b08090022c1854008b059f0022c1844008b09d70022c2e34008b01f10022c25f4008b097b0022c014c008b05f90022c17f4008b06010022c1814008b06090022c23f4008b09150022c1674008b06910022c0854008b02970022c098c008b060f0022c270c008b01810022c011400a309510028c009c05ed0045834d801160a2a004585c68011603e2004584be8011612f600458029801160dd60045848a801160c1e004584e1801160346004580288011602fe004580b5801160a1600458309801160a12004580228026200a305f90028c185400a306130028c183c00a300b90028c02ac00a3083d0028c1e4400a309b5042040116122a00458307801161386004580d1801160c2600458308801160b3a004583488011610120045830a801160b3e0045810a80116052e0045828a801160fda004580bf8011602fa004580c0801160306004580b9801160d3600458296801160c2e00458071801160a5600458292801160dd6004585c68011603e2004584be8011612f600458029801160bf2004582fe801160c02004583028011604c600458462801160a160045812a8011604ce0045804680116008a00518089801461072005180308014612960051817b801460de600518028802fe11be00bf8505802fe107a00bf841f802fe046a05ea8028c17e400a305fd0028c180400a306050028c182400a306c70028c1a6c00a309af0028c235c00a3027d0028c04c400a307550028c16ec00a3006f0028c0144017f083d005fc20fc017f06bd05df401860c260061828a801860fda006182fc801860bfa00618300801860c0a00618304801860a1600618286801860c2a0061808f801860efa006185d0801860d0a0061805780186027e006180ab801861082006184da80186107a00618472826ba00a7098b0029c13c413210045827f801160302004580c18011602e6004580718011602d600458296801160a2a00458288801160a16004583d780116128a004583f28011601ae0045806f8011605ee004582b18011609c6004583918011609e60045837980116017e004580a6801160cba004583c58011602620045809c80116008a005380288014e0fce005383c282a0200770515001dc142c0077050d001dc005c00770915001dc18440077059d001dc1a4400770809001dc18540077059f001dc085400770297001dc2e3400770263001dc25dc0077060f001dc184c00770509001dc02ec00770061001dc14b400770115001dc00ac007700c3001dc0a2400770731001dc00ec00a709c30029c05ac00a700e30029c05dc00a7017f0029c068c00a707e50029c1ebc00a700990029c206c00a707590029c1fb400a700d30029c158c00a700df0029c13fc00a704e30029c02c400a707230029c19dc0cb9) (ReplayFast.packedGroup 3 0x15807180056008a001583198005601ae0015800a803e601ee00f9857d803e610ae00f980b582042002b09ad000ac184c002b060f000ac02ec002b0a5f000ac173c002b0819000ac04a4002b0851000ac2154002b0029000ac00540d6500e384d68038e0c2600e380188038e0c1e00e3805d8038e02ea00e380bb8038e165600e3840d8038e128200e380148038e103200e383598038e09ca0b8e8022c011401c7097d0071c13c401c70b010071c17dc01c705fb0071c17fc01c706030071c181c01c70b8d0071c098c01c7003b0071c243401c704ef0071c182c01c708670071c1b1c01c706090071c181401c706010071c17f401c705f90071c0cac01c70adf0071c18bc01c7062b0071c202401c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x158304800560c0a00158300800560bfa001582fc8005600a60015813180056121a0015828a8005609de0015800b80056122a001582ce800560d220015810a80056052e001583078005609e20015827c8005609ee00158580800560d82001581958005606e2001582fb8005615be001582fd800560c5e001582ff800560c5600158301800560c0e) (ReplayFast.packedGroup 1 0x5610120015830a800560b3e001583088005613ae001585c68005603e2001584be8005612f60015801d800560c1600158433800560d8e))))
def a6 : List (Nat × Nat) := [(10,0x1c407f83f01820b004881e403a015), (29,0x7101f80c105802440fa015), (40,0x13c09c04c015403c015), (41,0xba409e04e026003c015), (48,0x3fc19e0be05802bc154091), (95,0x4b80e203e01780a804c00e), (97,0x1da8d5e5540e205e010007903a01c40c205401e00e005e02a010007c03a004), (113,0x1c08d5e5540e205e40c2054010007c03a004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d82b6801360c1e004d805d801360332004d828f801360a32004d84bd8013615e6004d82fb801360bf6004d82ff801360c06004d830380136002a004d84be801360a12004d8026806fe037e01d5856580756139601d585cd8075614b201d5840c8075602e601d583f6807560ad201d585ae8075602620aa880dfc1844037f059d00dfc2e34037f069100dfc2024037f061500dfc167c037f021500dfc0a5c037f097d00dfc25ec037f001500dfc184c037f014d00dfc147c037f056d00dfc183c037f00bb00dfc0134037f019500dfc1464037f001700dfc1a6c037f026300dfc1424037f098900dfc0c1c037f05f900dfc0704037f061700dfc17f4037f060100dfc1814037f060900dfc1b1c037f08d900dfc02c41669004d8307801360a32004d83758013604c6004d8309801360a12004d80958013602d2004d8372801361416004d852b8013614b2004d83268013605f2004d813380136009a01bf8132806fe0e1201bf817e806fe037e01d580dd8075603be01d5859482b4a032b080900cac1854032b059f00cac1844032b0b8d00cac098c032b014d00cac2314032b059d00cac1a44032b021500cac0a5c032b069b00cac25f4032b097b00cac005c032b001500cac055c032b060d00cac275c032b061300cac183c032b00bb00cac15b4032b051f00cac1464032b050900cac14a4032b00fb00cac03a4032b061700cac065403ab09cb00eac262403ab030500eac17e403ab05fd00eac180403ab060500eac182403ab06c700eac070403ab080300eac236c03ab013d00eac04fc03ab027f00eac282c03ab083700eac210403ab0b13041f407060bf201c182fe807060c0201c182b680706034601c1832580706155201c184df8070604ca01c1814080706026e01c1841d807061352083e80cac03a4032b00fb00cac15b4032b061300cac147c032b060f00cac1464032b06eb00cac1424032b012500cac05cc032b018f00cac1f54032b077300cac2aa4032b080300cac234c032b0ab100cac2e5c032b015500cac06141621015783098055e0ada015783078055e0176015780cc8055e0a3e0157828c8055e15e6015782fb8055e0bf6015782ff8055e0c06015783038055e0a12015783088055e10ce015784378055e0d8e015784348055e10ae015783048055e0c36015783028055e0c02015782fe8055e0bf2015784c48055e1596015785228055e17360157852c8055e1032015780928055e02e6015785b28055e02d20157807d8055e1106015784018055e11a6015785548055e0faa015782a98055e019e015785c48055e030a08aa80a6c183c029b051900a6c25ec029b0af300a6c17dc029b05fb00a6c17fc029b060300a6c181c029b066f00a6c21fc029b06c300a6c0054029b001700a6c25f4029b0b8d00a6c07c4029b069b00a6c1844029b059d00a6c1a44029b080900a6c1854029b059f00a6c0854029b029700a6c098c029b061300a6c182c029b030b00a6c0f7c029b039300a6c219c029b002300a6c03c4029b0b4100a6c02ec029b06c700a6c272c029b060900a6c00fc029b017300a6c0694029b060500a6c2144029b060100a6c17f4029b003b00a6c17cc029b09d700a6c0f64029b06e300a6c0114029b057100a6c201c029b076500a6c188c029b028100a6c04c4029b013700a6c21ec029b063900a6c0a0c029b0aab00a6c0714029b068f0397401160c1e004580b98011601e200458371801160c260045805d8011600460045801f8011610a2004580928011610ce004584d68011615f60045853380116008a014d83ba8053602d6014d806b8053601ba014d806f805360ef6014d83eb805360216014d827081c8a0077060f001dc146400770b3d001dc207415f50015800b8005612f6001584be80056171a001580f880056122a00158308800560b3a001583488005610120015830a800560b3e0015810a80056052e00158131800560c2600158307800560a2a0015801d800560c1600158433800560d8e00158304800560c0a00158300800560bfa001582fc8005600a60015805d8005602720015800a80536029a015781858055e07ca015780118055e01e20157808c8055e13a2015785b78055e02ee015780588174a029b061300a6c183c029b00bb00a6c182c029b086700a6c1b1c029b060900a6c1814029b060100a6c17f4029b05f900a6c2434029b051500a6c13bc029b04f100a6c13e4029b04f700a6c00c4029b0b0100a6c0cac029b038100a6c17dc029b0adf00a6c0464029b016700a6c17ec029b062f00a6c17fc029b062b00a6c180c029b060700a6c038c029b09d100a6c215c029b018b00a6c1bbc029b00f700a6c1994029b01a900a6c1f84029b002900a6c2504029b04eb0359404e607c20139827880df2002b0809000ac1854002b059f000ac1844002b09d7000ac184c002b060f000ac2e34002b01f1000ac25f4002b097b000ac00ec002b060b000ac219c002b06c7000ac1824002b0605000ac1804002b05fd000ac17e4002b0053000ac02ec002b0263000ac2434002b0515000ac13bc002b0017000ac1a6c002b0255000ac1674002b0691000ac0854002b0297000ac00540273030b009cc2bcc027306c3009cc0e6c027303d9009cc2634027304f5009cc13cc02730023009cc03c4027305f7009cc18ac027305fb009cc17fc02730603009cc181c027309ad009cc0114027300d7009cc037c02730623009cc03e4027305d3009cc2a1c027305df009cc1d6402730037009cc2bec027308bd009cc19fc0273016b009cc13840fad00f982fb803e60bf600f982ff803e60c0600f98303803e601e200f98433803e60d8e00f98304803e60c0a00f98300803e60bfa00f98308803e60c1e00f9801f803e602ee00f9851a803e6149e00f98372803e6049a00f98140803e6026200f9809b803e610f600f9831c803e6050600f98555803e60d1e072e8022c26b4008b00f10022c183c008b00230022c184c008b00bb0022c1a7c008b05bf0022c05ac008b01290022c177c1031) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc182ce803060d2200c18404803060c2a00c182cf80306042a00c1814b803060a1200c1804b80306012600c1801580306004600c1801480306131200c1818680306060e00c182fc8030613ae00c1830b803060bfa00c18182803060c0200c18302803060c1200c1836380306030e00c1842e8030601f600c18074803060d2a00c185d780306038200c1808b80306030200c18326803060fc600c184018030611b600c185d0803060ee600c183628030609b200c1809e8030602aa00c180a780306145e00c1806f803060a4600c1806081c92030f061300c3c183c030f00bb00c3c15b4030f051f00c3c1464030f00f500c3c061c033709c500cdc04440337003900cdc1f6c0337019b00eac068c03ab05ed00eac1b9403ab07a500eac159411e9004d8309801360c1e004d805d80136029a004d82b680136171a004d813180136118a004d800a80136002e004d84bd8013612fa004d834d80136122a004d8308801360b3a004d8348801361012004d830a801360b3e004d810a80136052e004d80cc8013602ae004d83068013613ae004d80ca80136037e004d802680756166e01d58078807560c1201d584c4807560c0a01d582fc807560c0205fc80dfc2bcc037f05f700dfc17ec037f05ff00dfc180c037f060700dfc2ddc037f030500dfc2b2c1031004d80ca801360c26004d85c68013604c6004d8308801360b3a004d8348801361012004d830a801360b3e004d810a80136052e004d800b80136029a) (ReplayFast.packedGroup 1 0x306029a00c182b680306171a00c1813180306118a00c18309803060a3e00c18307803060a3200c1800a80306002e00c184bd8030612fa00c1834d803060c22))))
def a7 : List (Nat × Nat) := [(10,0x3880fc06082c0122015), (29,0x76a2d387102fc17808f02000fe079030816804001f), (34,0x1da8d5e5a70e2046410007c03c81c40c2054010007c038019), (38,0x38811e07e030416009103c807c038016), (96,0x1c407e030416009103c807c038017), (124,0x3b5174438811f07903241700b004882000f20740388184040019), (156,0x3f01f009c04c01f00f0015), (166,0xe203f01820b004881f00f201c), (171,0xed41c4079027013008003e81e40c202000f807002c014), (202,0x3880fc06082c012207902a807c038016), (223,0xf004e026010007d03c81c00b405401b8080038014), (224,0x5d30be830412208003e81e40e205801e00e0064014)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6130060c1474018300150060c1a6c018309150060c18440183059d0060c1a44018308090060c18540183059f0060c0854018302970060c183c018300bb0060c00c4018307cd0060c1bb4018300230060c286c018300410060c0644018308510060c1b7c018308470060c21fc018306190060c2b240183097f031040276002e009d8026802760202009d848a802760c3a009d8433802760c26009d828e80276002a009d84be80276171a009d80f8802760d36009d8308802760b3a009d8348802761012009d830a802760b3e009d810a80276052e009d81318027612ee009d8307802760a12009d8144802760e62009d85aa802760182009d8301802760bfe009d82fd802760bee009d857a802761602009d805d802760062009d83e6802760a2e009d8376802760046009d8511802761436009d801e802760082009d804e8048602be012180c88048610a201218407804860e86012183d38048604a6012183d680486170e012182f2804860dbe012185d08048610a60121842380486049a01218414804860242013d8417804f60c36013d8364804f60442013d833d804f61576013d807d804f60eaa013d809e80536027e014d841a80536039a0832807dc183c01f70613007dc142401f7055f007dc1574013100c1808080306122a00c1830e8030610ce00c18363803060c1200c18302803060c0200c182fe803060bf200c18309803060a3a00c1830a803060c1e00c183038030610de00c18060803ee132200fb856e803ee0bea00fb807d80536029a015784de8055e138e0157838e8055e1032015780588055e0f420157801e81cfa029b010100a6c184c029b051d00a6c183c029b019100a6c063c029b092f00a6c1e3c029b079700a6c2084029b0a3700a6c134c11f100fb848a803ee0c3a00fb8142803ee111200fb809e803ee027e00fb813f803ee083600fb806d81012018306070060c0404018309150060c1874018308670060c1b1c018306130060c14740183060f0060c02ec018300310060c1f34018300410060c06440183081b0060c2e84018308530060c21ec0183027f0060c030401f70285007dc04f401f7013f007dc18b401f700db007dc0cf401f706ed007dc008c170d00db80e68239a01830a050060c271c1031004d800b8013612f6004d84be80136171a004d80f8801360d36004d848a801360c22004d82ce801360d22004d8404801360c2a004d82cf80136042a004d814b8013604c6004d8309801360c1e004d8579801360bee004d82fd801360bfe004d8301801360c0e004d83378013610fe004d80268030607c200c181c880306061200c1846280306017600c180118030607c600c184eb80306159200c1806d80306018200fb84e3803ee032608508060c1a6c0183097b0060c0134018309150060c0f8401830af30060c17dc018305fb0060c17fc018306030060c181c0183066f0060c21fc018308090060c18540183059f0060c184401830b8d0060c098c018308c50060c0f8c018309d70060c2b24018300db0060c1674018306910060c0854018302970060c005c018300150060c07c4018303910060c25f4018303090060c030401f70575007dc15cc01f70513007dc187401f70867007dc1b1c01f70613007dc183c01f700bb007dc147c01f706c3007dc291401f70afb007dc01a401f70071007dc049401f70a1b007dc286401f709f5007dc287401f700ad007dc094c01f7062d007dc09cc01f700d7007dc037c01f703c9007dc0f0401f700fb00a6c0ecc029b079500a6c1db4029b05d500a6c020c029b023500a6c1b2c074d00fb848a803ee0c3a00fb8433803ee0d8e00fb8304803ee0c0a00fb8300803ee0bfa00fb81ee803ee0d3600fb830d803ee05c600fb8579803ee0bee00fb82fd803ee0bfe00fb8301803ee0c0e00fb8337803ee0c1e00fb84da803ee039a00fb81dd803ee157600fb836a803ee038a00fb845d818e201b70915006dc187401b70867006dc1b1c01b70af3006dc17dc01b705fb006dc17fc01b70603006dc181c01b70285006dc222401b7013d006dc04fc01b7027f006dc18b401b703b3006dc073411cd00c1848a803060c3a00c18433803060d8e00c1830780306004600c1828b803060c2600c1805d803060a3e00c18579803060bee00c182fd803060bfe00c18301803060c0e00c18361803060a1200c1830a80306033200c1852280306024a00c180c7803060c8200c183f68030604ca00c180608036e15f600db850d8036e13ea00db80588036e0c5a00db83c88036e0efe00db81d98036e050a00db80e681bfa018309150060c1874018308670060c1b1c018306130060c147c018303dd0060c186c01830af30060c17dc018305fb0060c17fc018306030060c181c018300fb0060c200c018308c70060c0a140183013d0060c04fc0183027f0060c18b4018303b30060c073411cd004d800a80136002e004d84bd8013612fa004d85c68013603e2004d834d801360c22004d82ce801360d22004d8404801360c2a004d82cf80136042a004d814b8013604c6004d8307801360c26004d828480136029a004d828f80136118a004d82b680136009a00c184c58030605ee00c181c780306072a00c182fc8030601e200c1856580306173600c1830b8030613ae00c182fe80306138a00c181c6803060c0200c18302803060c1200c183638030610ba00c1807d80306100600c1846d80306050a00c1809e80306027e00c1813f80306106e00c1842080306039a08e68026c0534009b056d0026c2e34009b02630026c2314009b097b0026c2bcc009b05f70026c17ec009b05ff0026c180c009b06070026c0054009b00170026c25f4009b069b0026c2454009b06110026c1674009b06910026c2024009b06150026c167c009b02150026c0a5c009b06130026c183c009b00bb0026c0304009b01990026c055c009b01950026c013401b7060d006dc05dc01b709d7006dc270c01b701bf006dc217401b700db00c3c1824030f098900c3c1814030f05f900c3c18040bf9) (ReplayFast.packedGroup 4 0x59f0090c0854024302970090c2e34024302630090c03c4024306ed0090c008c02430a1b0090c272c0243003d0090c00fc024300c90090c0574024301730090c24bc024302030090c1f34024306e90090c283c024307ad0090c2e1c024305e50090c1d3c024308470090c20d4024302790090c09440243027b0090c047c024306070090c20bc024302530090c21fc024306030090c087c0243099b0090c17fc02430abb0090c275c024309850090c0304024302850090c04f4024307c50090c186c0241013d8301804f60bfe013d82fd804f6026a013d809b804f61052013d80e2820c20243060f0090c1464024306150090c184c024307650090c1c54024307550090c15bc0243028d0090c0a1c024306d50090c1c6c0243082b0090c083c00c100c1812680306043e00c18375803060e3e00c1839580306043600c1836280306164e00c1841480306026a078c804ec0134013b0015004ec005c013b097d004ec2e34013b01f1004ec1a6c013b0915004ec098c013b0613004ec183c013b009d0060c10fc0183061f0060c13040183037d0060c02ec018300310060c1bb4018300230060c186401830a1b0060c21fc018308470060c214401830041049740276171a009d80f880276122a009d8131802760c2a009d82cf802761012009d830880276118a009d804e803060182012182208048613ae04328060c25f401830b8d0060c098c018308c50060c0274018301fb0060c005c0183004d0060c04040183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8670090c184c0243004d0090c00c40243060f0090c02ec0243009d0090c1464024300150090c005c0243069b0090c18440243059d0090c1a44024308090090c18540243) (ReplayFast.packedGroup 0 0x90c182c0243))))
def a8 : List (Nat × Nat) := [(38,0x3880fc06082c012201c), (78,0x3880fc06082c0122078), (96,0xd0c1c40a403b01b80cf066824411808903c81c40b0050), (109,0xe203c81d80e606682c015a091), (125,0x71026c06903380f8070016), (144,0xe203f01820b004881f003e019), (158,0xd0c09104481e40e2069)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x615001dc167c00770215001dc0a5c00770b8d001dc098c00770613001dc183c0077003b0037c15b400df01010037c297c00df07cd0037c22e400df003d0037c15ac00df06170037c019c00df06070037c180c00df05ff0037c17ec00df05f70037c2c0400df00f104e54019e0c260067828e8019e0c22006782ce8019e0d22006784048019e0c2a006782cf8019e042a0067814b8019e0202006782b68019e171a006781318019e0f9a006780c88019e0d0a0067845c8019e030a006782b58019e0c1e0067828c8019e16ea006782848019e0c7e006780ba8019e127a006784628019e173a006783068019e13ae006780248019e16ee006783728236a009305570024c05d4009301270024c15b40093060f0024c1464009308570024c206400930baf0024c2aa4009307d30024c1dcc009301690024c1b14009304d90024c0314009300cf0024c196c0a45003b8309800ee0c1e003b805d800ee013a003b828c800ee009a003b800a800ee002e003b84be800ee0c22003b82ce800ee0d22003b8404800ee0c2a003b82cf800ee042a003b814b800ee171a003b8131800ee0c16003b8433800ee0242003b8580800ee0d82003b82fb800ee0bf6003b82ff800ee0c06003b8303800ee0cde003b843f800ee0092003b81b8800ee12fe003b84cd800ee0232003b80b3800ee0076006780208019e02ee006780d48019e170a006784978019e0b7a006783af8019e10ae006783c18019e0ac2006780c48019e0ade087a801dc183c00770167001dc184c007700bb001dc27c400770067001dc05d4007701a7001dc1bbc0075006784978019e0d560afa8024c25f4009301210024c2c04009305f70024c17ec009305ff0024c180c009306070024c19bc0093009d0024c1bac009302db0024c182c009308670024c1b1c009306090024c1814009306010024c17f4009305f90024c0cac00930adf0024c18bc0093062b0024c1a6c009303770024c186c009306130024c183c009300bb0024c01340093051d0024c0054009300170024c18440093059d0024c1a44009308090024c18540093059f0024c0854009302970024c2e34009302630024c045c0093006f0024c019c009303350024c061c009301930024c0124029b033f00a6c26d4029b063d00a6c22d4029b0a4b00a6c2934029b06d500a6c22ec029b0b8500a6c1c5c029b09e100a6c1354153900498433801260c26004983078012601760049828480126176a004982818012602d20049802480536100a014d84b3805361462014d802b805360056014d82b880536125e08188033c01bc00cf02850033c184400cf059d0033c1a6c00cf097d0033c027400cf01210033c045c00cf09150033c25dc00cf06910033c202400cf06150033c167c00cf02150033c0a2400cf07310033c2e3400cf02630033c005c00cf00150033c013400cf060b0033c219c00cf0b010033c17dc00cf05fb0033c17fc00cf06030033c181c00cf014d0033c1bac00cf02db0033c1b1c00cf06090033c181400cf06010033c17f400cf05f90033c0cac00cf0adf0033c18bc00cf062b0033c0ddc00cf02970033c052c00cf063b0033c2ed400cf006700cac23cc032b035f00cac06540337034900cdc08d40d9501958309806560c1e0195805d806561496080080abc184c02af003100abc183c02af00bb00abc147402af026300abc094402af01dd00abc1d0402af0bb900abc01cc02af0801031e4052e0b3a014b837c8052e0b22014b80f08052e15de014b80fb81c2200df06110037c167400df069b0037c25f400df009d0037c048400df01170037c245400df09770037c1a4400df08090037c185400df059f0037c085400df02890037c1cc400df0b8d0037c098c00df00170037c005400df004d0037c182c00df08670037c2c0400df05f70037c17ec00df05ff0037c180c00df06070037c053400df06c70037c182400df06050037c180400df05fd0037c183c00df05190037c1bac00df06130037c147400df02970037c142400df006f00a5c09cc029700d700a5c0374029700df00a5c0d7c0297035500a5c0d3c0297015700a5c09f40297056f00a5c064c0297033500a5c071402970bb700a5c052c032b063b00cac18f4032b050700cac191c0ce1019383758064e0c1e019383098064e0a12019383088064e030e0a9280abc184402af059d00abc1a6c02af097d00abc027402af011700abc245402af097700abc1a4402af080900abc185402af059f00abc085402af028900abc1cc402af0b0100abc17dc02af05fb00abc17fc02af060300abc181c02af066f00abc182c02af037700abc186c02af086700abc1b1c02af060900abc181402af060100abc1bac02af029700abc055c0327033500c9c061c0327075300c9c1b540327034900c9c075c0327006100c9c08140327028700c9c246c03270b2700c9c072c0e250187803e8061e0106018781a48061e136a033e80abc17dc02af05fb00abc17fc02af060300abc181c02af066f00abc17f402af069b00abc167402af0aab00abc071402af0bb700abc052c02af063b00abc18f402af007b00abc1b540ea5011785808045e0bee011782fd8045e0bfe011783018045e0c0e011783378045e0c16011781bb8045e0c36011781408045e02620117809a8045e026e011780958045e0d92011781a78045e066a011781418045e1556011780e28045e0d1e072e8037c182c00df08670037c2c0400df05f70037c17ec00df05ff0037c180c00df06070037c053400df06c70037c184c00df00310037c183c00df05190037c1bac00df051d0037c1d5400df006f008bc18cc022f011700abc223402af0abf00abc15bc02af00f700abc215c12c1014d8309805360062014d8307805360176014d80af8053602c2014d8497805360d56014d840d8206200df0b010037c182c00df08670037c1b1c00df06090037c181400df06010037c17f400df06110037c1d5400df05bb0037c0a1c00df006f00a6c0d24029b09b500a6c1b2c029b063b00a6c020c0669) (ReplayFast.packedGroup 3 0x609005dc264401770605005dc17e40177060102fe401be171a006f8131801be002a006f8026801be0c22006f82ce801be0d22006f8404801be0c2a006f82cf801be042a006f814b801be0c26006f804e801be0ada006f849e801be002e006f8080801be118a006f80f8801be0076006f857a801be0bee006f82fd801be0bfe006f8301801be0c0e006f8307801be0a32006f828e801be0d36006f848a801be0a12006f80ba801be0322006f831f801be16ea006f84e1801be0dbe006f8342801be1026006f82ab801be030a006f8024801be0dce006f85ae801be0dca066c801dc02740077004d001dc005400770017001dc25f40077069b001dc245400770611001dc167400770691001dc20240077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f84be801be171a006f80f8801be122a006f8308801be0b3a006f8348801be1012006f830a801be0b3e006f810a801be052e006f8131801be0a12006f8462801be0ada006f8080801be127a006f8037803160e7e00c5805880316102600c5805d80316173600c584c880316064600c580e08031613ae031a805dc03a401770b37005dc03c40177) (ReplayFast.packedGroup 1 0x1be0076006f8307801be013a006f828c801be0c26006f8026801be0a3a006f800a801be002e))))
def a9 : List (Nat × Nat) := [(29,0x3880fc06082c012201f), (36,0xe046af0e2047410007d03c81c80da06a03081700b40560128088040014), (51,0x3ab1abc3880c105801f40f206102b007c03a014), (55,0x3880fc06082c012207d), (93,0x7c027813007903081680b201e), (165,0xec06082dc1600ad0548284124091), (171,0x6362fc87101e40b8054828412409104682200e2067016807c03a014)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x650012c018c004b00250037c059400df00fb03a9401360c1e004d828c801360c22004d82ce80136002a004d83e48013612f6004d84be80136171a004d80f8801360d36004d8348801361012004d830a801360b3e004d810a80136052e004d8131801360c26004d800b8013602ce004d837780136034e004d80dc801360076004d82fc801360bfa004d8300801360c0a004d83048013611fa004d83d280136009a006f828a801be0f06006f8372801be139a006f83b1801be01e2006f847a801be062a006f8140801be026e006f8141801be061e006f8555801be038a006f834781cba009b06110026c1674009b06910026c2024009b06150026c167c009b02150026c0a5c009b060f0026c005c009b01670026c1464009b06130026c1bbc009b01b90026c0054009b07c90026c2e34009b02630026c07c4009b097d0026c25ec009b01a70026c00ec009b05f90026c17f4009b06010026c1814009b06090026c23f4009b07a50026c06d4009b01b30026c0694009b018b0026c043c009b092f0026c0bdc009b00f10026c1d1c009b0b6f0026c293c009b07750026c1b8c009b024d0026c143c009b02810026c04dc009b05450026c23d4009b03830026c17b4009b005d0026c2d340709003b8029800ee125e098a800bc2e34002f01f1000bc2bd4002f05f7000bc17ec002f05ff000bc180c002f0607000bc183c002f0519000bc14bc002f0611000bc1674002f0015000bc1f24002f0691000bc2024002f0615000bc167c002f0215000bc0904002f0293000bc25ec002f097d000bc0a5c002f0263000bc184c002f060d000bc0e54002f0323000bc10dc002f0867000bc03dc002f04f1000bc03c4002f09d9000bc1b1c002f003d000bc01ac002f0127000bc05d4002f0609000bc296c002f0a4f000bc1d14002f0773000bc1b8c002f0605000bc0934002f0281000bc04dc002f0097000bc0564002f0601000bc1744002f0b93000bc17f4002f0b4d031d4005612fa001585c68005603e20015848a800560c22001582ce800560d2200158404800560c2a001582cf80056042a0015814b8005604c600158307800560c260015828480056002e0015800a800ee009a003b828e800ee013a003b828c800ee0076006f857a801be0bee006f82fd801be0bfe006f8301801be0c0e006f8337801be10fe006f80378045e0c160117821c8045e0642011784338045e01e2011783638045e0c12011783028045e0c020117808b8048601ee0121849780486006a0121801e80486016a012180938048602ea012183a2804860dba0121843a804861572012183ba80486011e0121831f80486088601218319804860a8e012182b78048613ae012182f680486130a01218135804860dc6012180308048610c20121802f818f2022f009d008bc005c022f0b8d008bc07c4022f003b008bc25f4022f006f008bc0c84022f00f1008bc182c022f0867008bc10e4022f0af5008bc17dc022f05fb008bc17fc022f0603008bc181c022f066f008bc21fc022f0015008bc1844022f059d008bc1a44022f0809008bc1854022f059f008bc0854022f0297008bc098c022f0613008bc183c022f01170090c15bc024305710090c2064024307a10090c05ac024301730090c0694024307150090c0484025b03f70096c04dc025b012f0096c10d4025b08610096c25fc025b099b0096c02f4025b0189037840486002e012185c68048603e20121801d8048612fa0121803780486064201218131804860c1e0121800a804860c16012184338048615ea012182fb804860bf6012182ff804860c060121830380486013a0121808b804860ae20121840c804860f420121804d80486004e012180b5804860d8e01218304804860c0a01218300804860a3201218309804860a1201218308804860242012d8133804b603ea012d804c804b60172063c8090c0274024306110090c1674024306910090c2024024306150090c167c024302150090c0a5c0243060f0090c01bc0243060b0090c219c02430b8d0090c07c40243003b0090c2bd4024305f70090c17ec024305ff0090c180c024306070090c045c024305710090c20640243016b0090c005c0243097d0090c0c84024300f10090c098c024300150090c1e84024301730090c1c54024302810090c06940243056f0090c1b1c024306090090c1814024306010090c10e40243066f0090c21fc024306eb0090c184c024307070090c1cbc024305930090c077c024301c50090c06ec024304130090c2b4c024301350090c04b402430b290090c10d4024308610090c18f40243097f0090c02e40243099b0090c06240de10117804e8045e002e011785c68045e03e20117801d8045e12fa011780378045e0642011780788045e0c16011784338045e0dd6011784db8045e15ea011782fb8045e0bf6011782ff8045e0c06011783038045e0c1e0117828c8045e0c26011780268045e0a3a0117800a8045e0c22011782ce8045e0d22011784048045e0c2a011782cf8045e042a0117814b8045e04c6011782848045e018a0117808b8048602e60121832680486104201218550804860f420121826a804861032012183598048601fa012180ba81e5a022f0b8d008bc07c4022f003b008bc2bd4022f05f7008bc17ec022f05ff008bc180c022f0607008bc19bc022f087f008bc01bc022f0809008bc1854022f059f008bc1844022f0443008bc275c022f0985008bc0274022f0017008bc25f4022f0321008bc03c4022f0439008bc182c022f060f008bc1464022f069b008bc1674022f0691008bc0854022f0297008bc1d94022f09cd008bc1b94022f0281008bc04c4022f0137008bc104c022f0861008bc1744022f0283008bc2aac022f01c5008bc1a3c0e5d00cf80b98033e0c9a00cf85508033e09ae06b28062c03c4018b060f0062c1464018b06130062c1474018b05090062c059c018b09d10062c2964018b01750062c05cc018b064d0062c009c018b00250062c2084018b08190062c1354018b00fd0062c1e5c0d65) (ReplayFast.packedGroup 3 0x4d0012c229c004b06090012c1814004b06010012c17f4004b097d0012c2e34004b01f10012c0c64004b097b0012c0e2c004b04f10012c184c004b00350012c1474004b06110012c1674004b06910012c2024004b06150012c167c004b02150012c0054004b02930012c176c004b018b0012c183c004b01670012c2bd4004b05f70012c17ec004b05ff0012c180c004b06070012c19bc004b06370012c2c14004b07c90012c109c004b05190012c1a6c004b052f0012c185c004b02970012c098c004b073f0012c1fcc004b07410012c1504004b04170012c16f4004b01b10012c06cc004b01b70012c06e4004b05ed0012c1e94004b026b0012c226c004b099d0012c18ec004b08b10012c0174004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2583e4800960526002585c68009603e2002583488009610120025830a800960b3e0025810a80096052e002584bb800960c260025857a800960bee002582fd800960bfe00258301800960c0e0025833780096009a002582ed80096084e0025831b8009602ce002580c580096004a003580ba800d6034e003583d2800d6113607808012c25dc004b) (ReplayFast.packedGroup 0 0x258307800960a320025834d800960a5e0025830b800960c22002582ce80096002a))))
def a10 : List (Nat × Nat) := [(10,0x1c407e0304160091), (11,0x1c406082c012207e03c81840b601e), (18,0xe2030416009103c816c07c01e), (29,0xba411c04f027013006102d80ec04001e), (98,0xe046af2aa071010007f03c81d00c205a0100074032014), (103,0x2aa05e40e805801e00e006402000c805001a00a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d80e2801f61772007d85db801f60e26007d81a5801f60682007d80ab801f6176a07948037c183400df08670037c1b1c00df06090037c181400df06010037c17f400df0b010037c1dbc00df007d0037c020c00df034b0037c26d40c75006580ba801960c7e006583b18019604ca0065814080196026e006584d480cda00b70613002dc147400b7052f002dc183c00b70515002dc13dc00b706e5002dc1acc00b7081f0430400d6004a00358000800d6022200358309800d6007200358307800d60a3200358308800d60b3a0035800a800d60f9200358348800d610120035830a800d60b3e0035810a800d60482003584bd800d612fa0035834d800d6052e003585c6800d604c60035801a8016e0c1a005b84338016e0d8e005b83048016e009a005b802d8019615e600658186801960bee00658078801960046006583d6801960bf60065801f801960252006580bb801960bfe0065851a801960e8a00658527801960eee00658063801960a2a0065807c8188a00b70613002dc25f400b7097b002dc184400b7059d002dc1a4400b70809002dc185400b7059f002dc085400b70015002dc090400b707c9002dc000400b70035002dc013400b7060d002dc219c00b70025002dc044400b7060f002dc146400b706eb002dc149c00b7069b002dc0a5c00b70b8d002dc098c00b7051d002dc03dc00b709d9002dc24bc00b70b8f002dc2c0400b70af9002dc145400b704f7002dc094400b705f7002dc17ec00b705ff002dc180c00b70607002dc038c00b709cd002dc0d4400b70065002dc1acc00b70029002dc2e1c00b70059002dc04a400b707a9002dc173c00b708e1002dc0d5c00b70273002dc0d8400b7006f002dc0d2c00b700c3002dc09ac00b7005b004ec267411a1006f8307801be136a006f80eb801be0682006f8389801be049a006f80e2801be066e006f8041801be008e07f08032c183400cb08670032c13dc00cb0af90032c2c0400cb05f70032c17ec00cb05ff0032c180c00cb06070032c038c00cb05150032c184c00cb051d0032c183c00cb05190032c1bac00cb000b0032c139c00cb08d10032c030c00cb09b501a54017601ee005d8298801760c26005d8307801760352005d80da8017614d2005d84288017610aa005d8470801760052005d8272819fa009b03db0026c276406e500358012800d6000200358088800d60c260035801c800d60a6200358308800d60b3a0035800a800d60f92003584bd800d612fa00358348800d610120035830a800d60b3e0035810a800d6052e003585c6800d604c600358307800d602ce003580c5800d60dde00358332800d60352003580d9800d6036a003584a1800d600520035842a800d6006a004d818280136064e004d828e8013601ee004d849780136171e004d82f6801360b9e004d83f08013609ee004d827280136019a004d8068801360aca004d832881c9a006b0001001ac2e34006b0263001ac0094006b0613001ac183c006b0167001ac1844006b059d001ac1a44006b0809001ac1854006b059f001ac0854006b0297001ac1bbc006b01a9001ac2154006b0111001ac00e4006b018b001ac1994006b0029001ac250c006b01b9001ac06cc006b01ab001ac1464006b06eb001ac14bc006b0531001ac25ec006b097d001ac1a6c006b07a5001ac00d4009b09890026c209c009b062b0026c013400bb050f002ec146c00bb09cd002ec1d8c00bb0841002ec0bfc00bb0281002ec04dc00bb02f9002ec07141699004d84c4801360bf2004d82fe801360c02004d8302801360c12004d8363801360c1e004d80b3801360a32004d83d2801360dd6004d830a801360c26004d82f68013604d6004d8274801360d66004d8026801760a26005d802e8019616ba00658032801be107a006f802d801be1402006f8420801be177602f88032c183c00cb09b50032c232c00cb08410032c20fc00cb00830402401761312005d83098017613ee005d85a3801761082005d84da80bf2009b09890026c17e4009b05fd0026c1804009b06050026c1824009b060f0026c059c009b05190026c1e94009b06eb0026c184c009b06e50026c1d8c009b08f50026c04dc009b0b470026c0be4009b08cb017e400d60372003580d9800d60a5e00358298800d60c2600358307800d60a3a0035807b800d6125e003585c7800d60bda003583f0800d60a2a0035827b800d609ca00358280800d60aca003583728197a000306130000c0094000300390000c1bac000306110000c1674000300150000c1f240003097b0000c25f40003069b0000c1a44000308090000c18540003059f0000c0854000302970000c2e34000302630000c25dc0003060f0000c00d4000300010026c059c009b011d0026c062c009b06650026c16f4009b00230026c00a4009b01b30026c263c009b03030026c0d8c009b051d0026c006c009b05ed0026c26d4009b08b1019c40006006a0001830980006004a0001801c800060c1e0001828c800060dd600018308800060b3a0001800a800060f92000183488000610120001830a800060b3e0001810a800060482000184bd8000612fa0001834d80006171a000181318000612ee000182538000606d6000181e98000615ee0001800d800060046000185a5800060a3a0001827880006136a000182a0800060a8600018238800060f5a00018481800060f860001801f80006016e00018359800060e86000182f6800060002004d8135801361196045c801ac184c006b0025001ac00e4006b060f001ac1464006b06eb001ac1844006b059d001ac0054006b07c9001ac1a44006b0809001ac1854006b059f001ac0854006b0241001ac0a4c006b097b001ac25f4006b069b001ac0a5c006b0b8d001ac098c006b0977001ac00f4006b0041001ac02d4006b01a7001ac223c006b04a7001ac0dac006b03d3001ac2bdc006b001b001ac008c006b07ad001ac1474006b04f1001ac1d0c006b074f001ac151c006b05ed001ac0934006b0253001ac13a4006b0bb9001ac23b40b99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x35830e800d610ce00358363800d60c1200358302800d60c02003582fe800d60bf200358298800d604aa00358309800d60c2200358307800d606ce00358580800d6132200358184800d606fe0035816c800d6065200358088800d60bee0035801c800d60a3a003580c5800d615be003582fd800d60c5e003582ff800d60c5600358301800d60c0e00358012800d6125e003585c7800d60a160035827b800d600ba00358447800d60b7a003583ae800d614920035802c800d6016e0035804a800d614de003580a3800d60ff6003582f6800d6068e00358199800d604d608ca8012c0104004b01a70447400060a5e00018308800060b3a0001800a800060f92000183488000610120001830a800060b3e0001810a800060482000184bd8000612fa0001834d80006052e000185c68000604c600018307800060c2600018284800060dd60001828c80006004a0001801c80006000200358088800d6006a005b80208016e00ae005b80358016e016a005b80938016e02ea005b80d38016e10a2005b842a8016e0f5a005b84478016e012e005b80498016e0052005b81298016e1602005b81868016e06e6005b857c8016e0c1a005b83d28016e0bee005b828e8016e01ee005b83d48016e10ce005b82fd8016e0eea005b82e78016e06ae005b83638016e0bfe005b80778016e04e6005b83048016e0c06005b81a88016e0c0a005b83038016e0c02005b802d8019600ca006f8289801be02e2006f8037801f6066e) (ReplayFast.packedGroup 0 0xd6122a))))
def a11 : List (Nat × Nat) := [(0,0x7101820b004881e40b603e), (18,0xe2047410007f02d80f804001f), (26,0x3880fe070027813809804882000f007102d80f8040018), (38,0x2380fe078027013007e03801840b603b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1002cc25f400b3097b002cc184400b3059d002cc1a4400b30809002cc185400b3059f002cc085400b30015002cc090400b30001002cc00d400b30119002cc00b400b3061d002cc219c00b307c9002cc0a5c00b30613002cc147400b304f1002cc00c400b30a0f002cc1bb400b30b7b002cc203400b30b4b002cc28b400b30a1b002cc00fc00b30075002cc058400b301a9002cc206400b30847002cc20d400b30251002cc268c00b30743002cc212c00b30607002cc21fc00b30123002cc093400b3061b002cc180c00b30829002cc18a400b305ff002cc088c00b305fb002cc2aec00b30253002cc00e400b3082b002cc26d400b301d7002cc2e0400b30833002cc20bc00b30831002cc051400b30083002cc2b1c12150039830a800e60c2600398308800e60c1e003980a3800e60ebe003983ae800e6012a00398057802fa006b0613001ac183c006b03e3001ac12cc006b0621001ac0dfc006b0441001ac1314006b04f1001ac00c4006b06ed001ac1864006b0a1b001ac21fc108d002d8000800b60c22002d82ce800b60d22002d8404800b60c2a002d82cf800b6042a002d800a800b60482002d84bd800b612fa002d85c6800b603e2002d834d800b6122a002d8131800b612ee002d8309800b60c1e002d8020800b6005a003581f1800d6096600358310800d606fe00358220800d6098a00358018800d60dda0035840d800d60c320035843f8211a005b01a70016c049c005b00730016c0104005b003d0016c2454005b061d0016c219c005b06c70016c1824005b06050016c1804005b05fd0016c17e4005b00010016c1844005b059d0016c0054005b07c90016c25ec005b097d0016c2e34005b01f10016c1a6c005b06910016c2024005b06150016c167c005b02150016c0a5c005b02630016c25dc005b06130016c183c005b00350016c00e4005b042b0016c2bd4005b03910016c0c7c005b00530016c17dc005b07a10016c17ec005b05ff0016c180c005b06070016c2084005b08190016c28dc005b024d0016c00b400b309e3002cc025c00b30093002cc1f2c00b300dd002cc108400b3041b002cc016400bb063d002ec051c00bb0781002ec02bc00bb08bb002ec170c00bb03f5002ec01ec00bb0bb702024016615ea005982fb801660bf6005982ff801660c060059830380166122a005981738016605ca0059830e8016610ce00598363801660c1200598302801660c02005982fe801660bf2005981f48016615ba005982fa801660c56005981c880166136a005980eb801661772005982028016607ea005980418241200730977001cc2e3400730263001cc2454007301f1001cc25f40073097b001cc18440073059d001cc0054007307c9001cc010400730035001cc069c0073003d001cc187400730867001cc00040073069b001cc1a4400730809001cc18540073059f001cc085400730297001cc183c00730613001cc14240073081d001cc25bc00730039002cc0d9c00b303cf002cc0bb400b30637002cc006c00b30499002cc145c00b30023002cc147400b304f1002cc268c00b30847002cc26d400b301d7002cc1d0c00b30535002cc11b400b3024d002cc18fc00b30503002cc2ee408b100398020800e6034e0039840e800e6024e0039848a800e60c3a00398307800e60c2600398284800e60c220039808c800e6007200598580801660d82005981848016605b2005982fb8016615f60059828e80166141e005982fd8016601fa0059827c80166012e00598045801660bfe005983ba801660ebe00598301801660a6a005980a3801660c0e0059831f80166068e0059853780166136a0059828380cf200730041001cc00f400730613001cc183c00730023001cc26ac00730a0f001cc2bec0d8500358309800d60c1e003581eb800d606de00358219800d60946003580118283a000306110000c1674000300150000c1f24000306910000c2024000306150000c167c000302150000c09040003097b0000c25f400030b8d0000c07c4000309150000c0a5c000302630000c25dc000306130000c0004006b0035001cc0f5c0073036f001cc10cc007304a3001cc12f40073002504ec400d6000200358308800d60b3a00358348800d610120035830a800d60b3e0035810a800d6002a00358120800d612f6003584be800d6171a003580f8800d6122a0035814b800d604c6003584bb800d60c260035801a800e600720059802080166024e005980d38016600b2005d80c580176004a005d8215801760722005d80878017601ee005d828e8017614d6005d83ae8017611c2005d813580176050e005d80a3801760842005d82058017603ae06ba802cc184c00b3060f002cc12cc00b30441002cc008c10a1003984bb800e6171a00398131800e60c22003982ce800e60d2200398404800e60c2a003982cf800e6042a0039814b800e603e2003984be800e612f60039800a800e6048200398000800e6006a0039848a800e60c260039802c800e60072005d81f18017613b204b2802cc187400b30867002cc1b1c00b30609002cc181400b30601002cc17f400b305f9002cc00ec085500398309800e6031600398307800e612ee003985c6800e604c600398308800e60b3a00398348800e610120039830a800e60b3e0039810a800e6052e003980f8800e612fa003984bd800e6002a00398120800e600020039801a800e60a2e0039837a800e60a5e00398298800e60d360039848a800e600720059801180166023a00598424801660cca0059801f8016600b2005d803680176016e005d80d48017602da005d804a801760eba005d8143801760282005d80a38017600ba006384da8018e00b600638031801960732006581d980196074e00658041801960a06006585de801960ede006584f68019612be06688031c212400c700590031c184c00c700390031c183c00c705170031c147400c709d90031c203400c7090f0031c11b400c707f90031c116400c700630032c04cc0ff9005d81dd8017613b20480802dc2e0414f9) (ReplayFast.packedGroup 4 0x16612ee0059848a801660d36005985c68016603e2005984be8016612f600598308801660b3a005983488016610120059830a801660b3e0059810a80166002a005981208016600020059801a8016602320059830e8016610ce00598363801660c1200598302801660c02005982fe801660bf2005983e48016605260059814b8016604c600598309801660c1e0059837a8016600460059802c8017615e6005d83618017607ae005d81cc8017605c2005d82fb8017615be005d82fd801760c62005d82ff801760c56005d8301801760c0e005d802e8018e0f5a006383ac8018e006e0063803180196034a006584d5822f200c706150031c184c00c7060f0031c046400c707ad0031c028c00c705f70031c17ec00c705ff0031c180c00c706070031c008c00c705170031c1bd400c708670031c1b1c00c706090031c181400c706010031c17f400c705090031c207400c709730031c2bec00c701470031c29bc00c704f50031c26ac00c7063d0031c15dc00c706410031c26d400c70507031d401760c1e005d8011801760232005d801f801760252005d80d480176148a005d84d5801761042005d847f801761032005d848880176005e005d80b780176110a005d84f7801760f9e005d80a28017601be005d806e801760ef6005d826e8017602160722802cc183c00b30023002cc145c00b30b8d002cc098c00b306f5002cc25dc00b30915002cc1a6c00b3))
def a12 : List (Nat × Nat) := [(0,0x3880c105802440b603e), (22,0x71023a0c105802440f003e), (26,0xe203f81f00f2070027813809803f01e00b403e), (28,0x38817e09702000fe07102f00f805e00e), (44,0x1c406082c012207803080f803e019), (45,0x77030417c0b705782a4124091)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65828c801960c2600658284801960a52006582b8801960c9a00658281801960a0a006581c2801961632006585ae8031200b306eb002cc26d400b30af5002cc17dc00b305fb002cc17fc00b30603002cc181c00b30915002cc02ec00b30035002cc183c00b30167002cc146400b30613002cc142400b30615002cc184400b300590032c15c400cb04f50032c2cf400cb09170032c05d400cb01b90032c093400cb07810032c029400cb00b10032c193400cb02650032c1cec00cb00630032c0e1400cb050301c14018e01fa073e802ec18ec00bb0503031c4016615ea005982fb801660bf6005982ff801660c060059830380166122a0059805d80166006a005983078016600b2005d844f801761032005d84a4801760f42005d80dc801760a2a09d0802cc1bac00b309b5002cc2bd400b305f7002cc17ec00b305ff002cc180c00b30607002cc00d400b3060f002cc059c00b30933002cc146400b30915002cc184c00b30611002cc25d400b3004b002cc252400b301ad002cc06d400b301b9002cc1ddc00b309d1002cc293c00b306e3002cc1e9400b30a35002cc1b7400b30159002cc159c00b30137002cc2d7400b3024d002cc24a400b303fd002cc0fac00b301d705dc4012e0dd6004b84da8012e0c1e004b828c8012e110e004b857a8012e02ce004b83098012e10b6004b857f8012e0c12004b80eb8012e0c0a004b83008012e0bfa004b82fc8012e0c76004b80298012e1316004b856e8012e0e8e004b82fa8012e049a004b83158012e1772004b831c8012e026e004b82818012e0106004b84768012e0e2a004b80bd82402006b060f001ac059c006b0519001ac184c006b0125001ac05cc006b01a5001ac2744006b0b3d001ac1c54006b06e3001ac1e94006b0567001ac185c006b002d001ac2524006b094d001ac2d74113d002d844d800b602a2002d844f81dda002300010008c18440023059d0008c0054002307c90008c1a44002308090008c18540023059f0008c0854002302410008c25ec0023097d0008c2e34002301f10008c1a6c002309150008c0a5c002302630008c25dc0023060f0008c184c002305090008c1874002308670008c1b1c002306090008c1814002306010008c17f4002305f90008c00d4002300590008c10ac00230af50008c0c7c002304330008c014c002305f70008c145c002305fb0008c17fc002306030008c181c002300110016c227c005b08190016c0394005b00270016c05bc005b07a10016c24cc005b009b0016c0694005b04210016c0264005b09110016c099c005b02870016c051c005b040b0016c075c0bd1001185c68004603e20011802c8004615ea001182fb800460bf6001182ff800460c060011830380046122a001181738004605ca0011830e8004610ce00118363800460c1200118302800460c02001182fe800460bf2001181f48004615ba001182fa800460c56001183098004612f6001181c8800460a3a001184be8004600a600118308800460b3a0011800a800460f920011821980046063e001184bb8004608560011834d800460d2200118404800460c2a001182cf80046042a001181208004600020011801a80046005a0011814b8004604c6001183078004601fa00118075800460e7e0011839e800460f2e001180568004604a20011802e800460c7a001180a3800460022004b82028012e123a004b82d48012e0096006384078018e104200638269823e2009709150025c0b9c0097060f0025c01c4009701250025c22ec009709e30025c0fd4009700df0025c072408210011803d800460022004b847c8012e0d66004b851b8012e0096006380388170a00bb0b8d002ec098c00bb01f1002ec25f400bb097b002ec245400bb061d002ec219c00bb06c7002ec182400bb0605002ec180400bb05fd002ec17e400bb0053002ec0e4400bb0613002ec147400bb0977002ec10ac00bb00fd002ec1cf400bb0251002ec1cfc00bb025d002ec1e5c00bb031f002ec03ac00bb0af5002ec17dc00bb05fb002ec17fc00bb0603002ec181c00bb03e9002ec2b7400bb05f5002ec184400bb059d002ec005400bb07c9002ec10cc00bb02e7002ec1a6c00bb0691002ec202400bb0615002ec167c00bb0215002ec0a5c00bb060f002ec26d400bb0405002ec2d5c00bb0011002ec106c00bb08f9002ec28dc00bb0125002ec278c00bb07cb002ec09cc00bb00df002ec108400bb0411002ec075c00bb0abb002ec2c9c00bb0205002ec086c0e51005984bb80166122a0059834d80166171a005980f88016612fa005984bd801660c22005982ce801660d2200598404801660c2a005982cf80166042a0059800a8016604820059800080166006a00598016801660c3a00598433801660f9200598131801660c1e00598309801660a120059802c80176088a005d82518017606ce005d81e78017605da005d831b801760036005d82548017605d6005d828b801760046005d828e8017609e2005d8018801761696005d833780176136a005d830d801760c0e005d8236801760c06005d8481801760f86005d82ff801760bf6005d82fb8017615c2005d82fa801760c56005d80e8801760d66005d8423801760a66005d829c801761346005d801f801760136005d8059801760c82005d83a78017613ee005d82838017609be005d84228017602da0098802cc25dc00b30915002cc1a6c00b30b8d002cc07c400b3097d002cc25ec00b30611002cc167400b30691002cc202400b30615002cc167c00b30215002cc005400b30241002cc000400b30035002cc00b400b3061d002cc1f2400b30297002cc098c00b30613002cc183c00b30119002cc016400bb0b01002ec1b0400bb036f002ec0c2400bb02d9002ec17dc00bb051d002ec00c400bb06ab002ec17ec00bb0afb002ec17fc00bb081b002ec05bc00bb0947002ec180c00bb006d002ec06a400bb075f002ec02bc00bb0607002ec0a1c00bb0147002ec29bc00bb0347002ec26d400bb005b002ec0cf400bb0333002ec020c0d01) (ReplayFast.packedGroup 4 0x970b8d0025c098c009706110025c1674009706910025c2024009706150025c167c009702150025c0a5c0097069b0025c0044009701f10025c2bd4009705f70025c17ec009705ff0025c180c009706070025c24540097097d0025c0004009700bb0025c00d40097060f0025c059c009709330025c1464009706eb0025c25ec009709b50025c0164009702870025c0504009701430025c016c0097006d0025c1e840097004b0037c274400df0b3d0037c1e9400df05670037c2d741031006d8288801b60a2a006d8029801b609e2006d8420801b6107e006d81c4801b60106006d809b801b603ae006d8518801b604ce05ee8025c05d4009706130025c1bac009709b50025c0194009700590025c0a1c00970af50025c17dc009705fb0025c17fc009706030025c181c009709150025c02ec009700350025c183c009701670025c24cc009705190025c2a840097004b0036c0fac00db03830036c0fbc00db03e70036c240c00db01d70036c2c0c00db06a3048d401960a3a0065828d80e120097060f0025c2bd4009705f70025c17ec009705ff0025c180c009706070025c2454009700bb0025c00d4009707a10025c0604009701b90025c0164009701430025c0504009706eb0025c26d4009706130025c1424009706110025c0194009708190025c25d40097004b0036c212c00db07770036c2d7400db015305494019615ea006582fb801960bf6006582ff801960c0600658303801960c1e))
def a13 : List (Nat × Nat) := [(8,0x3880c105802440f003e), (22,0x756357858010007f03881bc0d206403081600a8020), (26,0x35787102320f204001fc0f2071030816007c020), (37,0x7101820b005782440fe07103080f803c019), (46,0x5fa2e882b0150025), (49,0x8e01840aa03c0100074034014), (50,0x15809e04e00f407601e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb834d8002e0c26000b82848002e12de000b800d8002e136a000b801a8002e1602000b84c78002e0606000b819c8002e0bee000b828e8002e0062000b82fd8002e0f86000b82ff8002e0c06000b83038002e10e2000b82b88002e09f2000b83268002e0e82000b802e8002e0016004b84658012e0d7a004b810281892006b06eb001ac26d4006b026f001ac05dc006b01b9001ac2074006b017f001ac05cc006b0175001ac183c006b0167001ac1464006b0255001ac184c006b0509001ac1854006b0023001ac2a64006b0099001ac21c4006b0847001ac099c006b0607001ac20bc006b0637001ac180c006b01d7001ac17fc006b05ef001ac17ec006b0287001ac2b64006b05f7001ac20cc006b0673001ac1e04006b094d001ac09f4006b0af3001ac240c006b00b1001ac2d74006b0b4b001ac1d3c006b0b7b001ac013c006b0679001ac04240f0d00338307800ce00220033828c800ce000200338308800ce0b3a0033800a800ce0f92003384bd800ce12fa003385c6800ce03e20033834d800ce0d2200338404800ce0c2a003382cf800ce042a0033814b800ce04c6003384bb800ce0c2600338284800ce15ea003382fb800ce0bf6003382ff800ce0c0600338303800ce006a00338213800ce063200338582800ce071600338214800ce0a3a00338278800ce0c2e00338028800ce0096003380ba800ce02e6003384e0800ce1542003383a3800ce10e2003382b8800ce0c9a00338132800ce09aa00338359800ce0066005984818016613a6005983a08016607fe0059820b8016604a20059811781bfa00a300e70028c03b410e1004b83378012e0c6e004b83078012e02ce004b828c8012e0f4a004b844d8012e0c26004b83718012e1676004b83418012e10e2004b84a68012e034a09c0801ac2e34006b01f1001ac2bd4006b05f7001ac17ec006b05ff001ac180c006b0607001ac183c006b0011001ac059c006b0519001ac1bac006b0001001ac1844006b059d001ac0054006b07c9001ac25ec006b097d001ac1a6c006b0915001ac1a44006b0809001ac1854006b059f001ac0854006b0297001ac098c006b0613001ac1424006b00bb001ac00d40097031b0025c0e34009709eb0025c2ddc009704f10025c03140097056f0025c15c4009708190025c009c009707a10025c026c009701730025c0694009700990025c1c54009706f10025c157c00970189058b400d6122a003585c6800d603e2003584be800d6002200358000800d6017600358307800d602ce0035828c800d612f60035834d800d60c22003582ce800d60d2200358404800d60c2a003582cf800d6042a0035814b800d604c600358499800d6006a004b84c88012e05ee004b818e8012e062e004b82fc8012e0c2e004b82fe8012e0c02004b83028012e0c12004b83638012e00a2004b8025801660e2a00598371801660f4a0059814080166026a0059809b801660d060059818a80166061e00598141801661556005980e2801660d1e072e8028c25f400a30b8d0028c07c400a309910028c17e400a305fd0028c180400a306050028c182400a306c70028c1a6c00a3031d0028c185c00a3060f0028c059c00a306eb0028c1a4400a306150028c184400a302870028c051c00a3089b0028c0c4c00a3056f0028c04c400a309b50028c075c00a3005b0028c0c4400a305ef0028c0c3c00a300830028c141c00a3026705104012e0372004b80ba8012e0c26004b828e8012e0c1e004b80b38012e0c2a004b84a48012e0f02004b842d8012e0162004b80288018a006b0915001ac2e34006b01f1001ac25f4006b0011001ac0004006b00bb001ac2bd4006b05f7001ac25ec006b069b001ac0954006b0611001ac1674006b0691001ac2024006b0615001ac167c006b0215001ac0a5c006b0263001ac183c006b004b001ac0164006b01b9001ac00d400bf0053002fc13c400bf04f5002fc17e400bf0387002fc17f400bf0147002fc180400bf0949002fc181400bf085b0304400d6171a00358131800d60c22003582ce800d60d2200358404800d60c2a003582cf800d6042a0035814b800d604aa0035834d800d6000200358008800d603e20035857a800d60bee0035848a800d612fa0035805d800d600960035802c800d60bf6003582ff800d60c0600358303800d6006a005f83078017e0a32005f84bd8017e0c26005f82848017e0f42005f802f801b60282006d80a1801b6028e006d831e801b6070e006d8300801b60a3a006d8302801b60c12006d842e801b611ea006d82b8801b601fa006d8326801b60ab207e2802fc245400bf0b8d002fc07c400bf097d002fc004400bf0001002fc02ec00bf0263002fc184400bf059d002fc1a4400bf0809002fc185400bf059f002fc085400bf0297002fc1a6c00bf0af5002fc17dc00bf05fb002fc17fc00bf0603002fc181c00bf0035002fc183c00bf0519002fc1d1c00bf024d002fc1d1400bf0093002fc2a8400bf07a1002fc095400bf004b002fc016400bf017d002fc06e400bf0175002fc221c00bf0167002fc24cc00bf06eb002fc005400bf097b002fc184c00bf0509002fc252400bf0673002fc1e0400bf00a5002fc02c400bf00af002fc017c00db05710036c018c00db064d0036c0e1c00db02650036c280400db05c30036c0e0c00db007b0036c1ef400db03850036c2c740295005f842e8017e0caa005f857e8017e0c12005f805f8017e0c0a005f83c48017e0c02005f82728017e0bfa005f84068017e0bf2098a802cc183c00b30519002cc17ec00b305ff002cc180c00b30607002cc00d400b30887002cc059c00b30933002cc184c00b30611002cc274400b30b3d002cc293c00b306e3002cc1fbc00b307a5002cc28d400b30515002cc159c00b30137002cc1e8400b30745002cc2a8400b30617002cc206400b3085d002cc194c00b30655002cc024c00b30b5d002cc226c00b30609002cc1e2c00b3094d002cc181400b304cb002cc06bc00b30601002cc1e2400b3063d002cc017c017d) (ReplayFast.packedGroup 3 0x3582ff800d60c0600358303800d616ee00358182800d60d5608188005c2e34001702630005c00cc001706110005c1674001706910005c2024001706150005c167c001702150005c0a5c001701770005c06e40017081d0005c05cc001700110005c0004001700150005c1f240017097d0005c25dc0017060f0005c002c006b0b77001ac0d8c006b0637001ac2a64108d000b84bb8002e114e000b83048002e0c0a000b83008002e0bfa000b85c68002e04c6000b80198002e0c22000b82ce8002e0d22000b84048002e0c2a000b82cf8002e042a000b814b8002e02ee000b80dc8002e103a000b80ba8002e0c1e000b80088002e0a32000b83758002e0002000b800a8002e0526000b84bd8002e12fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1750025c183c009705190025c1bac0097097b0025c25f40097069b0025c18440097059d0025c1a44009708090025c18540097059f0025c0854009702970025c2e34009702630025c184c009705090025c15c4009706ab0025c218c0097064d0025c2624009702fd0025c26d40097005b0025c210400970503041f400d61602003582fb800d60bf6) (ReplayFast.packedGroup 0 0x25c06040097))))
def a14 : List (Nat × Nat) := [(5,0xe205e41820b004881fc0c003e), (25,0x7101820b004881fc07c01e), (26,0x4701e009c04c01c00c205a02b00ec03e018), (37,0x388179077030416009103c81840bc05501e00b803e018), (40,0x1abc1c007903001680b2019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7130014c04f40ec9000b83078002e0022000b828c8002e0dd6000b80008002e0c22000b82ce8002e002a000b83e48002e0526000b84bd8002e12fa000b834d8002e0d22000b84048002e0c2a000b82cf8002e042a000b814b8002e171a000b81318002e12ee000b80b38002e0066000b8005800a60052002d8016801060036004183d280106136a00418020801661602005981b28016606060059819c801660bee0059830b801660bf6005982ff801660c0600598303801660cde0059831b80166009e00598438801661366005984f880166035209088027c184c009f00310027c183c009f01670027c1464009f07a50027c15c4009f07a30027c13e4009f06e50027c1f34009f0b5d0027c02d413ed00418307801060a32004180208013e01da0b3a8020c183c008307ef0020c008c008306eb0020c26d40083026f0020c059c008305190020c1e94008302550020c184c008306110020c00d4008306370020c012c008300510020c181c008306030020c20a4008305ff0020c17ec008305f70020c20cc00830af30020c1484008304f10020c00c40083004f0020c1d0c0083024d0020c010400b3074f002cc179400b30059002fc094c00bf082f002fc069c00bf0221002fc203400bf025103894010609e200418307801060046004183a1801060c2600418018801060a4200418284801060082005f804f8017e016e005f84068017e1696005f81018017e1206005f83e18017e0132005f84fb8017e0cf2005f84598017e09b6005f80838017e143e005f8483825b200b30613002cc181c00b30603002cc17fc00b305fb002cc17dc00b30af3002cc00c400b306eb002cc26d400b30833002cc148400b3060f002cc1fbc00b30829002cc008c00b30167002cc146400b307a5002cc185400b30611002cc25bc00b3074f002cc20bc00b30253002cc088400b30971002cc2ee400b309f7002cc20c400b30137002cc140c00b30083002cc1f1400b30a1105ae4013e0c26004f80188013e09e2004f83078013e0046004f82848013e0c2a004f83088013e007a004f801f8013e0136004f80d28013e1696004f81018013e1206004f84b78013e0e9e004f804c8013e0cf2004f826f8013e021207868025c183c009701670025c1464009707a50025c184c009709d10025c1b8c009705150025c159c00970b5d0025c272c009701890025c0504009701a503c0400d60cde00358423800d60c0e00358073800d60c060035838a800d60bfe00358140800d6026e0035809e800d60bf600358418800d603ea072e8016c183c005b01670016c1464005b06130016c2ddc005b03cb0016c0d8c005b06370016c00c4005b002b0016c00f4005b003f0016c2d2c005b07ad0016c1e8c14e1002b84d1800ae1532002b80738211a0053060f0014c1464005306130014c1424005301190014c2cf4005300290015c2ddc0057002d0015c2c040057036d0015c0c14005705f70015c185c005700310015c17ec005706270015c17fc005706030015c181c0057066f0015c215c005708190015c27440057002b001ac206c006b0947001ac15bc006b009f001ac06a4006b0189001ac2a0c006b067b0364400b60c1e002d828c800b6167a002d808c800b602ce002d830a800b60c26002d84a1800b601e2002d8425800b60ebe002d82de800b613a2002d838a800b60c2e002d8058800b60312002d828a800b60ade002d82ad800b60c4e002d850d800b60d9208468014c04640053060f0014c059c005300290016c1a7c005b09430016c03c4005b075f0016c05440e2900298307800a602ce0029828c800a60f4a0029859e800a602320029848a800a61602002982fb800a60bf6002982ff800a60c0600298303800a6005a0029801a800a60052004b84e78012e034e004b840c8012e1096004b830b82422006b060f001ac059c006b0119001ac1464006b0b3d001ac1e94006b0b01001ac17dc006b05fb001ac17fc006b0603001ac181c006b002d001ac1854006b0613001ac02c4006b0031001ac2ec4006b0989001ac0c1c006b01b5001ac17e4006b0617001ac17f4006b0601001ac1814006b0609001ac1b1c006b0b37001ac2174006b0b6b001ac226c006b0933001ac1dd4006b06e3001ac00ac006b00df001ac0374006b08f1001ac1f7c006b0759001ac1dec006b04df001ac042c0e45002d8094800b60352002d8425800b60ebe002d830b800b61136002d842b800b6005a07148014c2c04005305f70014c17ec005305ff0014c180c005306070014c183c005305190014c2cf4005301190014c059c005306eb0014c1854005306130014c2af40053084d0014c273c005305d30014c2174005308190014c00a4006b0609001ac25d4006b0605001ac1804006b05fd001ac17e4006b0989001ac2b7c006b062f001ac18ac006b00350025c1f0c0097063b0025c26d400970bbb0025c18f400970a01031c400d60c260035828e800d60c0a00358300800d60bfa00358129800d60bee003582fd800d60bfe00358307800d60a3200358375800d60da600358359800d60c7a00358127800d609ca003583a0800d60a2a003583b1800d6139a0035809b800d60c460035831c800d6164e0bb88005c00cc0017060f0005c0044001701670005c1bac001700010005c18440017059d0005c0054001707c90005c25ec0017097d0005c1a6c001702550005c1a44001708090005c18540017059f0005c0854001702970005c2e34001702630005c184c001701750005c05dc001701b90005c05ec0017081d0005c002c006b0119001ac2af4006b084b001ac1d7c006b05bd001ac185c006b0287001ac0294006b00b1001ac02bc006b07ad001ac2134006b05d3001ac2c04006b0029001ac17dc006b05fb001ac17fc006b0603001ac181c006b00350025c25bc009701470025c012c009f085d0027c2064009f06550027c1824009f089b0027c1e1c009f06050027c1394009f06010027c17f4009f063d0027c26d4009f005b0027c18ec009f005d0027c04ec0ed5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2982c8800a612260029828d80ed200370611000dc167400370691000dc202400370615000dc167c00370215000dc005400370241000dc002c0037060d000dc219c0037060f000dc004400370519000dc1bac00370001000dc1f240037097b000dc25f40037069b000dc0a5c00370b8d000dc098c00370977000dc184c003704af000dc2bdc003704a7000dc0bbc0037036b000dc0f4c00370637000dc006c005300230014c1474005304f10014c00c40053066f0014c00ac005309b50014c181c0053003d0014c00fc005301730014c11c40053080d0014c080c005307ad0014c1d3c005305e50014c0744005302510014c1254005309590014c094c0053049b0014c211c0053021f0014c15c40053) (ReplayFast.packedGroup 2 0x5700f10015c219c0057060f0015c146400570af30015c1b0c005705f70015c2bec005705fb0015c05ac005705ff0015c1e0c005706030015c1454005706070015c0114148900298078800a60c1e0029828c800a60c26002982b8800a60dda002983b2800a6139a002981e1800a605020029809b800a60756002984d4800a604ca))))
def a15 : List (Nat × Nat) := [(5,0x3880c105802440fe03e), (13,0x7101820b0048818007c01f), (20,0x38817807f030413809104001f80f2071030815403e019), (21,0x1da838817804e02000f807903881840b4054010007c038019), (26,0xdd817805c02dc1600af04882000f207603881680a8019), (37,0x38187102f008003f81e40e205801f008003e019), (39,0xe061c40bc02000fe07903901c40aa03e016808003e01d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f90005c0004001706110005c1674001706910005c2024001706150005c167c001702150005c0a5c00170b8d0005c098c001709770005c265400170af50005c1034001704430005c10f4001705f70005c1b84001705fb0005c10dc001705ff0005c04dc001700e10005c180c001705d10005c1ddc001706070005c2d4c00170b790005c164c001705950005c109400170ad70591400060c22000182ce800060d2200018404800060c2a000182cf80006042a0001814b80006171a00018131800060da200018309800060c1e0001848a800060d36000180f88000612fa000184bd80006002a00018149800060482000183e4800060002000b85ad8002e017a000b805c8002e0112000b80488002e011e000b80548002e15ea000b81748002e0876000b82ed8002e160e000b81918002e072a000b821b8002e0c1a000b82208002e081a000b82fb8002e0c36000b800b8002e0176000b82788002e10ce000b84da8002e0bf6000b84078002e14b2000b82048002e0bfe000b801e8002e02e6000b82b78002e0ae2000b84818002e0f86000b83018002e0dc6000b838a8002e006a000b83648002e0d66000b83038002e026a000b809b8002e0506000b81258002e102e000b820a8002e0ba2000b835f8002e038a000b80fa82b52000306110000c1674000306910000c2024000306150000c167c000302150000c0054000302410000c0a4c0003097b0000c25f400030b8d0000c07c4000309150000c098c0003060f0000c184c000305090000c0004001700110005c14640017000b000dc183400370867000dc1b1c00370609000dc181400370601000dc17f4003705f9000dc006c00470af50011c176c00470b070011c0c8c004703950011c014c004705f70011c02ec0047051d0011c17ec004705ff0011c180c004706070011c008c004f08190013c15c4004f00fd0013c009c005301750014c1cf40053079700674009e0022002783088009e0b3a002783488009e10120027830a8009e0b3e0027810a8009e002a002781208009e0016002783068009e10ce002785c68009e03e20027800d8009e15ea002782fb8009e0bf6002782ff8009e0c06002783038009e0002002780118009e1032002782b88009e0c26002784bd8009e072a0027828e8009e122a002784be8009e0526002782ed8009e0176002783638009e0c12002783028009e0c02002782fe8009e0bf2002780298009e0f920027821b8009e0646002783078009e0a320027814b8009e04c6002782848009e0f06002783b28009e139a0027804b8009e05020027809b8009e082a002783a28009e0ba2002783208009e04ca09a88011c245400470b8d0011c07c40047097d0011c006c004700110011c0004004706110011c1674004706910011c2024004706150011c167c004702150011c002c004700150011c0a4c004705db0011c02ec0047097b0011c09040047060d0011c219c004706c70011c1824004706050011c1804004705fd0011c17e4004700530011c1f24004704370011c0c8c0047060f0011c1464004702970011c098c004706130011c14240047016b0011c009c004707a10011c026c004701730011c0264004707150011c099c004702810011c04d4004701370011c1054004705d10011c07140e5d001b80058006e0002001b83088006e0b3a001b800a8006e0f92001b83488006e1012001b830a8006e0b3e001b810a8006e0482001b84bd8006e12fa001b83098006e0c1e001b800d8008e0046002984cc800a607b6002981b9800a610fe00298278800a6006200298376800a6143608468011c006c004706110011c1674004706910011c2024004706150011c167c004702150011c0054004702410011c002c0047060d0011c219c0047060f0011c0044004705190011c00040047097b0011c25f4004702970011c2e34004702630011c184c004705090011c008c00530b010014c1b040053030d0014c17dc0053051d0014c17ec005305ff0014c180c005306070014c215c005300290015c00ac005b0afb0016c15c4005b06ab0016c13e4005b07650016c2734005b063f0016c0a04005b01370016c0d44005b02650016c26a4066d002b8306800ae0d82002b8014800ae10ce002b8580800ae0bee002b82fd800ae0bfe002b8301800ae0c0e002b842b800ae0c26002b8018800ae0c1e002b80b5800ae1036002b838a800ae1706002b8140800ae026a002b809b800ae04ce002b81a8800ae066e002b80e281cba005306130014c00c40053060f0014c05d4005301770014c1aac0053081b057d4008e0036002383088008e0b3a002383488008e10120023830a8008e0b3e0023810a8008e002a002381208008e0016002383068008e0c1e002380088008e0a32002380008008e12f60023812a8008e052e002385c68008e04c6002383098008e004600298078800a60052002b80b9800ae02ee002b84d1800ae1396002b8443800ae1532002b8361800ae073a002b858d800ae09e6002b857d800ae022a002b80b5800ae0fca002b840d800ae0d3e002b83ac800ae09c2002b8069800ae006e002b8369819fa005300110014c006c005300f10014c183c005300230014c18440053059d0014c1a44005308090014c18540053059f0014c0854005300150014c09040053000b0014c1834005308670014c1464005306eb0014c0004005302930014c25ec0053069b0014c0a5c00530b8d0014c098c005306130014c00a40057002b0016c1474005b04f10016c00c4005b080f0016c286c005b003d0016c00fc005b00550016c0324005b015d0016c211c005b08190016c2034005b0b4b0016c080c005b0b2b0016c1d3c005b05e50016c181c005b02510016c09e4005b011f0016c20d4005b02530016c20bc005b06030016c087c005b05ff0016c2aec005b05fb0016c0934005b013d0016c0304005b07150016c1d94005b07c50016c0a14005b00950016c144c005b056f0016c186c005b07550016c1dc4005b02870016c1b54005b08310016c016c1055) (ReplayFast.packedGroup 3 0xa1000dc000400370b8d000dc098c00370691000dc202400370987000dc18f4003703bd000dc0b240037080d000dc28f40037000d000dc2e441065001783068005e0c2a001783098005e014e001780508005e0002001783088005e16a6001780088005e0b22001781658005e08ce001785da82d3a002b060d000ac219c002b06c7000ac1bd4002b0615000ac184c002b00a9000ac0284002b03ab000ac2604002b02c3000ac2034002b0b7b000ac28f4002b0251000ac0034002b062d000ac092c002b044d000ac08bc15d100118308800460b3a001185a98004603ea001182c9800460e5e001180de8284a001702810005c1834001708670005c1b1c001706090005c1814001706010005c17f40017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1582b3800560a26001585c68005604c60015837a800560002001583378005610fe001584cd800560f92001584cc800560dc60015809a80056026e0015800b8005610620015800a8008e0bf600238301817fa0037060d000dc219c003706c7000dc182400370605000dc18040037025b000dc185400370613000dc02a40037060f000dc02e40037) (ReplayFast.packedGroup 1 0x56101200158348800560c22001582ce800560db20015830a800560b3e0015810a80056052e001583078005601220015838a80056050200158044800560f06))))
def a16 : List (Nat × Nat) := [(0,0xe20304160091), (5,0xe205801fc0c1058027812407e03e01e40d206102c015005c01e), (8,0x1c407403241820b005782a413e092), (10,0x35787102f012c08e03f81820b0057827c0fc07c03c816007e019), (13,0x7102380fe06082c015c09c03f018407e019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27814b8009e03fe002784668009e0752002781d28009e0efe002781428009e1756002782cb8009e0b32002785788009e15da08a08011c2024004706910011c18440047059d0011c1b64004709a50011c18540047059f0011c275c004700010011c0abc004702ad0011c0aac004709b90011c1e44004702a90011c0a9400470a730011c1774004705970011c166400470af10011c2bb411410015828a80056034600158308800560b3a001583488005610120015830a800560b3e0015810a800560486001584d28005613ae0015812d800560c26001580558005601420015800080056052e001585b080056002a0023815c8008e056e0023815d8008e1026002383bf8008e1372002383c88008e04f2002381428008e056a002381598008e03a60952800ac096c002b0611000ac1674002b0001000ac2d84002b060f000ac023c002b0173000ac2e34002b0263000ac1ccc002b024d000ac1454002b01a3000ac0604002b0809000ac2694002b0615000ac167c002b09d7000ac184c002b00ab000ac0284002b0691000ac0854002b0297000ac000c002b0005000ac00540047001b0011c0384004707730011c09e4004700210011c0fdc004703eb0011c1dfc004709b90011c0a14004703ed0011c074c12a500218308800861012002184d2800860c2a002182cf8008613ae002182ce800860d22002180fa80086119a00218397800860806002181fd80086044e002181148008615da0021856880086040e070e800dc0fc4003708cd0200400560c220015830780056011e001580b980056171a00158131800560e66001580028005600060015812d800560b3a001580008005616c200158126800560dea00158278800561616001582fb800560bf6001582ff800560c0600158303800560cde0015843f800560a2a001582888005602f6001580c0800560c2a0015830980056015600158050800560d2200158404800560b3e0015810a80056052e0015800a8006e0862001b84f58006e16ee001b84c28006e07e2001b82078006e1132001b85308006e03ea001b81278006e1256001b820c8006e0e12001b80108006e126e001b82c98006e14f6001b85908107a002b0515000ac1444002b01a3000ac05ec002b0791000ac0214002b09b7000ac24ac1131000b85c68002e04c6000b837a8002e0c22000b83078002e011e000b80488002e0112000b83098002e0172000b80008002e0b3a000b83488002e1012000b830a8002e0b3e000b810a8002e052e000b83068002e10ce000b83638002e0c12000b83028002e0c02000b82fe8002e0bf2000b8005800560a220015828a8005609e200158585800560bee001582fd800560c7a001582ff800560c060015830380056002e00158078800560f06001580b98005602f60015839980056049a0015800a8006e132a001b85838006e0006001b80028006e1132001b81fc8006e082a001b80fa8006e0e5e001b85af8006e0456001b82048006e086e001b8042824aa002b024d000ac17dc002b05fb000ac17fc002b0603000ac181c002b066f000ac21fc002b04f1000ac1444002b060d000ac219c002b06c7000ac1824002b0605000ac1804002b05fd000ac17e4002b0b8d000ac098c002b06f5000ac1844002b059d000ac1a44002b0809000ac184c002b06d9000ac0524002b0b1b000ac000c002b0005000ac2264002b03ab000ac0f0c002b01f5000ac0044002b0b5f000ac08ac002b063b000ac2664002b008504954002e0c22000b83078002e011e000b80448002e171a000b81318002e002a000b80788002e0016001b80b981d12002b060f000ac184c002b00b9000ac005c002b0607000ac180c002b05ff000ac17ec002b05f7000ac20ac002b0af5000ac2e34002b0263000ac1bd4002b0017000ac181c002b0603000ac17fc002b05fb000ac17dc002b0b0b000ac0004002b0b15000ac1844002b060f000ac023c002b0089000ac1674002b0691000ac1854002b0613000ac00540037003d000dc1e9c00370743000dc20a40037024d000dc000c00370831000dc2904003701f5000dc0044003704c7000dc1124003702f5000dc1c240037022b000dc08a400370ae1000dc2cfc00370593000dc12f400370b21000dc17d400370085000dc03840037082f000dc18ac1485001585c68005604c60015837a80056002e00158303800560c06001582ff800560bf6001582fb8005616160015800080056162a0015830a800560c2600158054800560c220015830780056011e001580448005601720015805080056002a001b84068006e16f6001b802a8006e001a001b841a8006e0e86001b800182272002f060d000bc219c002f0b8d000bc098c002f0611000bc1674002f0691000bc2024002f0615000bc167c002f0215000bc19bc002f0693000bc21a4002f087f000bc1864002f0621000bc0924002f08d504cd40056171a00158131800560dea0015830a800560c2600158054800560c1e001583088005601120015804680056017200158050800560002001582ce800560d2200158404800560b3e0015810a800560c0e00158301800560bfe001582fd800560bee0015858a8005616160015839f80056101a001585bd8005602020015812880056001a0015841a800560b8a0015841980056113a001580ff80056000600158451800560e020015813280056045e001583b380056097e00158264801da00170b8d0005c098c001706f50005c1854001706130005c02a4001706110005c183c0017008f0005c0244001700890005c02e4001700a10005c00040017059d0005c1a44001708090005c167c001702150005c0a5c001709770005c0a3c001700f10005c1e0c00170baf0005c1784001707450005c1c54001705710005c00f4001700690005c002c002b06d9000ac006c002b0015000bc181c002f0603000bc17fc002f05fb000bc17dc002f0b15000bc2c2c002f080d000bc2dec002f0251000bc0034002f0835000bc20cc002f01ff000bc1cdc002f0701000bc08bc0e61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb8d000ac098c002b06f5000ac13c4002b0b0b000ac17dc002b0515000ac068c002b0173000ac1844002b0809000ac002c002b09a5000ac1854002b0613000ac02ac002b060f000ac023c002b00b9000ac0284002b0001000ac1674002b0691000ac167c002b0215000ac0a5c002b0733000ac0934002b00150011c20f40047063d0011c1804004706050011c1824004706ad0011c1b1c004708e90011c2cbc004708670011c182c0047077f0011c26e4004707910011c2cd4004702850011c20dc0047063b0011c09fc004708e70011c074c00470ae30011c0a9c004700030011c0e7c004701f705af400560c220015830780056011e001580b980056171a00158131800560e6600158126800560dea001582788005616160015812b800560a2a001580d1800561012001584d2800560c2a001582cf8005613ae00158309800560156001582ce800560d220015800a8008e0db2002380118009e0006002780028009e004e00298014800b6005a003180fa800c60e5e00318384800c60b66003182c9800c615e20031848d800c61426003183dd82bb2005b03a90016c1e440745002b85788246a005308090014c1a44005306110014c1674005306d90014c2094005303b10014c0eb4005301f50014c0044005307090014c08a4005305930014c2bb400530af1053e4009e1012002783488009e0c22002782ce8009e0db2002784d28009e0c2a002782cf8009e13ae002783098009e0156002780508009e042a) (ReplayFast.packedGroup 0 0x2b))))
def a17 : List (Nat × Nat) := [(5,0x1c407f030416007e03080fc03c019), (10,0x7102f20c105801f80c205801f8078032015), (11,0x1abc3880fe06082c00fc078), (13,0x3880fc07802e015e09e03800b005001e), (16,0x7101fe0c105802bc15209e044012005801e), (21,0x7101dc0b0057827c124084)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2970001c25dc0007002f0001c097c000701010001c00b40007070b0001c27ec0007003d0001c0644000707a70001c1d0c0007071d0001c0934000702850001c00c400070b150001c000c006b0035001bc18f4006f0485001bc1144006f09b9001bc04fc006f047b001bc20cc006f0043001bc083416bd00358000800d6171a00358131800d60c22003582ce800d60d2200358404800d60c2a003582cf800d6042a0035814b800d613ae00358121800d600620035858a800d60c3a00358433800d60d8e0035837a800d6006a0037811a800de006e003f8303800fe0c66003f806c829ea006f0285001bc1844006f059d001bc1a44006f0809001bc1854006f059f001bc0854006f0243001bc275c006f0603001bc20a4006f05ff001bc17ec006f0893001bc20c4006f013f001bc07d4006f0011001bc12dc006f0709001bc16cc15d9003585c6800d604c60035837a800d60c22003582ce800d600560035801a800de0c06003782ff800de0bf600378418800de03ea003782c981c22006b0b8d001ac098c006b06f5001ac00ac006b061d001ac219c006b06c7001ac1824006b0605001ac1804006b05fd001ac1844006b059d001ac1a44006b0809001ac1854006b059f001ac0854006b0297001ac181c006b066f001ac1a4c006b0819001ac21fc006b0ac9001ac2384006b013f001ac18cc006b0a95001ac076c006b0033001ac29f410450031830e800c610ce00318363800c60c1200318302800c60c02003182fe800c60c2a003182fb800c60bf60031831e800c60bfe00318301800c60c0e00318337800c60d260031840c800c610fe00318564800c611c20031809f800c60c660031831d800c6046a003180ff821da005f06110017c1674005f06910017c2024005f06150017c167c005f02150017c090c005f061d0017c219c005f06c70017c1824005f06050017c1804005f05fd0017c2694005f09d70017c2e34005f02630017c1bd4005f06130017c02ac005f060f0017c023c005f00890017c02e4005f02970017c2c2c005f05f70017c17ec005f063d0017c17fc005f06030017c181c005f066f0017c1a4c005f08190017c21fc005f0ac90017c03d4005f00310017c1d0c005f002f001ac0934006b0265001ac144c006b0023001ac067c006b08e1001ac18cc006b0235001ac00cc006b005d001ac07d40e11003385c6800ce04c60033837a800ce04b600338000800ce0c2a003382cf800ce0c22003382ce800ce03fe0033839c800ce10ee0033834c800ce15ae003380e782d82006300f50018c219c006305f70018c17ec006305ff0018c180c006306070018c1a4c006306c70018c1824006306050018c1804006305fd0018c18440063059d0018c1a44006308090018c18540063059f0018c0854006302970018c2e34006302630018c184c006301250018c063c006308e10018c271c006309b90018c18cc006302850018c04fc006308890018c18b4006302350018c18ec0063027f0018c1ce4006308e70018c076415c5002f8404800be0c2a002f82cf800be0c22002f84eb800be0b3a002f8348800be042a002f8121800be171a002f8131800be0dea002f8585800be0bee002f82fd800be0bfe002f8301800be0c0e002f8337800be10fe002f830e800be10ce002f8349800be1592002f8437800be10d6002f8307800be0c26002f805c800be0d8e002f8304800be0c0a002f8300800be0c7a002f82fe800be0bf2002f8047800be0112002f8050800be0002002f83d3800be0e86002f8311800be049a002f8013800be0db2002f84cb800be0006002f81d3800be03ea002f8008800be0e12002f82d9800be0b26002f8576800aa004f024d0013c17e4004f0b8d0013c098c004f06f50013c0004004f06110013c1674004f06910013c2024004f06150013c167c004f02150013c0a5c004f09950013c2b74004f00030013c0384004f05f50013c18e4004f062b0013c07d4004f00210013c2264004f072f0013c0214004f013f0013c0024004f028105c5400560c22001582ce800560d2200158404800560c2a001582cf80056042a00158005800560486001584d28005613ae001585c68005604c60015837a800560c2600158054800560c1e001580478005601120015805c8005601420015800080056052e001580ba8005602e6001580c08005603460015800a8009e0e8a002783d08009e0e86002780788009e01d60027830e8009e10ce002783638009e0c12002783028009e0c02002782fe8009e004e002f82b3800be0052002f8016800be1616002f82fb800be0bf6002f831e800be0bfe002f8301800be0c0e002f8337800be0d26002f840c800be10fe002f8564800be138e002f807a800be050a002f809f800be11c2002f831d800be112e002f8319800be03fe002f8001800be046a002f843b80ae2005b0101039f400a6087e0029830f800a609860029836c800a60c32002981f0800a610fe002984ec8211a004f0b8d0013c098c004f060f0013c1844004f00890013c05cc004f008f0013c1d14004f00eb0013c03c4004f07a10013c068c004f01750013c1bd4004f06150013c184c004f00a90013c0284004f00010013c1674004f06910013c2024004f059f0013c0854004f02970013c1424004f064d0013c13f4004f00230013c181c004f06030013c17fc004f05fb0013c17dc004f0b150013c2c2c004f0ae10013c1e74004f0a470013c17d4004f0a3d0013c0bcc0c550023830e8008e10ce002383378008e0d26002384348008e10320023843f8008e0c32002384e28187a002b01a3000ac05cc002b0611000ac1674002b0691000ac2024002b0615000ac167c002b0215000ac002c002b0243000ac2694002b0b8d000ac098c002b06f5000ac0a5c002b0613000ac183c002b0515000ac13c4002b0b0b000ac17dc002b05fb000ac17fc002b0603000ac181c002b066f000ac21fc002b00150011c03c40047002f0011c1874004708670011c1a4c004708690011c2084004706190011c27140c3d) (ReplayFast.packedGroup 4 0xb8d0017c098c005f06f50017c184c005f00a90017c02ac005f00a70017c183c005f00910017c0234005f00b90017c0284005f00010017c0a5c005f00e50017c1e84005f003d0017c01a4005f01250017c063c005f002d0017c2c2c005f05f70017c17ec005f063d0017c17fc005f06030017c181c005f066f0017c1a4c005f087f0017c2b24005f09b90017c18b4005f002f0018c00c4006f08cf001bc144c006f0035001bc18ec006f0b4f001bc0ae4006f06d904cb400d60c22003582ce800d60d2200358404800d60c2a003582cf800d6042a00358121800d60c3a00358433800d60d2600358363800d60c1200358302800d60c02003582fe800d60bf2003585c6800d604c60035837a800d600020035814b800d603fe00358451800d60b2e003582cc800d615da00358590800d6005600358210800d6132a0035806c829ea0063060f0018c1844006300890018c1854006306130018c0284006305090018c0a140063018d0018c04fc006306410018c18ec006302650018c07fc0df9002f80c7800be024a002f83cf800be0eea002f838e800be02aa002f80a7800be0a7a002f83ec82222000706110001c1674000706910001c2024000706150001c167c000702150001c090c0007061d0001c219c000706c70001c1824000706050001c1804000709d70001c2e34000702630001c1bd40007025b0001c184c000700a90001c02ac0007060f0001c023c000700890001c02e4000700a10001c00040007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x59d0017c1a44005f08090017c1854005f059f0017c0854005f02430017c1874005f08670017c1b1c005f06090017c1814005f06010017c17f4005f05f90017c275c005f) (ReplayFast.packedGroup 0 0x17c1844005f))))
def a18 : List (Nat × Nat) := [(1,0x1c407f830416007d03c01840ac05401f8078032014), (10,0x1c40bc830416007e03080fc03c019), (17,0x1abc2f80fc07c02000f007403081580a803b), (19,0x17e8ba21c407f83041600af04f01f40e206102400f004802200f0064024009), (20,0x11c07e03e01820be05c02c00f807803901840ac05402000ec03c019), (22,0x8e01f40c203c0100074034014), (23,0xe203fc1820b003e81e00c205701f8078032014), (25,0x1c4077033c1820b005782b4148019), (26,0xd5e1c40b003fc19a0c105802bc15a07d03c018403c019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58302800160c02000582fe800160bf20005856f800160c1e000583098001601720005831e80016134a000583378001610fe000583498001610d20005830c800160c3e000584eb800161592000580558001601420005814b8001601c2000585308001612c6000583168001601ea000580178001610420005800280026004e0009836c80026001200318318818aa005f06110017c1674005f06910017c2024005f06150017c167c005f02150017c090c005f061d0017c219c005f06c70017c1824005f06050017c1804005f05fd0017c2694005f05f70017c17ec005f05ff0017c180c005f06070017c19bc005f087f0017c1a4c005f08690017c1864005f061f0017c275c005f0ac90017c0494005f018f0017c00d4005f0791031d40026101200098348800260c22000982ce800260db2000982fb800260bf6000982ff800260c0600098303800260cde0009843f800260c3a00098433800260d26000985648002601c200098363800260c1200098302800260c02000982fe8002610d20009830c800260c3e000985c68002604c60009837a800260c2a000982cf80026042a0009814b800260c1e00098410800261472000980028002611320009831c800260782000984668002600220009831d8002605020009809f80026010a0009800482e2a005300f103c14000e0c22000382ce8000e0d22000384048000e0c2a000382cf8000e042a000381218000e134a000384eb8000e04b6000383078000e011e000380468000e0c260003805c8000e00020003814b8000e171a000381318000e000600298017800a605a60029821f800a6097600298243800a609820029830f800a6098600298070800a60db20029830c800a607c20029843f800a60cde00298303800a60c06002982ff800a613ca00298018800a601ca00298075800a6108e00298014800de01ee0037801e800de00ae00378093800de11c20037852a800de093e00378230800de046a003780ed829f2006304c10018c130c0063061f0018c18640063087f0018c19bc006306070018c180c006305ff0018c17ec0063060f0018c184c006300b90018c121c006306150018c02a4006300a70018c18440063008f0018c0224006300a10018c1d14006308790018c00f4006300690018c018c0063095b0018c29dc006308330018c127c006301ff0018c08d410ed002f8308800be1012002f84d2800be0006002f8305800be10ce002f8363800be0c12002f8302800be0c02002f82fe800be0bf2002f830a800be0b3e002f84eb800be171a002f8131800be0dea002f8307800be011e002f8048800be0112002f8309800be0172002f8000800be0b3a002f8348800be042a002f814b800be01e2002f83c1800be0bc2002f83a2800be0e2a002f82b3800be00d2002f8140800be005e00318018800de0cde0037843f800de130a0037809b800de026a0037801b800fe0bf6003f831e800fe0bfe003f8311800fe007e004185ca80106010a004184ca80106002202c0801fc1844007f0809001fc2694007f060b001fc219c007f06c7001fc1824007f0605001fc1804007f05fd001fc1854007f059f001fc275c007f059d001fc00fc008306390020c23340c75003f8308800fe1012003f84d2800fe0002003f82ce800fe0d22003f830a800fe0b3e003f810a800fe052e003f85c6800fe04c6003f858a800fe15ea003f8070800fe0022003f83bb800fe0896003f8089800fe03fe003f822a800fe046a0876801bc2e34006f0263001bc183c006f0611001bc0224006f008f001bc1d14006f003d001bc1bd4006f0615001bc184c006f00a9001bc02e4006f00a1001bc0004006f059d001bc1a44006f0809001bc167c006f0215001bc0a5c006f05f7001bc20c4006f0b15001bc2c2c006f0935001bc2034006f000d001bc20cc006f08cd001bc1644006f0b4d001bc11dc006f047d001bc29d415cd003185c6800c604c600318307800c60c2200318044800c6011e00318078800c60e8a0031801e800c61012003184d2800c60c2a003182cf800c613ae0031837a800c60c2600318054800c6017200318050800c60002003182ce800c60d220031810a800c6052e00318303800c60c06003182ff800c60bf600318415800c60bee0031858a800c616160031857a800c6126a00318406800c6106a00318128800c6001a00318419800c6113a003180ff800c6026e00318451800c60f7e0031825c800c60b2e00318576800aa005f0b8d0017c098c005f060f0017c1844005f00890017c023c005f00f10017c1d14005f00690017c00f4005f00910017c1674005f06910017c2024005f06150017c167c005f02150017c0a5c005f07830017c15c4005f07150017c1bd4005f06130017c02a4005f00b90017c0284005f00010017c00bc006306070018c180c006305ff0018c17ec006305f70018c2c5400630b0b0018c24d40063092f0018c2034006308350018c211c0063000d0018c21fc0063089d0018c04dc1309002f8308800be0b3a002f8348800be1012002f830a800be0b3e002f810a800be052e002f8307800be0122002f838a800be0502002f8044800be0f06002f82b8800be0ade002f8289800be0c16002f8433800be0d8e002f8304800be0c0a002f8300800be0bfa002f82fc800be0c26002f8053800be0172002f8050800be0002002f85c6800be04c6002f8337800be1032002f843f800be125e002f84c2800be1616002f8371800be026e002f809a800be0bee002f85d4800be0c72002f8311800be0c7a002f8466800be0022002f831d800be132a002f854482d3a0007060f0001c1844000700910001c02240007059d0001c1a44000708090001c18540007059f0001c0854000702970001c000c005f00f10017c15b40f05000385c68000e04c6000383088000e0b3a000383488000e10120003830a8000e0b3e0003810a8000e052e000383098000e0142000383078000e0112000380478000e0156000380188000e005e00028018c03ac006308d30018c063c0e89) (ReplayFast.packedGroup 3 0x6c70002c1a4c000b08690002c1824000b0ac90002c1864000b06050002c187c000b06010002c17f4000b063d0002c0024000b00050011c0394004708190011c008c005f00f50017c067c005f01970017c2384005f06330017c08d4005f00270017c18ec005f013f05a74009e171a002781318009e0dea0027830a8009e00660027839c8009e0b2e0ad68004c1874001308670004c1b1c001306090004c1814001306010004c17f4001305f90004c05240571000585c68001604c60005837a800161616000582fb800160bf6000582ff800160c0600058303800160c22000582ce800160d2200058404800160c2a000582cf80016042a00058121800160c3a000584378001610ce00058363800160c12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10001c1674000706910001c20240007059f0001c0854000702970001c2e34000702630001c1bd40007000b0001c275c000709a50001c090c000700150001c000c000b04ef0002c1444000b05150002c13c4000b04f50002c2c2c000b05f70002c17ec000b05ff0002c180c000b06070002c19bc000b087f0002c00a4000b061d0002c219c000b) (ReplayFast.packedGroup 1 0x1c1854000706130001c029c0007060f0001c1844000700910001c0224000700b90001c02840007))))
def a19 : List (Nat × Nat) := [(1,0xe2030416007e03080fc03c019), (4,0x7c030417c0b80580284120078020007802a010), (19,0xe203b819e0c105802bc15a019), (20,0xbc02000f207603a0184070019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3780ff800de1766003782cc800de11460037834c800de0dfa003780f3800de0b160037835b800de0b6a0037848c80bda006702970019c167c006700350019c07fc006705990019400d6080e00358200800d6026e002e8019c181c0067066f0019c21fc006702970019c00cc006b0b2f001ac0adc006b0b77001ac2614006b0401001ac107c006b056d001ac0404006b08a3001ac1a64006b06fd001ac0364006b077d001ac258c006b062d001ac0944006b0285001ac0674006b0857001ac032c0ec10033809b800ce005e0033815d800ce080e00338070800ce010e00338451800ce1582003385be800ce083a003380af800ce0a2207988017c15b4005f01010017c1b3c005f01a303be400560c0e001583378005610fe0015814b8005604c6001582cf800560c3a0015856480056087e0015815c800560b8e001582028005610ce001580438005603fe001582cc800560d8e00158452800561146062c8002c000c000b0b8d0002c1844000b0b550002c2c24000b05f70002c17ec000b05ff0002c180c000b06070002c1674000b06910002c2024000b06150002c167c000b02150002c090c000b09a50002c275c000b06130002c02a4000b00ab0002c029c000b060f0002c0244000b00890002c0234000b00a10002c0004000b02970002c00bc000b023b0002c08f4000b02350002c08cc000b00350002c1a94000b0aed0002c00dc000b00330002c0054000b000502e3400de0002003784bb800de171a00378308800de0b3a00378348800de0c2a003780fa800de168a003782ca800de16a600378384800de0b6200378114800de03ca003782c1800de0bba00378386800de0b1e070a801ac2e34006b0611001ac2d54006b0b09001ac17dc006b05fb001ac17fc006b0603001ac181c006b059d001ac1a44006b0809001ac1854006b059f001ac0854006b0243001ac2694006b09d7001ac0004006b0297001ac098c006b06d1001ac1b64006b01ef001ac00dc006b0035001ec00f4007f01f5001fc2d14007f08e3001fc07a4007f0a13001fc2a3c007f0593001fc2d4c007f0709001fc2b9c007f057b001fc1c14007f05b102cd400be0006002f85c6800be0c22002f85aa800be1612002f82fb800be0bf6002f82ff800be0c06002f8303800be0b3a002f8348800be1012002f830a800be0b3e002f810a800be0486002f84d2800be13ae002f8309800be0152002f8055800be014e002f8307800be0122002f8044800be011a002f8050800be0002002f814b800be04c6002f8368800be005e003f836c800fe03de003f8015800fe006e003f801a800fe007a003f80fa800fe14fa003f82c9800fe0e1e003f80f5800fe16a6003f8384800fe041e003f8103800fe0d72003f838d800fe0af6003f82dc800fe0b36003f82d882b42007b02f9001ec0cd4007b029d001ec0cc4007b056d001ec040414c50035801e800d6007e00358041800d6026e0035801a801061782004182b680a8a007f0503001fc0a7c007f0371001fc0204007f0ab7001fc0034007f006b03b4400f60616003d8182800f60ada0034801bc07bc006f06d9001bc0dd4006f00050184400be005e00378001800de171a00378308800de16aa00378584800de0bee003782fd800de0bfe00378301800de0c0e003782ce800de0d2200378404800de0c2a003782cf800de042a00378121800de134a003784eb800de0c2600378054800de015600378053800de0c1e00378048800de011200378046800de014200378000800de052e00378352800de006200378019800de002a003780028171a002b0503000ac2c24002b05f7000ac17ec002b05ff000ac180c002b0607000ac19bc002b087f000ac0054006f056f001bc15b4006f060b001bc2614006f02bb001bc108c006f0083001bc04dc006f00e1001bc223416f900158281800561612001582fb800560bf6001582ff800560c0600158303800560cde0015843f80056006a0015815b8005606360015800a800de03e60037800680e32006b0503001ac020c006b01370518400ce052e00338131800ce107e00338158800ce07ea003382e8800ce07e200338586800ce0ada003380808298a006308090018c1a94006300010018c1a44006306d10018c1854006306110018c07d400630a7d0018c1c3c006302050018c081c006305e70018c161400630581056a400be0c22002f82ce800be0d22002f8404800be0c2a002f82cf800be042a002f8121800be134a002f85aa800be0006002f8309800be0152002f8055800be014e002f8307800be0122002f8044800be011a002f8050800be0002002f814b800be171a002f83d8800be0026002f8005800be005e003182fe800c60c0200318302800c60c1200318363800c6165e00318373800c610ce0031854f800c60c160031809f800c60ada00318333800c6156600318074800c6166e00318140800c6026e0031807a800c60062003380fa800ce14fa003385a9800ce0e5e003382be82b5a006302630018c20fc006302b10018c298c1619002f8348800be0016002f83d8800be0026002f8136800be171a002f8308800be16aa002f8584800be0bee002f82fd800be0bfe002f8301800be0c0e002f8337800be10fe002f82ce800be1012002f830a800be0b3e002f810a800be0486002f84d2800be13ae002f8000800be052e002f8131800be0c26002f82fc800be161a002f812f800be000a002f85b0800be0046002f84ca800be0c72002f802e800be001a002f8040800be144a00148011c1674004701f50011c29f400470ad70011c164c004701c303844005601020015851880056025e00158501800560ed20015809b80056162e001580cb80056124e09848005c1854001706130005c18440017060f0005c076c001708770005c0894001705ef0005c083c0017020d038d40026029209948002c19bc000b087f0002c098c000b061d0002c2b24000b08670002c21a4000b06190002c187c000b013f0002c0404000b071d0002c0644000b002d0002c2adc0011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x699001bc2054006f0589001bc08dc006f0bb3001bc1edc0e3500358420800d6161a0035801a81012006706150019c167c006706910019c1844006701ff0019c1ce4006705990019c1a64006706fd0019c1c3c006705890019c16d4006705870019c17740067057f056940056000a0015800180056171a001583088005616aa00158584800560bee001582fd800560bfe00158301800560b3a001583488005610120015830a800560b3e0015810a800560486001584d28005613ae0015830980056015200158055800560c1e0015804880056011200158046800560142001580008005604c60015836880056050e0015811d80056046a001583528005615da0015800a800ce006600378586800de1082) (ReplayFast.packedGroup 2 0xce0c2200338348800ce0c2a003380ff800ce0e1e003380fe800ce16aa00338019800f60e72003d82cf800f60d9a003d8357800f61686003d811b82b42006f060f001bc1844006f0691001bc1854006f01ff001bc1c3c006f020d001bc2d54006f0033001bc1ce4006f0809001bc2694006f059f001bc275c006f))))
def a20 : List (Nat × Nat) := [(2,0x3880ff06082c015e07e03080fc05a01e), (4,0x17481820be05c02c0142090020007802a010), (5,0xe203fc1dc0cf05f02c015e09f), (10,0xe203fc1de0c105802bc13c07e03080fc05201e), (17,0x1dc0cf06082f816e0b005782a4132092), (23,0x10007d03d01e40ec06803080f007001d), (24,0xe203b819c0c105802bc15209e), (25,0xe203fc1dc0c105802bc15a08b), (26,0xfc07c03c01820ac050827810007a03b018407803801600a403c018), (27,0x3880ff07703041600af056829013c09c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81318002e0c26000b80f78002e1602000b84c98002e0bee000b82fd8002e0bfe000b83018002e0c0e000b800b8002e0016001b81348006e002a001b81a08006e00ba001b80068006e0102001b83b48006e13fe001b85128006e00d6001b83c18006e171e0856800ac2e34002b01ef000ac2c04002b05f7000ac17ec002b05ff000ac180c002b0607000ac005c002b0af9000ac0b74002b037b000ac0004002b060d000ac219c002b06c7000ac1824002b0605000ac1804002b05fd000ac17e4002b0993000ac1844002b059d000ac1a44002b0809000ac1854002b059f000ac0854002b0297000ac098c002b0b63000ac07fc002b0373000ac0384002b0137000ac021c002b0015000dc228c00370bab000dc2a2c00370357000dc0a1400370251000dc03fc00370b7f05514005604ca001582cb8005616fa00158143800aa001f01fd0007c16dc0e1d000b85c68002e03de000b85808002e0bee000b82fd8002e0bfe000b83018002e0c0e000b800b8002e06f6000b80008002e0c1a000b84338002e0d8e000b83048002e0c0a000b83008002e0bfa000b82fc8002e1326000b81318002e0c22000b82ce8002e0d22000b84048002e0c2a000b82cf8002e042a000b84bb8002e066e000b80fa8002e0016000f83e48003e06e6000f80078005606820015844b8005612f2001580ff80056163a001582db81c3a001f0b8d0007c07bc001f0b010007c17dc001f05fb0007c17fc001f06030007c181c001f00170007c0b74001f00010007c1834001f08670007c1b1c001f06090007c1814001f06010007c17f4001f05f90007c264c001f025f0007c1844001f059d0007c1a44001f08090007c1854001f059f0007c0854001f02970007c098c001f000d0007c0214001f09ff0007c2894001f09cd0007c1d8c001f03510007c0a040021000b81478002e05ba000b81bd8002e052e000b83988002e0702000b85b38002e0202000b81a08002e1026000b80c882ada0013034b0004c07bc081900058001800160c2a000583098001601520005805580016014e00058307800160c22000580488001601120005805c80016014200058000800160b3a00058348800161012000582cf80016042a0005814b80016171a000581318001616aa000584d280016048600058584800160bee0005800280026107a0009831e800260bf20009830080026161a00098302800260c12000983638002611d2000985978002610ce0009830e800260c1600098080800261692000980178002610260009841d8002605020009809b800260256000980c880026032e0009831c8002611ae0009801680026154600098288800260012000b80078002e169e000b841b8002e0c76000b82c88002e169a000b853a82b9a000b00030002c2e34000b06110002c2d54000b0b090002c17dc000b05fb0002c17fc000b06030002c181c000b059d0002c1a44000b08090002c1854000b059f0002c0854000b02430002c2694000b09d70002c184c000b00a90002c02ac000b060f0002c0244000b00890002c0234000b00a10002c0004000b02970002c098c000b00050005c0054001706d90005c07bc0017000b000dc006c004300350010c0084006f035f001bc0d6c006f035d001bc04dc005d00358184800d60b920035814d800d6060a003582b6800d6010e0035809b800d6146200358559800d604ca00358142800d605f6003380ff81bf20043066f0010c21fc004300210019c1874006703750019c2b240067037d0019c0a84006708670019c035c006701010019c021c006709fb0019c2594006705cf0019c2234006708590019c29e4006701a104694008600420033814f800ce06e2003385bb800ce01b2003382b6800ce0202003384fd800ce12c6003382e7800ce021a08568010c035c004301370010c00bc0043060b0010c0a8c004300870010c280c0043088d0010c2df400430ac10010c144c0043018303b14006e171a001b80f78006e1012001b83488006e0c22001b82ce8006e0db2001b80008006e0c2a001b82cf8006e042a001b814b8006e04c6001b800d80086119a0021831c800860662002182e08008605f20021819a80086053a00218196800860bfa002182b680086020200218070800860c02002184fd8008612c600218302800860b9e0021807480086123e06088005c08d40015001b85c68006e03de001b84048006e0d22001b83088006e0b3a001b836c8006e0c2a001b82cf8006e042a001b814b8006e04c6001b831d8006e104a001b819f8006e0676001b817d8006e067a001b82fe8006e1692001b80178006e0c02001b841d8006e05020010800ac0014002b0003000ac2e34002b0611000ac2d54002b0b09000ac1674002b0691000ac2024002b0615000ac167c002b0215000ac090c002b09a5000ac275c002b060f000ac0224002b0263000ac00540037001b0010c00cc004308410010c2094004304070010c1014004303110010c2c3400430b490010c0fec004301c70010400ce0c22003382ce800ce10120033830a800ce0b3e003384eb800ce134a00338002800ce002a0033800d800ce0006003385c6800ce16aa00338584800ce0d220033810a800ce048600338309800ce015200338055800ce014200338000800ce052e00338131800ce119a003380ff800ce07e60033841f800ce0c7200338158800ce07ea003382e8800ce161a003382fe800ce01c2003382b6800ce020200338300800ce0efa003384fd800ce12c600338302800ce0322003382e7800ce01d200338304800ce15460033848f800ce04a200338007800ce107200338380800ce106e0033837b82b92002b0005000ac1844002b059d000ac1a44002b0809000ac1854002b059f000ac0854002b0243000ac2694002b09d7000ac2d54002b0003000ac184c002b00ab000ac183c002b0091000ac0224002b00a1000ac0a5c002b0b8d000ac0054006700350019c07fc006707390019c1c3c006705870019c00cc006f0ad3001bc165c006f0699001bc073c006d) (ReplayFast.packedGroup 3 0x170006c0ba4001b03230006c10f4001b00010006c0af4001b059d0006c1a44001b08090006c167c001b02150006c0a5c001b02630006c00340037001b0010c0fe4004300210011c0214004704370011c1b6c00470aeb0011c008c00610021812f800860c22002183078008613fe00218512800860f06002183f5800860ec60021813b80086082a0021814080086038e09f8800dc00340037025f000dc020400370503000dc27fc00370a25000dc1da400370783000dc01ac00370b8f042b4002e04be000b83068002e10ce000b83638002e0c12000b83028002e0c02000b82fe8002e0bf2000b80008002e0c22000b82ce8002e0d22000b84048002e0c2a000b82cf8002e042a000b814b8002e171a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50006c1854001b06130006c0284001b06110006c183c001b008d0006c0224001b00910006c029c001b00ab0006c02a4001b00030006c2e34001b060d0006c219c001b06c70006c1824001b06050006c1804001b05fd0006c17e4001b0b0d0006c02e4001b00090006c002c001b0af50006c17dc001b05fb0006c17fc001b06030006c181c001b) (ReplayFast.packedGroup 0 0x1b))))
def a21 : List (Nat × Nat) := [(2,0xe203fc1820b003f018407e01e), (4,0x7f030415c0a103f00b803c018), (5,0x1c407f03041600af04f81f80f407603080f007002a0130074034018), (6,0xe2030416007e03080fc05a01e), (7,0x3a41ce0be05b82c015e0aa), (10,0x7101fc0c105802bc15a09f03f01840700290130074034018), (25,0x3b01780bb05802bc15a0a4)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5809b8001601c2000580ff80016051e0005857a800160bee000582fd800160bfe00058301800160c0e0005817480016140600058010800161412000582eb80016050a000581438001614da000585d5800160e7200058212800160b2e0ad68001c0004000706110001c1674000706910001c2024000706150001c167c000702150001c0a5c00070b8d0001c184c0007060f0001c0284000700b90001c0234000700890001c0244000700a70001c02ac000700a90001c000c000b00050004c1834001308670004c1b1c001306090004c1814001306010004c17f4001305f90004c2c34001300090005c002c001b0af50006c0af4001b043d0006c10ec001b02e90006c17dc001b05fb0006c17fc001b06030006c181c001b066f0006c005c001b087f0006c0a3c001b000d000dc102400370b63000dc07fc00370629000dc03840037001b0011c04dc004700870011c280c004700210011c2824004705d70011c0a14004702870011c29b400470bab0011c1ce4004704250011c165c15ad002180b18008603060a32800dc2bd4003705f7000dc17ec003705ff000dc180c00370607000dc005c0037028f000dc25dc00370611000dc167400370691000dc202400370615000dc167c00370215000dc10f4003702e9000dc102400370b63000dc1cc4003701ff000dc183400370867000dc1b1c00370609000dc181400370601000dc17f4003703f9000dc225c003701f5000dc2c7400370979000dc16dc0e1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f90002c1844000b059d0002c1a44000b08090002c1854000b059f0002c0854000b02970002c2e34000b02630002c183c000b0b630002c07fc000b06290002c0384000b00870002c0014000f02670003c011c000f070f0003c1c44000f02870003c094c000f0ac10003c056c000f086d0003c2a9c000f07490003c1acc000f0007058640016010e) (ReplayFast.packedGroup 0 0x2c1834000b08670002c1b1c000b06090002c1814000b06010002c17f4000b))))
def a22 : List (Nat × Nat) := [(1,0x7101820b003f018407e01e), (2,0x1cfcaa81c407f03c81820b005782b413c09203f01e40ec07203080a403c011), (16,0xb882000f207603400c0052026)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1516 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1516 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1516 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1516 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1516 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1516 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1516 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1516 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1516 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1516 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1516 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1516 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1516 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1516 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1516 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1516 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1516 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1516 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1516 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1516 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1516 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1516 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1516 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1516 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1516 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1516 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1516 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1516 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1516 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1516 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1516 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1516 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1516 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1516 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1516 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1516 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1516 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1516 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1516 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1516 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1516 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1516 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1516 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1516 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1516 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1516 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1516 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1516 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1516 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1516 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1516 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1516 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1516 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1516 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1516 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1516 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1516 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1516 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1516 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1516 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1516 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1516 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1516 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1516 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1516 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1516 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1516 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1516 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1516 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1516 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1516 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1516 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1516 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1516 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1516 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1516 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1516 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1516 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1516 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1516 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1516 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1516 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1516 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1516 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1516 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1516 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1516 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1516 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1516 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1516 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1516 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1516 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1516 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1516 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1516 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1516 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1516 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1516 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1516 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1516 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1516 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1516 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1516 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1516 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1516 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1516 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1516 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1516 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1516 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1516 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1516 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1516 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1516 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1516 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1516 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1516 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1516 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1516 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1516 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1516 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1516 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1516 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1516 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1516 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1516 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1516 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1516 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1516 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1516 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1516 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1516 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1516 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1516 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1516 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1516 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1516 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1516 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1516 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1516 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1516 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1516 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1516 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1516 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1516 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1516 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1516 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1516 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1516 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1516 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1516 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1516 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 29, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1516 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9693) : outRef i%2≠0 → outRef i/2<1516 ∧ newAt (outRef i/2)=i := by
  by_cases he0_76 : i<4864
  · by_cases he0_38 : i<2432
    · by_cases he0_19 : i<1216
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
        · by_cases he9_14 : i<896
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
              · by_cases he12_13 : i<832
                · have h := routePg12 ⟨i-768,by omega⟩
                  rw [show 768+(i-768)=i by omega] at h
                  exact h
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
          · by_cases he14_16 : i<1024
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · by_cases he17_18 : i<1152
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
      · by_cases he19_28 : i<1792
        · by_cases he19_23 : i<1472
          · by_cases he19_21 : i<1344
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · by_cases he26_27 : i<1728
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
                · have h := routePg27 ⟨i-1728,by omega⟩
                  rw [show 1728+(i-1728)=i by omega] at h
                  exact h
        · by_cases he28_33 : i<2112
          · by_cases he28_30 : i<1920
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · by_cases he31_32 : i<2048
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · by_cases he36_37 : i<2368
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
    · by_cases he38_57 : i<3648
      · by_cases he38_47 : i<3008
        · by_cases he38_42 : i<2688
          · by_cases he38_40 : i<2560
            · by_cases he38_39 : i<2496
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
          · by_cases he42_44 : i<2816
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · by_cases he45_46 : i<2944
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
        · by_cases he47_52 : i<3328
          · by_cases he47_49 : i<3136
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · by_cases he50_51 : i<3264
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · by_cases he55_56 : i<3584
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
      · by_cases he57_66 : i<4224
        · by_cases he57_61 : i<3904
          · by_cases he57_59 : i<3776
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · by_cases he64_65 : i<4160
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
        · by_cases he66_71 : i<4544
          · by_cases he66_68 : i<4352
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · by_cases he69_70 : i<4480
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
          · by_cases he71_73 : i<4672
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
  · by_cases he76_114 : i<7296
    · by_cases he76_95 : i<6080
      · by_cases he76_85 : i<5440
        · by_cases he76_80 : i<5120
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · by_cases he83_84 : i<5376
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
        · by_cases he85_90 : i<5760
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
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
      · by_cases he95_104 : i<6656
        · by_cases he95_99 : i<6336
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
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases he101_102 : i<6528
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
        · by_cases he104_109 : i<6976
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
              · by_cases he112_113 : i<7232
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
    · by_cases he114_133 : i<8512
      · by_cases he114_123 : i<7872
        · by_cases he114_118 : i<7552
          · by_cases he114_116 : i<7424
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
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
              · by_cases he121_122 : i<7808
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
        · by_cases he123_128 : i<8192
          · by_cases he123_125 : i<8000
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · by_cases he126_127 : i<8128
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · by_cases he131_132 : i<8448
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
      · by_cases he133_142 : i<9088
        · by_cases he133_137 : i<8768
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
        · by_cases he142_147 : i<9408
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9693 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9693 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9693 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9693 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9693 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9693 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9693 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9693 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9693 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9693 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9693 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9693 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9693 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9693 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9693 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9693 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9693 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9693 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9693 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9693 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9693 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9693 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9693 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 44, newAt (1472+i.val)<9693 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1516) : newAt i<9693 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
        · have h := newPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
