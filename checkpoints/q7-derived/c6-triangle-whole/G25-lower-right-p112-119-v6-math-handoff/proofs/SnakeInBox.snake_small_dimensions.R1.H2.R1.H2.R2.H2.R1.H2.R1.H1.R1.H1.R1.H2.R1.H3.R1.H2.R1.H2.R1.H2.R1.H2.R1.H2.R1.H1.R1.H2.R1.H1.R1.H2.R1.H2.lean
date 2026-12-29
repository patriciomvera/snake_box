import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x444ccb94d80cbb446523a4c7cbe242651e44b089a53c649b037907bd1890eea1810fdb184ceca41fc6183b5443b380cf393cc4f300604e0017809541634ad616bc90c2f1c5c02ac217610a89d00ac09cc27289c91f607d705c034010d015e0568426107c1550a383530d243440a10237 else (if page < 2 then 0x2fb558f2ff0bfe2bc4af05474afb58f551825ec98825e94be58594bb18e463818f063b18dd4b352c863a544150f8685467104c414106841810555120d814530d7d450513c35e513944d53654d453454d009482510941446511424f50f818951d818551b546c041a1b9309d12732d0cb6 else 0x887e21a87d61e387661cf865e182590d2e959156ed88fa234887a20b87d21e2873a1be47e961d47c561f5b56233887621887ce1e987861d787361bd865616644e559d3fc0fef549cffb54956e83bfcf0853214c55b3e21c885e20987ca1e887821cc86f21a2865217f8594cd83370cdf)) else (if page < 4 then 0x6ccde086c29e617a45b26795de3d664599062c18af76e98ad76c9dae6bd1c576b15cc76b55d026b81c4f72ed89a70118986ff1bf96251a6867cd963645187b4ff53fe50153ff501940850014075026243890a24088da220886e20d87da1ec876a1d087021a6866218385a624188fe235 else (if page < 5 then 0x814da5155a9559557d55c5569a116841ffc683dffa7fe5a0e7fe1ff77fda045810203f64cd9327fd59317fcdff264c1fec7fadfea804a00b802600874c542350b141e50b941f50a5430508142a50c542150ad42d50bdd1d7a71d0c7c05f577455e997bf9c894a552a346891b346a51a4 else 0x7f89fae7ebdfb28375fb483420d17da60ca7da9f767de60cc844210782c5f087c41f1482ce101840de767a0606d81b1e7e81ae10b7879e1d789603c789203a83edd63759208a759a0b77381ce98185ce6817e0c58179c78720603480ca0aa80c5b426d0602d6d15b448169b4080a9b43))) else (if page < 9 then (if page < 7 then 0x12944a3127c49e123448b1228489121847411cc47211c446f4fc5fe850f176c5da57655d5d7545d0573c5c997095be56ee5b896d65a75668595164658d5621575d528538d4c9520137b45651444320f483864dca3390afe27847f911543650b302580629fd87f65fdd7f69fde7f6dfe1 else (if page < 8 then 0x370d158454cdb91dc42c30a542930a3c28209f417705d415f056c15605341443d2ce4a38e0e373880e1c2d2cb3d2cacb2a2c64b182c5cb1528aca2a2870a1b2868a0c282ca0a27ac9ea27a09e5279085f213484c212c84a20a882920a082520208062014804138c4d713584c8131c4c5 else 0x7ba9bd87641ee57b8dd886f3d994661997365c196d65919616571899622d88661f187961d187f5ce4f4453896eb3d154e05b9ce1451fce175b4ce1651f56ce5b449dd537c9df59054de277963c1fd547b1fdd61a1fd947958613242ba4fe44ac923d25ccef0471c786372532f3711247)) else (if page < 10 then 0x6f0d0fc3261b6c377522a325534e4400e7243bdbe77f254b18495e47812e10e791a04a843210a7711dc383fddc2805e0fc83ea0fd72ae04972aa0c6811e0c4704e016704a0af8055c1182ae01482a5b9f82b1f907361e6a7d4df3e71b9e107be9bc26f81d966f59f957649f426f65d91 else (if page < 11 then 0x80f5957801a0dc0094021007c01e007001b0054011570d4cd4bf114e5894db3596106d3ee4ea71db8a9d5ac55f9115c67a5b980515d3d7685d8a27689d227389be26d89b226a89a6268899e257893a24600d976b70a1d47174d3117190c108135ba56e91b6e6e79a437c89d9c04d2029 else 0x7915fd6833576707d920c74ed8876eb04f37f11c413f9dba16e753337df534212912f848c9f4441d9b6d5dc1d4879e8f07787e27a5fcca9f6461c19692978800c6122671155b6ae493166859cf5e3deba31e57463f99db142d90f24c3959866f96d801f5599000d0a601ed88a6f85cb6)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x63cd8ef76a195978b99e87ce9f337cc564772320d67ea9f8d7e292707091c208075c1f634026a5891cb08139a2b68fded18221d537531902636d8c466898be7539eca7b39ecc7cc18d57e8dfa57e9da2f68a1a375e118706395d6a8081dda775576d793d9d867519d25e1d78979398df else (if page < 14 then 0x5f64c263179b60252cae51cb12233244be7815c2a3750df80001021c48ad65a4d493194c40a690fb4c9656fcc9c3250d8208041fe0c9922748c433d4d2534b0ec43c4570510644091030fe81b97b101d31c4c1cf22b073468851237dd5ed07c99e706ee1bf475419b48389f896501858 else 0xea958ed5e32078e317da1abd26ca0553ab919c50c9e6c1cc51b6487c2d437e0f281f3c7ce2704f2b37e89c41f449c327007cd3fad2cb7c118dc7865e1479e015c2915da97efdf657d90efb0775f5c75187fe097dfcf704185d7bd9ef57bdd86761a1e3165399537bd19467d2d85f)) else (if page < 16 then 0x5a317ae1625d095611f275c811257c916a57924bfa088e27b35f070d5b293133845b9c153d5705a4533716edd74773d0ea5ab837b01a006f01d47112b4806a00b407370ddb6367aa28255415df57ac35d7b087997cadd4d7cb009e57a1586403ca9e2394fba3aa11bb41b92a952ad573 else (if page < 17 then 0x2f79d101ea99c8127531747d921e0ef8320782cfe84875d193d645727b0daf74fe878c586dbe223b049a12c448220e483a27ec8202c9dd99395a0677b8806d0191b755e5cc5d6dccc226eb862757dc3bc0f28f103bdcc8031b02027508eba141d7ac5a385d4438d9c25a2d68f022dadb else 0x10650b97484c3a4fd58d46ecdd452fb1f1d5104c4030fc399777dddc50991463105a204ad4d950cb8e3407eddfb3109deb31e1a503045abe6ba50df509134774bc0784fd1b6f6d7df210299b7277d089a5aa9104588c712374c31b0859a2326592a13f401f4250cf145089a362ae90da))) else (if page < 21 then (if page < 19 then 0x3c5dc1d709deb82bc89807af5eb63668d8d4fecec52bb11cd5d14cca3760c0d3794bc9687dd411ead47c43c462161220f832160a54db0c814c00c45748136875c98f677846357df065d4c153fc3b1d44b0c3daed6b0daab6e6cae45b095cf486098727a60655ce90b7708daa06ce1aea else (if page < 20 then 0x46e4bb72a817a984097e85e160216d79eaf7ab9799769d7c85f257aa7661a176e49907820185566757a73424d0a2c14b0483ade208205ea85ead7a66865eb55dca0ea37897b14849bad73f9e0f30312915cc83217cd151161599cb3b9c1be44b8c0b3bbdfcc7358384174871e62f0ebe else 0x724132b6e817de26cd0f37a89f8575b9cca63dd2202b202127dfdea1555dbb601f806b18a560c0bd8c5811a95e430c201c3331b980f312190cbcfec30c571b53f5b976414819555179f5e7579b5f3154a6e4db805f597d555357d43911b832ce5a491541b06558085d2c0c9fa21edd7b)) else (if page < 22 then 0x5f95b7f79a5e637f4db8d6e40c23333d414552d9ba618883c7c55b395dd97c36d297bd6a8d4175539758368debc428c05418a11df1230ce37975d7768ed6104cc9b4e83b1fdc5e793356fb5428313c65b5c85ecb531d4c2325c437043041b029db8f7e11d864a9cc880cd5b615049fd4 else (if page < 23 then 0x306e0253181eb94c290d44399f9f31fc3da5f7d29f13c9bab7781e1a784d7e323a9b367adc41763e57bf31a9e122bcd0f564dd7f271e9de66e5957555c5fbe70c96c63248dda1de873755a5b9a5060c2c6e1512a77159dc6e31ec6553155133445e26e19cba3305bb131d1c8a44a1130 else 0x22871419b374d6c0084aacc481285fc04dc9f987d4463402285b90231f9a317cb4c2cf17ea191864748cd22d7e09d3674e535c1420aff)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8a6229812a44b753110fe8a613477f6d0d34de17f48a6229832fd7fc8a622988a622988a622988a607ee8a622988a6107e63f52207ac22988a612134d3a2984cca2988a60ef04885db54fe133a4ccdeca5de5a238a614000001fce563d4124d3d3054ff52ff4d3034243f543b4c1143a else (if page < 2 then 0x6d843b4449605f8a604b68a600838a613318a610d811c62988a6110e5e1807351ce2988a622988a61d518a622988a622988a6229854da29855f0c7057fd3498a6229873262988a6145555bc46b46655668a60e2b8a622988a60031725d7fa8a61f908a622988a622988a622988a62007 else 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6111e8a622988a622988a622988a622988a622988a622988a622988a622984fe93398a622988a622988a6229855d407b5fe57c0)) else (if page < 4 then 0x8a622988a622988a6229830d6298447e2988a622988a622988a622988a622988a622988a622988a614d530fe2988a622988a622988a622988a622988a622988a622988a622988a622988a604a18a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else (if page < 5 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else 0x8a622988a622988a622988a622988a622988a607be8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298))) else (if page < 9 then (if page < 7 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a61d508a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else (if page < 8 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298)) else (if page < 10 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else (if page < 11 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else (if page < 14 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298)) else (if page < 16 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else (if page < 17 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298))) else (if page < 21 then (if page < 19 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else (if page < 20 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298)) else (if page < 22 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else (if page < 23 then 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298 else 0x8a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62298)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x608104072031c102080f40438208102080ff0408203f010e0810407e031c102080fc0738204101f80f7f810407e01ffe04101f80bff810407e037fe04101f80ee740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a6c0b603b00f8070037019009a6c0b603b00f8070037019005b88104062011e204101880a6080c4052011e204101880b6080c405a0118203101680a78810406202f820310178046080c405e029bc056027007e202f015809f580ec05e02bd602f01680afb01780b40579c05e027003e701780a404f84082021008e1020808403304042019008e1020808403b0404201d008c101080740338408202100fc1010807c0230404201f00ec7c233f00d805c01f6c07601f00ddb00f806c0176c07601d00ddb00f8074037d807c03a01bae01f00c805f700f806402ff00c805c00f8804401e00d9e02f00f803e780bc01e0079e01f007801e780bc02200f9e01f008803e7804401e0079e011007802e680b403a00d9a02d00880366807402200d9a01d006802e480a4022009,0xc730c440c150be60bb70b880b590b2a0afc0ace0aa00a720a0e09aa094608e2087e0850082207f407c60798076a073c070e06e006b306860658062a05fd05cf05a105730545051704e904bb048d045f0431040303ed03c1039303650337030902dc02ae02810255022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 2 then (0x2f815c09e01ffe05f02d813f0817c0ae01fc205f02d807fe817409a01dc205d0268077e81840ba04dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c806708164092019f206102c8127c81840b2057c205902b812788144092011c205102480478814409a011c205102680468813c092011e205102781270814409e049a204f02680478814409e04dc205102781369e11fa703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ea703380dc05e027812808c00ec205d0288136e813408a00dda05d02681168813408a00dda0510268116e814409a0459a04b022803768134096045ba04d02581175816c09e04bd605b026812f5813c09a04bb604f026812f4812408a009b204902280268812408a009d20510248116c8144092045920470228026c812408e045ce04f023801f3815c09e0479e049023801f3813c092047ae04f024811f14092045002d0425340040010407c03c01c00c00418208102080c704082031010e08104072021,0xcce0ca00c720c440c160be80bba0b8c0b5e0b300b020ad40aa60a780a4a0a1c09ee09c0099209640936090808da08ac087e08500822080c07a8074406e0067c061805b405860558052a04fc04ce04a004720444041603e803ba038c035e0330030202d402a60278024a021c01ee01c0019201640136010700f1008d005e002f0000) else (0xbe853efa14dbe8506fa137be84befa12dbe8476fa119fe07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc853ef2149bc8506f2137bc84b6f2129fe07703380dff81dc0ce057f207702b80dff81e40ee057fe07903b819ee2161b8853ee214db88506e213bb884dee212fb884b6e2129b88476e2111e206d03480c7881bc0ce04ffa06d02680b7881b409a02dfa0710368137e81b40d602de206d0358137e81c40da06bf206902480a7c81c40d2029f20710348127881a40ce049f2071034819ec214fb08536c2149b08506c213bb084dec212db084a6c211fb08476c2119b08447081640a2021c205d02c80870817c0ba021,0x7d807c207ac07960780076a0754073e072806fa06cc069e0670065a0644062e0618060205ec05d605c0059205640536050804da04c404ae04980482046c04560440042a041403fe03e803ba038c035e0330030202d402a60278024a021c01ee01c00192017c01660150013a0124010e00f800e200cc00b600a0008a005c002e0000))) else (if page < 4 then (0x1e20c10588247c41820b1054e082c4152091f106082c415be20c105882bf041620af048e082c415e0adeb05d82bc157760af055822fac15a0ab045f382dc14e087e7057829c10fce0b7057829f9c1520a7043f382dc1520a7e705782a414fc20c10508247841820a104ce08284132091e1060828413b820a104e8247841820a104fe0828413e091c1050827c133820a104f82775c16e097043eb82dc13e097d704f825c10fae0b704c825f5c13e09904bcf826412e087df067827c11f9a09d04882373413a08d045e48264122089c904c822410f020710308106040f2061020c081e40e20418103e81840830207d0388106040fa079020c081fc0c20418103f81c40830207f03c8106fe17dbf85e6fe171bf8586fe14fbf8536fe149bf8506fe13bbf84befe12dbf84a6fe11fbf8476fe119bf8446fa179be85c6fa161,0x9e509b609870958092908fa08cb089c086d083e080f07e007b107820753072406f506c6069706680639060a05db05ac057d054e051f04f004c1049204630434040503d603a703780349031a02eb02bc028d025e022f020001d101a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 5 then (0xe1068833c19bdc0de068033c1940c60477703781a00cf065031809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777037819e0ca063023809dda0cd06282377419a0c5046f6837419a0c5d1066831411bda0d10668317741a20cd062e6832c18a08ded066832c18bba0cd06583174419a0cb062f5836c19e0cbeb0678334197b60cf066832fa41920c5044ec832418a089e906c832418ba20c90628227a41a20c9062ec83441920c5c90638314113d20c90638317641920c7062e8832418e0c5e706b833c18fce0d7064831f9c19e0c9063eb833c1920c780030417c0bc05c02c01410106082840830106082c4083820b10508106020c105c8107041720a1020e082e416204180830417a041c105e8284083820bd0588106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05e8107fc1820bf04fff830417e0afc105f82bc13ffe0c105f82dffc1820bf05de082fc17609fc105f82ec15f820bf05d82dfe817c0bc05d82c815409abe05e02ec1640aa04d00ebe817c0bc05d82c815403abe05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd817c0b805b829812c036,0xde80db90d630d0d0cb70c610c0b0bb50b860b570b280af90aca0a9b0a6c0a3d0a0e09df09b009810952092308f408c5089608670838080907da07ab077c074d071e06ef06c006690639060905da05aa057b054c051c04ed04be048e045f0430040103d203a303740345031602e702b80289025a020401ae0158010200ac00560000) else (0x10107f83f4183fe0f706f82fffc1f60df05fff83ec1de0bfff07d83bc1bffe0fb07b82fff41ea0ed06efe83ec1da0ddfb075836c177fe0fb075836ff41f60db05dfe83ec1d60bbff07e83ec177fe0fd07d836ffc1fa0fb075fc83dc1ea0e9ff07b839c1aff20f706b82dfe41ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839fc41de0ed074fe83b419a0adfd07883b415bfa0f10768337f41da0eb066f883b41d60adf107683ac19bfa0f107683afe41d20c9054f883a41920a9f907883a4153f20f10748327e41d20e7054f883a41ce0c9f907883a41cfc20dd06c8287841be0d9050f0837c1b20d1e106f8374143c20df06e8367f41ba0cd04efe83841ba09dfd070837419bfa0dd06d8277f41ba0db066fe83841ba0dbe106e836c19bf20d90648267e41c20d904cfc83841b20c9f906c835c193f20e106c835f841b20d7064f88344192091e10688324123e20e10688327c41a20cd048f0834419a091f1070834419ba20cf0648247841a20cf064e8833c19a091,0xbc10b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0xba04f024007401e00857027812002e00f0042b013c09001600780215009e04800a003c010ba04e024007401c00857027012002e00e0042b013809001600700215009c04800a00380109e04e024003c01c0085d026012003a00c0042b813009001700600215809804800b0030010a804c02400500180084f026012001e00c00433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f081877c0bfba05ddb02dec81675c0afa2051cd026e5812f240938e047bf01fd980cec40635e02fab015d3809e9404b420219d00ecd806e5c02f1e00f8d006c5802e240130e0078083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083fc1c20c18083fc1f20c1,0x90c08c3087a083107e8079f0756070d06c4067b063205e905a00557050e04c504af04990483046e04590444042f041a040503f003db03c603b1039c03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150012000f000c00090006000300000) else (if page < 8 then (0x39012f5019f6037019da029012f40320159602b005cb007802eb007802f600f005ec01a00bf006802e3805c00f3805c00f1c01e0079c01e007b803c00f1c012007f004801ed815c0ac01b00b8059740b605400e806c028ba05702a007402e0145b02b815003601700a2d81580a801b00b00515c0ac05400b8058028ba05b027807403600f5b02b813c036017007ad815809e01b00b003d5c0ac04f00b805801eba054027807402800f5b02a013c036014007ab815009e01700a003d580a804f00b005001eba057027007402e00e5b02b81380360170072e815809c01d00b00396c0ac04e00d805801cae056027005c02c00e5b02a01380360140072b815009c01700a0039580a804e00b005001cba04f027007401e00e5b027813803600f0072b813c09c01700780395809e04e00b003c01ca804f027005001e00e5702b013002e0160062e815009801d00a00316c0a804c00d8050018ae054026005c02800c5602a013002c0140062e813c09801d00780316c09e04c00d803c018ae04f026005c01e00c54027813002800f0062e813809801d00700315c09c04c00b8038018ac04e026005801c00c54027013002800e0062e815c09001d00b8021740ac04800e8058010ae056024005c02c0085d02a012003a0140042b815009001700a0021580a804800b0050010,0xf420f2f0f1b0efb0edb0ebc0e9b0e7a0e5a0e3b0e1c0dfe0ddd0dbd0d9c0d7c0d5d0d3c0d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1ea0b3b304ad98296e4167760b7059d682a414b3a09904ae582ac1179609b045e5823c1175608f045cd823c1175608d045cd82341171e08d045d3825c10f4e08f043cb823c10f4e089043cb822410f1e089043c5821fe81e40ebac09602bf606b025fb03781af681ac057b40d604bde06d035e7023809fb819c08fbc0ce027ee06f033e9033809f4819c08fbc0d2067d6067b604b00dfb02d812ef816c037ec0be05bbe05b025dd02d806ef81740b75c08e017ee057023df02b805fb817c0af640ae017b2057023db02bfd02080f6080f403b0407a02d8203d01df902080e6080e4033040720298203901bf500af5012f501efa025ea039,0x7b907a4078f077a07650743072106ff06dd06bb0699067706550633061105ef05cd05ab0589056705450523050e04ed04cc04ab048a046904480427040603e503c403a3038203610340032c030b02ea02c902a80287026602450224020301e201c101a0017f016b014a0129010800e700c600a500840063004f003b002700140000))) else (if page < 10 then (0xf406082ec16e0a404a5c00f207103701a00c205001858010006102f01700a0020f206f835019e09f0494b80dc03e01800bc054026bc01e40ec07403881600716003c81c40c205e02c01400417e04001fc0f407602f00fae008003881b00d00500185a00e00690330190090028b802000e206e036013c09a030de05f028013e09a04b7083781b80d806803078a04d024fe83e41ebde0eb055f783ac197f60ef075f683ac157da0eb065fd83b41d7de0ed075fb839c14fde0e7053fb83bc1cfd20e7053f4839c18fee0e9073f783a41cfd60e7fb06d826fec1b60cbdf06d826fec1ba0dbdd06d832f7c1ba0dbf706b825fdc1ae0c7df06b825fdc1be0d7df06b831f641ae097f706c835f641ae0c7df06c835fc81b40d606a024b6c1affa0c105ee082f413b820bd056e082f4177f20c105ce082e4133820b9054e082e416fe80bc05c02c8148094f504afa82969412bea0bdbd052fa82e6e412b720a5,0xae00a970a3309dc0993093c08e50881082a07d3077c071806cf068606630641061f05fd05db05b90597057505530531050f04ed04cb04a9048704650450042e040c03ea03c803a6038403620340031e02fc02da02b80296027402520216020101df01bd019b017901570135011300f100a80093007e00690054003f002a00150000) else (if page < 11 then (0x1d40da0670330197d40da066032c115cc0d6067032018ff80fb077837ef6022009002800c004b4808802400a0030012ba022009002800c004ac808802400a003001296022009002800c004a3808802400a003001236022009002800c00484808802400a0030012180fcc1a00508603f3065012bca1cf82f817803e01e73c37505900ca2d10c41b0058d306460a401249a22d83a01bc06802f6362fc82b805d7e8ba20ac0165fa2e882a00517d02500296a0afe09c00e72c38183900c9b68d620d402a5802aa824812001200857e2aa8248025d58e5a0ea0355540450210014004ed60f803c76b07f01fbb583f00f9ac0d13a20cbfa18cbf8d8bf77e8ba77e0ba36a0b03698aff3a8987308937f90f2f741a6e442fbaa808604200180093ac200080dc06082741340998003fc1c20dc06783341414004001c408203e01e00e0040011be01fc0fa07a03c817007900070830417c0bc058026680071030810407c03c0148082000fc07083781b40d806a0340199f20f207083681b2092fd07903841ba0d60497f83c81be0d404f824bfc1e40df06a033c125dc0be05802bc14c08e8003e41e80e70708324171ea0e805802a414d46033015809004700371419a0c9,0xdfd0dc10d850d490d1a0cd00c860c3c0bf20ba80b5e0b140aca0a980a660a1b09ea09b80987093b090908d708a50881084f081d07eb079f076d073b06fc06d706b2068d0675065d0645062d061505fd05e505cd05b5059d0586056f0558051904f404b8046103f00399034202de026d022401db01920149010000a9006d00230000) else (0x3c81de0e907202aff41f40f906e0306000fd07d03b01b9dac2000fa07b03b81bc07e8c01d40b002000c80238a0b701bfe83841bc0dc0680304141700a004e826411e087d805c028013209604a5b024006c010fd07d03c41b80cd060c001820be0580274133d58e0617007202000e206e028012408202dff07903841be0d40497903841be0d4067824a000fe07d03701b00bc05b02680fa000fd07d03d019a0c505e4001fc0f407103701b00d005e02800fb041620a904f00b803c010e282ec0777804001f40f207603400e3fc1dc0e706f035c17c0baeac7030b802000e206c028011406002ff2070837c1a809f0496402a01300890430213fc1e20e106f037019a0a08003f41e80f106e02b7ab1c0c1c807903501a40530007883b81d80d0054f02358f883901a80d1067831410969813801ce406a033018a0a90488226000f807083701a80d00640280131dc0be05802bc15408ecc04e024011a08a0425540050018009ac41e7b80bc050027413408cee06f033c19a0c6047013b3417809d04d02641230007903b01840bc05001b807c033920b0050024411c08cbc05802b41540a40466803201600a8050026012208c0427883b01d00e106803041616004001840bc05c0248114041dac2020c103e01e33807a02df2075039016e0a9053f5638181c40de064017dc010007103701a009a030be02000fa0740360170079d58e06071037819009f8209d04d0264119d58e060e403c81c40d4069aa808402780bc01e004eac70307201fc0de064027c20090018008002400c004eac70307201bc0c804f017d54042013c03e00f0025c02c01520a4047821f6017009f04e826412df80e006e83681a809c,0x134e131212d61299124011f611d3117d113410eb10bc107310290f9c0f530f0a0e9a0e430dc60d700d4d0cf60ca00c200bd70b8e0b380aee0a950a4b0a3309dd09b8096208f108a8085f082d081507cc0776072d06bd0674062b05bb0565050104c204a00457040b03b4035d031102d5027c023001d70180012700db009200490000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x3a01700b00548298111d00b805802a4148088f607703a01ce0c60536502a813408e046022fe81dc0ec0758328155d80dc068033419408c8003e41ec0f407402e2000f907b03d01b00b88003e41ec0e806c02e2f808003e81e80d805cfa06f03701b60ca04d4001fe0fa07b03b81bd0007f83e81ec0ee05f4001fa0fa07a03b01790007e83e81e80dc05e5e80fc07b0350168075f00e006c83581a8098f806c83581a80c804c7c03801b20d606a0323801b20d606a0320131700a004c8258128088a501a80b404c025802af008003c81d80d0058e006e83681a80cc04e7e03801ba0da06a03337817c09f04d025811d7c0b005782a814c08e8003c41dc0ec07402c2000f107703b01d00d08003841bc0dc06c0282000e106e03601a00a0e806c03401920c60446c02e014009904b0223401600a00488238111a00b0050024411c08cd0058028012208c0444001c20de06c03401410007883b01d00d00584001e20ee07603401610007883b81d00d00584001f20f40740360171b00b805002641280888003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede05f028013e09a0476402a013009004482131814c096047022010f700b00548298148088e805c02c01520a60527c03c01d20e60720323e01e00e90730390151f00e907303901900a8a804c02401120860427e03b41d40e406602b3b01780b005682a8119d80bc05802b414808cec05e02b41540a404656027012008d0450213301580900468228109e00ed07503901980acd80608274132088,0x124a120111b8116f112610dd1094104a10000fb60f6c0f230ed90e8f0e450dfb0db10d680d1f0cd60c8d0c440bfa0bb00b670b1e0ad50a8c0a4209f809ae0964091b08d20889084007f707ad0763071906cf0685063c05f205a8055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000) else (if page < 14 then (0x6a02701300950424001fc0f406e02f010407c03c01c00c00410007903b01d00c205e02c01400700208003c81c20d4067833418209904958010006102f013c09202000cce817407f02d80f807603200ec600d204902280e004001900a5e010007903a017c0ae038b002000c205c02b81400416003e818409e04d020807e000fd07883b81d00cf066c700b803c010007402800b8003b41c20d806683141410007e83d01e20dc06682f21004801400400120060025200d0058028012408c008bc02000f207603a01600717e04001fc0f4076037017afc08003f81e80ec06e01f5f010007d03d01d00d803cbe02000fa07a03a01700795c03001740b405402600725c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600a16004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249401a007003001480900112801c00c005202601200225806c01e00c005a0240065e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d0250032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003ae008003881b80d80680285c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c25c06e01f00c005e02a0074400a0030010004401c0088003f41e20ee06783341611802c00e004001900a00223005801c008003201600a46007002000c8058028008ac01800b205602a01200311c02e00f004001d00d0053b419a0c5058028012208eae05402400e2041018c001fa0f407883ac1770007b83c41d80e70584001f20f607a03241710007e83d01b80cd056ee02f014009d04d0253d81bc0d806b831812d0007083781b80d00505e028013a09a04a0232020fe07e03e01e00e08003f41e80ec06e02f33815c09e048023c1159c0ae04f024011e086,0x158f155314c9144c13db1377131312af1258120111aa115310fc10a5104e0ff70fa00f490ef20e9b0e440ded0d960d3f0ce80c910c3a0be30b8c0b350ade0a870a3009d90982092b08d4087d082607cf0778072106ca0673061c05c5056e051704c00469041203bc0373032902df0295024b020201b9016f012600dc009200490000) else (0x1a2419804cbf00a80146db06d016b5883581a805602a57f04e0260038018ba20ac05400b00510007e83d01c20db05dec032418209d04c82478a13a03d00f807803b01b806a000fd07083781b00cf066cb009a03c01780b4054029be05c02c815c0a8053825810c036e203040830007883b81a00cd06082b63804d01e008003a01a00a7b039c17c0b705902a406d7804001e40ec07402480e220049018008002200e0065c40ec06e034019c08c026b881e80dc06c03581280557903b01780b0057023005ae207602f01600ae04600b5c40f405e02e016c09401abf81e80dc06c03581280557f03b01b80d0067023009afe07a02f01700b604a00d5fc0ec05e02c015c08c016be81e80bc05c02d81280356103d01780b805b025006ac207602f01600ae04600b5f010007d03a018409a02dbf01fc0fa07602f0104077fe0fa07c83b81820b7d806082801320960444001f20f406c0324153f20f107703b01820a98003c41dc0e806802b65006801800a401e007ba457f05b027006c01cf6078839c19e0c90537e83e41d00e10648306000fd07d03e419a0bb8003fc1fa0f406682eef007d03c81840920298c016008201d00c8023fc1fa0ee06f030417700070836c19e0cd0506082840c001e00e00623403a00f007003600afd07c83a01b00c1f206f83741a8097b604f026012e086fe07c03dc1ac0b6fe07b83981ac0b6fe07c03dc1cc0b6b605702a014e086e605702a014e086ea05d02b81580abea05702b015608aea05d02b815608af807b83981ac0b6ba04f027013608afe07d83a81b40bad605b026012e086,0x1241121c11f711d211931154111510cb1082101e0fc70f700f000edd0e860e2f0dd90d820d2b0cd40c7d0c260bcf0b780b210aca0a730a1c09c5096e091708c00869082007d7078d074406fa06b00664061b05d20588053e04f404aa0461041703ce03840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 16 then (0x4001f20f2070837819a0c104902440c1b80cc05e02b014009d04a024010910027812406002f01000640230007083041780b805802bc13fac40c205f02a013ffc1fa0f907b0324171ac41e0070bf40ac05401c4082031fd07c83a01c20c905c6b103501980c90007f03f01e20e806803381980b005702b35881fc0be05400fd540148064014009eae6b1d62023d62013eac70303e81c40da066be01f40f407403601840798d8ba20ae05400dc04fe40e106e835819a092afc09000877039c1bc0d7068033c19404ed620e00307030bf03f81c808003f81f40c805e02b813c07d55022005002480c005a02000f8047341780b005682a81490007c83d01e00e406c03201700a8eac7030b801fc0fa0710320140092030eac70303f81c40de064aa8110028013406002000c804401dd58e0655409701b80c803e01800bc05200e002756381955025c0ae037019007c03b01800bc01c004aa804f008803c0090006102f01600a0038010006402c014b002000fe06102d816004001deac7032aa04b80dc06401f00c005e02d0070012d008803c01c00d802800c004aa802f008803c009b60cd05d828013a099f907903681b20990497883ac1b80cf0668233b51c0fb81bc0d0067832810e04ed6205a02b01535881fc0c205f02a5f010007d03a013408a03c006ff83e41e20ee06803241611e02f00f807602000f807402df20f607a03c41c20d805c7e83841bc0d80680283f41f20f60708360171ac4aa80d402a007c03a01b00b801358835c0b4054d620d403f817c0a804fbf20b605700d805d60413801cb0209800c5d305600b2e982a00517ec16c036bf60ae01763705d00eb2f8320091a2419c04e,0x133f12c1125111ed1189114a110110dc1090104710150f8a0f4b0f0c0ef40edc0ec40e780e210dd50d8c0d670d040cdf0c450bd20b890b180a980a4c09d9093f0898085907dc077806de067c063d05f405ab0562054a04f404c20483041f03c90365030f02c6027d020a01d8018c014d0128010300de00b90094006f004a00250000) else (if page < 17 then (0x3f81f40e8071036013c07601fff07083041780b8058027e6c0b602080ec06e02600b7903701ac0bb0500274119580a804f024004a01e0085f00fe07d03a01c40d603cbc02000fe07903a016006f7803c81d00e206102480e23c05e02080dc03e0190074b00d804101780b404800cf6077039c19e0c905b82a6e007d03881a00a0041016de00fa0790388160092038ff06e036c1940bb04fd5505702b012402e0164700fa04d00e8064023f20f107703841920b0e806483041520a4048de00fa07903b01600831802c010403a01900b5e00fe07903401840af920c506082741320968e017008201d00d0066e9027012001c0085d204f024003c010ba4098048006002155413c09800f0062e9027813001e00c5d204f027003c01cba409c04c007003169c15009e014007ba01820ad054829ad382d81500360147e83e81e20e1066f902e816c0b3eac7032aa04b80e206e03200f80760300178038009ac4aa811e06a01780a803e010007c03a00e0027141e40f107083701b00d40680280125e40ee07202f815e0a9053824811c0848003c81d00d006102f01600a00380104001f20f207083781a00cd050024bc81c409e04902080f807802f01079037c1a80b8050026c132094bf00ec05e02b411804101880475883500fe07b03c81dc0c80548f015c09e03e010007c03200e8f017807c03b010007c03a00ebf82000fa07a03600c005a02ab802000e206e0280124082029b002000fe06102c013c092020fa07403881840bc04d01e00825007902480c00520240044001c20de06c033418a0a0dc06c01d80dc05e02d014ff02b813c09002080fc021b00c805c02a014009904a0240109f20f207083501a00cd060827c124060a001f40e204101f00e0040011b802000e206e036012408a030dc060827413208c8003e41e40e106683041600a004f02741240910304001f20f2070833c19a0a00490182aa05382200ce037014009e04902280c00400110024001820be05c02c013a091,0x16ae164c15f6159f154914f3149c144513ee1397134012ea1293123c11f311a7115d111410cb108110370fed0fa40f5a0f1b0edc0e9d0e5e0e1f0de00da10d620d260ce70cab0c7c0bd50b3b0abd0a4009c3095208e30880081a07b4075006ec0688062405c0055e050704b0045b04050395031802b402500214016f00fe00570000) else (0x1ac429c0ce03701900bc054028013c09200ed6207f037819005fac41fe0f907883901a80c104fdc4100079034016008203e01800831b05c01820ae04602000e206e0340140083f00e006a03201820a004f8264128088d706482e016e0a004c82535887141fe0f107083601920a0d6205f02a013c03f0007c83d01ce0c705c65f0628130090045fc07c83c01820410180083f01f20f006082480820300106702000dc06102f013c092045018008002200ef207783901820b805b02b815a0ab054f6030415a0aa054fd030417c0bb05b82a80833605b01bc0ce03e01c00dc065fc0fc07c83c01820410180083641920c5058028012208e8003f81f40e806e02f013407c03b9401bc0ce03801800a40492c03600f006002d0148032fd17441d80c105500b00510006802080f80780300148098040008e283d817c0bb05c02dc15e0a9bf82000e206e03081780920450180083f01f20f2078039019a0c105782b4153ac42c008003f81f40c2054028012408a020f707382f81600af0477d03881b80a004902080f8052020db066830413a099048c001820be05c02b4140091fa07403881b80b80500268104061ee0f5074030417e0b805702a4083ac42fc08003f81f40dc06402f015c07d0006082f81700ad0548282c0024812002f00f804801e004be02000fa074038817009a0418003c81c20d806a033c1920a00494001e40e106a033c1920c104c824a000ff07c839c1b00c905c55409701b807c02f01680a403e0048003fc1f20f207083501a00cd050024b4419a0c506082b4153fc0ae04f026008203f00c75638183981c806603275638185c01c807d03c81c40dc05001875638185e01c807f03c81c40d406402c4001e40ec07402c00e004001900b0052f012804001e40ec07101c00c0052026fa07103081780a004d01000740192808003e41b00b803a80c0052008f7070035017c0a004f825812408e8003f81d809e03e017808003e01adb06682f81760b005682a80757c09602000fa06b01d80c005be40e206102f01240400190044001e40e204901800a40400199701c40ce03e01b80c005e02aff07883ac1bc0d00608284083e40d406782f814009f04d023a7407f03e80ec05e02d00f8077e81d00e206e0308134078030,0x19b1192418e5187f180e1781170416ae1648160915bf1580152a14c7143013b31377132112bd125a12041194113d10e6108d10100fac0f2e0eb10e240ddb0d6c0d230ccc0c5d0bed0b6d0b160ab00a4c09db096a091308a0082207d90783073706b7063705ba053c04cd045c03ec037c031902b5025301f0018c012900c600620000)))) else (if page < 21 then (if page < 19 then (0x38a13a03e81ac07803b01b80bc055f00e106f036c1a80d00668320182098cd062830413a09a04cff83c41d80d006783041617c04001f40e806c0268076c008003081780b805000cc001e20ee076032418a0b0f907883b01a00c906082c25807d03580f006002f01680925007903380e006002f0148092f808003e81e40d805b020f802c014009104702000fa07103701a007803801800b40537c04001f40e8071026810403bc509b017c0ae04101d80dfb583b01b80c103e01e2e902601200610208086f012804001e40ec06701800a404df40f2071026811408203e01c00a40413605b01d807c03b01c00dc04d748130090020808403f0007083781920c506082c01400910474001c20de06e032418a0a09b02d80ec03e01b809802dd58e06178075839010007903881900b0047eac7030b8039010007903881b809e04d01875638185c01c808003c81c40dc04d01800472f871410b97c38a0e5d6216004001e40e206102f01500a004d01065f0e283577c16c0ae02080ff58858010007d03081780a80500248082f808003e81e80f204d02280f35882000f207103201840a804f02480c00410007f83841bc0dc064831418209ffe05d02d815c04101fe8832418a0b805802a4149d00b805802b41520888003c41920c506082e016c0b005702b41536004001e40c205e02481040230007e83d01e20d10668314179c0c2fc17c0bc03900fe07d03c81c80c805e02a010407c02200975638185f01c808003f81f40e8072033019009a03cbe02000fa07903601700832c028813408a03c01800b4053d58e0617007202000f2071037014009e04d02581163805c010007403400c8003841b80d80648280123ea0d806482801320918003f41c20de06483041240918003f41f20ec07403501920c104950010006102080f807003000ee5f0e281972f87140e2061028eb10a082000fa07902e0160082038d6207902d01640335c0a804f027008203100f0072000fd07d03b01c20cded610007d03b017607903ae8706701fc0de064017fc03801b20c804c7c83c81c20cd060827c124091fd07883a019a0c1048fc83c41820be05e02e0140091,0x188a1819179c175316fd16a6164f15f815a2153e14da148313c51361130a12be127212011185112110d5105710000fa90f1c0e8f0e020ddd0db80d2b0d060cca0c4a0be60b590ae80a9f0a490a000975091108ad07df073806e1067d05d6058c053504ec0488041703b3038e034f02dc029d023a01f00197014b010f00ac00630000) else (if page < 20 then (0x10007c83a81d00e405f02dc15e036ba009e00f5d004e0072bc13e0920478213e41e40f107503a6000f207883a01a80cf06282c0109bc0be050027c12c0920448213fc1f00f207783a41c80c8ff07e83e41e40ee07203781a80cd05f8264125fe0f2077839015fe40f1077839015fe40ee07202f81600af054824811c084eac72d07b03c81dc0ea074039018c0a6f206a033c17c0a004f8274124084f206a033c1820be04f8274124084cf04f824811e084f207883b41700ad054829b4019a0b005002641240910477f83e41dc0e406f03501820be0496482a412408a044f903c41de0e4067e682b412408d0436803341520a0049024411c08ccf049024411e084ba05a70115d22d4808ad4827804401eba45a704f008803dfe0f207883bc1c90007c83d81e40ea06c02a7fc1e40ef072033fc81de0e406782bf3c15e0920478212bc12409104782134019a0b005482801240910474001f20f107403601a00b805849022810c084f207503981c97e02500a804c02400f2071018009ba01900b805802b415209804802135887142e208003f81f40f2071037017807c03c01c6c030414009904b0252000c105d82e01600a004fc001f20f407883601700a9d6207f03e817808a04101d80e005a0290107903901820be05d82c015e0ad04700eb5881ce000e206e028013407803001680900190007e83e41ec0d805c5c010007103701b00d004f026fd836c17c0b6050027c13008e0434001fa0ec06e02f014009d0465c010007903881b80a0030014de01f00e004001f00c805802800e0045f805602a008203180030817809a04502080f806002d0148083b585e01fa0f106e03341820800308124070029fd07c83d81c20d8060c001fa0f4078833417809d88014008202d010007402200ea001fc0e204101f00f0070020008e102f01700ae05001c008003e01900a68030412208e04602225807d03580bc05a029,0x15cd155c1537151214d6149a142913c6137012d9129d126111e4116410f4108410480ff20f8f0f1f0ee30ea70e6b0e080dcc0da70d820d500d110cd50c7e0c420c060bca0b8e0b2b0ac70a980a6909f6098608df0896083f07e8075b06de06c6064905ff059b052b04c7046303e703a8031e0284023b01e40180010f0093004a0000) else (0xcb05d0270137dac1e20c105f02e01600a002080f7ec1be0d606a024bc81a80cf05f028013e0990427142740ee07603ac1940ba01f00f007603700d75638187142e008003f81c40d004d0184001fe0fa07b03ac1820af8003f41e80eb06e02f3a01820b705782a4149e40e6066830415a0a904ef403041600ad0548222000fa07903881b80ce0570278134071f40f2071030812407002000ed8410007902c01240700300148022000fd07a03ac1960bcf907883b81d80e806082bfb81ba0cf066831818a08e0277b835c1820a004c8252c0027812409002780bc01e004eac7032aa04b80dc06401f00dc06002f0070012fd02b015004101880472f87140ab1c02e010404001d00a0033c81d80e806102f01700b004101c0082b814009e04b00b805001e00e0060021ac41f006102d01640a9e40c205e02c014008203e01e00c004197c38a0cc0645d204f02700c2041010c001fe0fd07903b81c80de06a02f8125ac423c05602a013c07c02000f807401d7d04001f40f207103701b009204501c4001c40dc06c02800f005a0290065f010007d03c818409a02da001e40c204101f00f0060020d6210106081f80e1a242000e406782c00f80700264001fe0f907903b81c80de06a02f81259209204882281137401b80c10460070031e40ee07203781a80d0067832412408e0277903b81c80be05d82c015e0920470213c81dc0e406082f815e0ad0490238109e40ee072030417c0af054824811c084f206a033c17c0b7050027c124084f207703901bc0d40678324124091042013bfc1f20f207703901c20d406082f8125c5079033c19a0be05b82c015e092f2072033c17c0bb05802bc124084f2072033c17c0bb05802bc124084f207203781a00cf06682f81600af049021009de40e4067830417c0b005782b4124084aaa0ae054024805c028ff07c83c81c80de06a030417c0af049555056027805801e8003fc1e40e406f030417c0af054823ae80240021e40e606682f015a0a9048f703b01bc0dc06d834019e0cd049024009d55415009804900a003155415009e014008803d55413c09c00f0072aa82b813002e00c7903981c80cd05d82c015a0a4,0x18b81889181617da177716df165f160815be1575151f14d6145913f71386133c12e61283123a11d4113a10ee10c910720ff60f790f2d0eb10e7f0e330db50d350cb70c470bf00b8c0b4d0ae70a690a2d09e1095708da085d07e0077006e6066905f8058805180481040403b8033b02fc027e025902030179012d00e100a200630000))) else (if page < 22 then (0x8003e41e40f106a033c1920c50580213b584001fe0fd07c83c81a80c905f82f01700ad0494001fe0fd07a03ac1780ade283fc1d60be05e02ec1640ad8003f41f20eb06e0306000ff07e83e41e40df06a02f01700928003f41e80f206f83641a80bc0496b10e283581a808003081600a004101f00f00760370180082e902781300900208087fc1f20f207883901c00d0067033018a0c1058028413c084020ff83c81c80d40678324124091042013b6c1780a004e8250119fe0d606082fc12e086ba409e04e026008202100c4001fe0fd07c83c81de0e406683141780b8ff07c83c419a0c1048c001fe0fc07c83c81a80be04f826c1240860427903901a80c8062830414009f04e826c12e0940490213fc1f20f207803901b40d4064030417c0a8050026c1320940497f83c81c80c105782a41240910424001fe0f9079038419a0a00490247fc1fa0f907803b019c0c104f0248122041aa80f207203781a80d0067831415e092042013bb584001f20f206a032417009d04901f80f98d8ba212805b02a00d00300178092000f207883b01c80cf0648314161c0c2e00fe07801b00d0041017d5402f017007c03c010007c03a01900700300095c0ac0540104062011bf01fc0f4079030817807c037ae0540270120041018807002174813c09c04c02400430007903c41d80e406802bc15bd80c105802b41540a4ee06082c015e0aa04f823b2f87140b4056bf01fc0f407903b01b808203e8003c81c20dc06a033c19a0c80500260125f60f707903bc1c9fa0f907b03a0183e40ee07202f816e0b0057824811c084d6217e04001fc0fa06e03201780a804f01f7141ec0b805b82c814c096e283e41e20ec072034019e0b0020eb107c03c41820be05e02e01600a004001fc0fa079030817809204101f00f0070020b082000fe07d03c81c80dc06402f015007c038011004b8183c00e1fa0f107703a01a00b0d6207903501a4093ac41ac0d403c8164093ac42c00f804001840bc05a02800835883fc1e20e406a03381820be04802100a804f026812003e00fe2813400bac429c0ce03701900bc054028013c09a00ed625540a7033810806e02f01500a004f026807c0090007e83d01e40df06b03501780928003fc1fa0f4076036c179c80c505602a014bf20f107583141820be05d82d815e03ad1216008003e41e40f106a032418a0b805802100fe07d0268082e884b01e20c105881f409a03c01800b80190007c83c81c20d00668304132092ed60fe07e0204083fa0fa07883b01b80c1,0x1ca81c2a1b831b2c1ac81a7e1a00198f18ce188217b7173a16f116a8164f15c4157b14e31432136712f7128611fc116210d510620ff10f8b0ef10ea80e440de10d950d310ce80c920c600bfc0b710b350af90a7c09ef0998092708180766074106f806b9066d05fa052c0509047c03d50364030d02d10254018600f9008800490000) else (if page < 23 then (0xbe044015c0ac04802000fa074030813c09a04501e00c005c0208003f01e40e106f03681a80d0066032758835010007f03e81ec0f206403081700a80380107883b01ce0e106803041617e0be02000fe07d03c81d80dc05b01e65f0e284001fe0f807703841820be04001f40e203c01c00c3ab1c0c2e008003e81c40c804f02480c2000ff07b03b81ac0d405f6b10b004001fe0d406082000c20540278124041ac4ba40ce066831418209004001b80c806102a013c092045018008001de40de06a033c17c0bb050027c109fa0db05f02ec16409f01d555057024005c010938003f01e20ee073834418a0b005602a6000f907a03841920a9ff07e83ec1f20f207203041530007903c41dc0d406803141600a904240017008203e01e00c004001d00d0066000f907083781920c1048fc83c81e20ee072034019a0c105853819c06e02f013c09a0460077383241700b005782a4111c507083341600ad05402801300910424001f40f407903081780a004d02280f0041fe0f907903c41c80cd06082a6c008003081780b005000ec001e40ec07103601a00b004f0185e02e81600ae056829011808af907883a41a80cc0628212000f907a03c4192099f9074039c1600af05682a6000ff07e83c81c80d406782f8125c507f83e409dd20e706f034019e0ca0274001fa0f907a03c01ce0e406c0320183c80db064031417809f04e82672f87140d4066b002000f2071030816c0b00500105c410007903b01a00600290135d204f027013001e00ac7009a03b010007c03a014ff07c830409d0007f83e41ec0f5077036417c092ff07c83c81e20e4070835019a0c10490107e81840bc058028010407c03801800838a0ff07c83c81dc0e006f83501900c105f02dc125e00ae0560240082031ee07302f816c0b005782a8151e20eb066830415e0ad0464001fe0fd07c83c81c80d4066831417c0bc05c024a000ff07c83c81e20e40680334161dc0de068033c19a0ba04f026c1240840277703781a00cf066826c11604e8003801820bc05c02c013c09c04801040437481380980208084023c507f83e41e40e406f03501820be05b824b6c1a20cd062830414009f04ef003381380900270104043b00c905c02a414009904a7e03e41820b10548248082020e283e817c0bc05d82a8135e00ae0540240082031c6c5d105702a0082031,0x1ab019e4196618bf186917eb172a16aa165315b914d11461140b13cc13c4134612fc1299121b119e114710d71073101d0f9f0f150eb20e5b0deb0d880d320ce80c920c210bf10b9b0b1d0aba0a880a1709b30967091008e1087007e6076a06c5067c061905c3051e04ad042303c0033502e9025e01fb01a5014f00ec0095004c0000) else (0x344997c38a0ee07003301920c1037018408203fd120fe07883501820b1042018408203f0087e83c41dc0e8064830412397c1de0cc060818408203fd6202e00f004001e00a0030012000fd07883bc1d60be05e02ec07597c38a08003c81c40dc06102f01340600208003f81e40f107783901820bc05d010407e03a01700780210007e83e41e40ef072032418397c1fe0c102080fffc1fa0f207683901c20de06a03401920c105f7142000ff07e83c81dc0df06a02f81780bbcbe0c102080fc023ac429c110072033813c08403201780a8050027813408a0300178080022004d62110057027813004f02680c005c02000f00475885382200ce057027810806e03201780a8050027813408a030010004400997c38a0ff07e83e41820becbe1c508003c41dc0ec068830416008003e01840bc05001c0082000fd07a03c81e20e907203841a80c906282d814003a01b007a000fe07e83c81e20e407083241820b8058010407e036017007bf41f20f107083501980c9062830410997c38a0c105801f00a2011cbe1c508002c00f8051008e5f0e285e02000fd07083781b80c105002000f207101c6b10bc04001fe0fd07783901bc0be05d82000f207103200e2000fd07b83d01e40df06a02f32f87142000fd07c83841820b80507142000fd07c83c81c80e106a03341820a0cbe0c103e810407ffc0f106082c413c04101f80434484401a80c105f02c4140084038012406c03001700a004001e,0x10b6101c0f8f0f390ee00e7a0e090d7c0cbd0c590c1a0b830af80ab909c4092a083507dc070e0642057604f904a00447039302d2026e01fb0170013100ce0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1503 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8839 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x20000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000400100001202000000000000000000004002000000028000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8840 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8840 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8840 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8840 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8840 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8840 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8840 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8840 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8840 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8840 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8840 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8840 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8840 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8840 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8840 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8840 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8840 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8840 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8840 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8840 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8840 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8840 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8840 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 31, refAt (1472+i.val)<8840 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1503) : refAt i<8840 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8840, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1503) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8840, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1503
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe782508039e092600e781828039e047600e781668039e175600e782a08039e00d600e780388039e174a00e783b38039e129200e782da8039e01ce010b83e98042e050e010b80ea8042e107a010b85bc8042e06fe010b8174826d201cf07670073c251401cf053b0073c14f401cf0a550073c171401cf07ad0073c2eac01cf05410073c1e0401cf07950073c245c01cf09490073c1f9401cf058d0073c2e1401cf053f0073c0b3401cf03050073c0d8401cf035f0073c0cd401cf08eb0073c01bc01cf006b0073c01c401cf0ba50073c01d401cf00730073c01ec01cf00770073c01e401cf032d0073c153401cf094b0073c16d401cf00d30073c039c021708130085c27ac01e30b9b03194039e16ca00e782508039e092600e781828039e047600e782da8039e03a200e780e78039e01ce00f184f5803c613f20aae8073c034c01cf008b0073c1e1c01cf038b0073c0dac01cf03750073c14d401cf04770073c1bdc01cf00e70078c0fdc01e30b6d0078c2da401e3010b0078c1ef401e303e10078c1dec01e30bb50078c03c40dd1010985b2804260ece010981b08042606be010980e680426066a01098475804260a760109829e804260b8a010983d6804261756010982a08042600de0109803580426174a010985c2804260a7e010980398042600f60109803c80426065a010984a28042614aa010982a680426122e010984a4804261296010982da804260ec6010983c0804261442010980848076e071601db84098076e08ee01db85138076e13c201db80e88076e039e01db85b48076e03aa01db81b58076e06ea01db82528076e0ef601db83e98076e01ce01db81fb8076e039601db83dd8076e01e201db83268076e021601db818d81a7202130b650084c0cb4021307670084c14ec0213053d0084c16d402130a550084c2524021309170084c251402130b850084c2e9402130bab0084c0d840213035f0084c0cd4021308eb0084c1d8c021307810084c2884021307e50084c1714021307ad0084c1504021307c70084c124c0213006f0084c01c40213053f0084c1284021300790084c252c021302810084c27440213088b0084c1f4c021307a70084c24540213010900edc08e403b705a100edc18f403b70a2700edc277403b7031100edc22341149010983c3804260a6a0109803a8042600f60109803b8042600f201098196804260ece010981af804260476010984008042603a6010980ed80426165e01098452804260756010980738042616960109808481bce029a06f3837981aba0ec707e503b1c17140ec707ad03b1c15040ec707c703b1c124c0ec7053f03b1c12840ec7007b03b1c01dc0ec7007903b1c0cb40ec7076703b1c0d840ec7035f03b1c1e540ec700d503b1c1d8c103b088b040ec1f4c103b093d040ec232c103b0543040ec1684103b04e3040ec177c103b0357040ec1b74103b0353040ec2ac4103b099f040ec0d1c103b033b040ec1abc103b014d040e4222e0942088b81838222e03be023a83b1c03540ec705c503b1c1eb40ec7054103b1c1e540ec707e503b1c1f1c0ec7049303b1c01ac0ec7007103b1c14fc0ec704a103b1c01ec0ec7007703b1c01e40ec7032d03b1c1d9c0ec707630445c048c1117093d0445c1abc111707d30445c059c111703070445c145c1117023b0445c07541117037f0445c204c111703650445c03ac1117088b0466c194c119b03790466c0d4c11990763806a81d8e0926076382e281d8e0f5a076382a081d8e00da0763803581d8e00e20763829f81d8e09420763803d81d8e00ee0763803c81d8e065a076383b381d8e06c2076381af81d8e0b6a076382a181d8e0b420763827181d8e0476076382ef81d8e06ae076383b1827fe03aa09ff83e9827fe119609ff836e827fe06a609ff8558827fe133e09ff81a3827fe067609ff8357827fe029a081c83b1c2d940ec7032d03b1c0dfc0ec7081303b1c11dc0ec702eb03b1c0ba40ec704a503b1c26d40ec709ff03b1c0b740ec704cd01024073616ca01cd829d807360a7a01cd82e2807360f5a01cd85d5807360a8201cd80378073600da01cd80358073600e201cd85d280736170a01cd829f80736094201cd80398073600f601cd803b8073600f201cd8196807360ece01cd84a280736122e01cd84a48073614aa01cd84a5807360fca01cd83f1807360fc201cd82da807360efe01cd852480736152e01cd85db807360fa601cd818380736123a01cd82f680736092601cd85de80736154601cd83e380736039a0763811a81d8e03aa076380ec81d8e03ba076384e581d8e06fe0763840981d8e06de076381b281d8e0a620763823b81d8e143a076381fb81d8e0a96076383c081d8e0f2a0763806781d8e03de0763835681d8e0d5e076384a781d8e0696076381a381d8e1236054280f7c04ec03df014b00f7c1d8c03df0a9500f7c0c6c03df03ef00f7c082c03df01ef02a24073616ca01cd829d807360a7a01cd83f2807360b8a01cd848b807360f8e01cd824980736060e01cd848e80736152e01cd84a280736129201cd852a80736129601cd81b0807360f5a01cd82da80736171201cd84aa807360a8601cd819f807360a1e01cd8154807360f2e01cd814980736116201cd831b807360f0201cd819b807360f2a01cd84a780736014a01cd809d80736029601cd854a80736019201cd818b8073607ca01cd85da80736062601cd81f58073607de01cd84db80736124601cd80e682efe0c4a036e85dec2d94177b030705dec1d9c177b036105dec0a34177b0b9705dec08d4177b095505dec1e74177b0293028742ede0ece0bb7852482ede0a760bb7829e82ede0b8a0bb783d682ede17560bb782a082ede174a0bb785c282ede0a7e0bb784a282ede122e0bb784a482ede12960bb781b082ede0fca0bb782da82ede176e0bbd85de82efe0b1a0bbf83e382efe0f020bbf83f982efe0b860bbf818282efe17760bbf831882efe0c660bbf815c82efe058a09b485dec2edc177b034305dec1d9c177b0a4905dec2ef40a75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14d00edc168c03b706d100edc0cfc03b700e504b140746068e01d18091807461562054280e7c177c039f072d00e7c0d44039f054300e7c048c039f00e504184042e0942010b81968042e060a010b81668042e0516010b84818042e0c66010b85d78042e1766010b8263826d2021301cd0084c0cd40213053b0084c14f4021305c50084c1eb402130bab0084c15040213006f0084c01ac021300710084c2e9402130b850084c14fc021304a10084c0cb4021307670084c2524021305b50084c0424021707f30085c0c14021702cd0085c28dc021700e70085c0a2c021709030085c18cc02170baf0085c2ecc021704c704da4039e065a00e7829d8039e0a7a00e782e28039e0f5a00e785c28039e0a7e) (ReplayFast.packedGroup 2 0x1db85b28076e094201db82da8076e0fa601db83ff8076e054e01db828b8076e03be05bc80e7c14ec039f053d00e7c1f94039f05c500e7c245c039f07c700e7c0d84039f035f00e7c0cd4039f08eb00e7c1eb4039f053f00e7c1284039f0a5500e7c1e9c039f091500e7c232c039f01cf00edc0d5c03b706dd00edc0d4c03b701d100edc1abc03b7))))
def a0 : List (Nat × Nat) := [(115,0xcbe0f106703341820b7058024008203f), (120,0x197c38a10007883b81d80c105802000f806102f0140070020), (132,0x197c1bc0c105b82c008203f), (133,0x3f81fa0f2078839019a0c1058024408203f01d00b803c010), (230,0xcbe0de066030408203f), (231,0x197c38a10007603341820bb04001fc0f807103080e0060020), (232,0x1dac1fa0f606081c40d2049), (237,0x6b108003f41bc0d406803341900c105f02c0122060), (247,0x1ac4aa817106702f81780bb05902bc10806e03201780a8050027813407803a0100074028004), (945,0x6b107f03901a80cd06082dc16007c03881900a804f024810407e010), (1499,0xcbe0cc060818408203f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e9809280ba60e6a02e9843b80ba606f602e985da80ba607d609a08165c2d94059700cf0165c1f94059705c50165c1f1c0597014b0165c2a54059701670165c05240597013b0165c1eb4059705b50165c0cfc0597050f0165c0aa4059707970165c0294059700c90165c0f9405970bb50165c0fac059703ef0165c1af4059707530165c248c0597034b0165c04ac059703570165c209c059703af0165c16440597090b035f404c616ca013184fe804c6060e01318039804c600f601318196804c6092a01318249804c6045e013182f6804c61286013183c4804c6079e013181e2804c61242013184de804c6134a0131829a804c60aae01318154804c6108e0131809880b2e00120a3e80edc2d9403b7053b00edc1d9c03b7094500edc14f403b705b500edc042403b7010b00edc1f4c03b705e300edc1e0403b705c500edc1eb403b70b8500edc14fc03b7030700edc1f9403b70bab00edc150403b7091700edc039c03b707c700edc01b403b70ba500edc128403b7007500edc01ec03b7007700edc0cb403b7094900edc295403b7036100edc0d7c03b7033500edc0a9c03b708eb00edc035403b701db0165c0b2c05d304850174c2bcc05d306e7034240b2e16ca02cb82e280b2e0f5a02cb82da80b2e039a02cb82a180b2e024602cb835780b2e02ce02cb816580ba6067602e9857980ba606a206c08165c2d94059702a70165c190c059706e70165c0a240597090d0165c1a14059705ed0165c29ec0597047f0165c12c4059704b301014076e0b8a01db83d68076e0a8201db80368076e046a01db80ef8076e0ec605ec80e6c2d94039b04e300e6c2e2c039b0af303cd4042e0a76010b829e8042e0fca010b82e28042e0f5a010b85d58042e0a82010b83b38042e122e010b80738042e0f8e010b80848042e0682010b85c28042e0a7e010b803d8042e00ee010b803c8042e06c2010b81af8042e176e010b848a8042e066a010b84758042e039e010b82a18042e0b42010b824c8076a01cf053b0073c14f401cf05c50073c1eb401cf0bab0073c150401cf006f0073c01b401cf006b0073c01c401cf0ba50073c2e1401cf053f0073c1d9c01cf09450073c252401cf094b0073c16d401cf07f30073c0c1401cf01cd0073c1f4c01cf0bb70073c2eec01cf03350073c042c01cf0a370073c039c0bd901cd85b2807360a7601cd829e807360b8a01cd83d680736170a01cd829f80736060a01cd808480736175601cd82a08073600de01cd80368073600d601cd803880736174a01cd83b380736128a01cd84a48073606c201cd82da807360ba201cd85c180736039a02cb852480b2e172e02cb814680b2e090a02cb824980b2e046202cb85cc80b2e128602cb84f582a82039b0b6500e6c2eac039b0ba500e6c1d9c039b094500e6c14ec039b053d00e6c16d4039b010900e6c1744039b0b8300e6c178c039b05c500e6c1eb4039b054100e6c01bc039b006d00e6c01ac039b007100e6c2e14039b053f00e6c2524039b010b00e6c039c0bd90109829d804260a7a010982e2804260f5a010985d5804260a82010985d280426170a0109829f8042600ea0109803d8042600ee0109803c804260ece010984a2804261296010980e680426021202cb811780b2e046e02cb811a80b2e059602e983f980ba6177602e983e980ba6050e02e98153817ca059703610165c0d7c059703350165c23ac059709170165c14ec0597053d0165c1714059707ad0165c1f94059707c70165c076c059707d30165c0a9c05970b890165c1a2c059705430165c0cdc059701230165c2e3c0597016703574076e0a7601db829e8076e0fca01db82e28076e122e01db83e38076e06c201db81af8076e066a01db84758076e094201db852a8076e0f5a01db83d38076e122a01db84658076e039e01db82a18076e09c601db82ef8076e06ae01db836e8076e06a601db80e88076e133e01db83578076e067601db80a681b42039f012300e7c0394039f04fd00e7c05340da1010983b38042606c2010981af80426039a0109819a8042611d60109829d804260a7a010982e2804260f5a010985d5804260a82010980378042600da010980358042600e2010985d280426170a0109829f8042600f60109803b8042600f20109848b8042612920109852a804260fca010982da80426021201cf82f68073e021601cf85518073e0f8e01cf80e78076e0b4201db81838076e024601db83e98076e0f4e01db848a8076e01ca01db827e8076e029a06d080e7c14ec039f053d00e7c1f94039f05c500e7c1eb4039f0bab00e7c1504039f076700e7c245c039f05b500e7c2524039f0b8500e7c14fc039f0ba500e7c01c4039f006b00e7c01bc039f01cd00e7c01b4039f010900e7c17b4039f010b00e7c2a8c039f07c700e7c0d84039f035f00e7c0cd4039f08eb00e7c1404039f007b00e7c01dc039f007900e7c0cb4039f094500e7c2954039f01cf00edc0d2c03b7026900edc0b2c03b7080b00edc076c05d309b50174c053405d307a70174c245405d306d10174c0cec05d300e50174c150c05d304e3059c4073e0a7601cf829e8073e0b8a01cf82da8073e0ece01cf84a48073e0f5a01cf85c28073e0a7e01cf85d28073e175601cf82a08073e00e201cf80358073e00de01cf80e68073e00da01cf80848073e0bda01cf80858073e154601cf81b08073e06be01cf819a8073e11d601cf803d8073e00ee01cf803c8073e122e01cf852a8073e039e02e9814480ba6050202e9813380ba60fa602e983c080ba6127a096280e7c2d94039f053b00e7c14f4039f05c500e7c16d4039f076700e7c2524039f07ad00e7c2e14039f053f00e7c2e94039f0bab00e7c1504039f007100e7c01ac039f006f00e7c0734039f006d00e7c0424039f05ed00e7c042c039f0aa300e7c1404039f007500e7c01ec039f007700e7c01e4039f032d00e7c2514039f094b00e7c076c039f01cf0174c24e405d303cf0174c26f405d301d30174c18f405d306250174c277405d309bb0174c11640b9d) (ReplayFast.packedGroup 4 0x1ae16ca006b83b3801ae128a006b848b801ae1292006b852a801ae1296006b829d801ae0a7a006b82e2801ae0f5a006b83f2801ae0b6a006b803b801ae00f6006b803a801ae170a006b829f801ae0942006b85d2801ae1756006b82a0801ae0212006b8073801ae0f8e006b8085801ae0fa6006b8183801ae0bc6006b83c0801ae03b6006b83bf801ae1492006b8035801b600de006d819d801b615e6006d8149801b60532006d81a8801b60ef2006d82a1801b602a2006d84a7801b602ce04f48035c2d9400d700cf0035c1d9c00d70a970035c171400d707ad0035c150400d700710035c1f8c00d705b50035c174400d709cb0035c14c400d705e30035c0c1c00d707e50035c1f1c00d703410035c01b400d7006b0039c128400e70073003cc01ec00f30077003cc01e40263032d0098c1f84026302310098c077c026301d90098c0774026301cd0098c17b40263037f0098c204c0263054b0098c0dbc026303650098c150c026304770098c0fdc026301ef04a7401be16ca006f8067801be0ece006f854b801be0b6a006f82f1801be0ba2006f8183801be0fca006f82e2801be0f5a006f82a0801be0f8e006f81a0801be00de01318036804c600d601318038804c609420131803a804c600e60131803d804c600ee0131803c804c6065a01318098807ce039a01f3811d807ce0a8601f382ed807ce129e01f3809e807ce029601f3854a807ce059601f38490807ce102601f381bc807ce03e6))
def a1 : List (Nat × Nat) := [(53,0x32f830408203f), (230,0x10007e83e41e40e106f83501780b8), (231,0x10007903881b80c205e0280124060020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778129801de04ae00778124801de116200778273801de04f600778118801de046a00778150801de08da007784db801de0afa0077822f801de098a00778531801de0c2a007782468186a005702830015c1284005704e30015c126400570bad0015c1fbc005705070015c0924005709b50015c298c04f5002585b2800960ece00258524800960a76002583bf8009600d6002584a280096122e002584a48009614aa002584a58009606c2002581af800960a7a002582e2800960f5a002583f2800960b6a002581b1800960b2a002580678009600ee0025848e80096141e00258012800ae0a86002b8271800ae0932002b85d6800ae0532002b83f7800ae131a002b85b0800ae1712002b81a3800ae06a6002b8112800ae148a002b82a0800ae0352002b83ca800ae0d76002b80ce800ae0342002b854a800ae14ea002b818b800ae00ba002b802c800ae0d32002b851581dd2004b0b650012c1d9c004b03610012c2924004b053b0012c14f4004b0a550012c2524004b09170012c2514004b006b0012c1dfc004b00770012c01ec004b091d0012c033c004b05c50012c1f94004b05950012c0d7c004b03630012c2a5c004b04a10012c153c004b094b0012c1eb4004b05b50012c06cc004b04110012c00ac004b05410012c04c4004b002f0012c076c004b093b0012c0754004b021d0012c143c004b0a450012c1e5c004b02930012c0294004b079d0012c093c004b02450012c0944004b01ef0012c253c004b01670012c2e34004b02cb0012c10dc004b08a30012c0b7c004b068d0012c189c004b01cb0012c0bc4004b03570012c17b4004b01490012c0cfc004b04a10012c06cc004b04110012c0874004b01670012c0b2c004b012b0012c1af4004b03150012c0514004b013d0012c0754004b0a0f0012c1d9c004b01f30012c08bc004b07590012c0864004b03250012c22dc004b06090012c0c84004b00250196c1e14065b038b0196c0e14065b01250567400960826002583b78009600920025801280dd205d306bf0174c0ff400c102cb83f280b2e0b8a02cb82a380b2e0b2202cb817180b2e09aa02cb831380b2e0cca02cb81a980b2e06a206be80f9c2d9403e705b500f9c143c03e7033f00f9c087403e704a100f9c1f9403e7087d00f9c120403e7048500f9c07cc059702190165c151c059702e30165c13540cc9021980a4808660256021983ac808660d7a021980048086600920219802380e22001303750004c0024070d01f38250807ce0fca01f382da807ce15f601f384da807ce0a8e01f3816f807ce025601f383ac807ce0c4e01f38192807ce05e20abc80f7c0d3c03df032900f7c1a6403df0a6b0590400be019e002f82e2800be0fca002f82ca800be11de002f80f7800be16ce002f81ba800be0b0e002f8549800be005e01f38065820da03df08ef00f7c06cc03df00cf00f7c171403df07e500f7c165403df001700f7c014c03df0a9500f7c052c129d01db85b28076e082201db80d98076e0fae01db82978076e0b8a01db83f28076e0b2a01db83b38076e152e01db83f18076e0fc201db81be8076e139601db84e48076e00a601db82988076e0a6a01db84a78076e14b601db82a58076e0a6e01db80a08076e02ce01db841c8076e14b201db83c28076e0bda01db81078076e171a07248098c2d94026309ed0098c086c1489010b82e28042e0fca010b82ca8042e0fda010b84518042e0256010b84ce8042e068e010b80f082102021307d70084c14bc021308430084c0df40213049505a94039e03ba00e780ea80d9200f702a9003dc076412a9007381b7801ce06ea007381b8801ce04320a108015c2d94005704110015c06cc005707670015c29240057053b0015c14f400570a550015c2524005709170015c25140057006b0015c1dfc005700770015c2474005700cf0015c1714005707e50015c1654005703610015c0d7c005703630015c2a5c005704e50015c0d0c005704a10015c16d4005707950015c01b4005700710015c0ca4005700830015c014c0057005d0015c06240057019d0015c0684005701a30015c2a54005709250015c0c5c005700c90015c01cc0057007b0015c00ac01cf03390073c107401cf00930073c109c01cf050f0073c227c01cf04f50073c228c01cf09550073c04ac01cf04090073c089401cf01dd0073c1d4401cf06a30073c0c9401cf036b0073c0d9c01cf01e10325401ee16ca007b829d801ee0a7a007b82e2801ee0fca007b848b801ee0b2a007b84a4801ee14aa007b82da801ee06ae007b803c801ee0b22007b80b7801ee0f2e007b855c801ee0a1e007b820e801ee0cc6007b81a8813d200f306bf003cc267400f30351003cc0d2c0cc9007785b2801de019e007782e2801de0fca007782ca801de0ece007781b0801de06be007781b1801de152e00778272801de068600778250801de0f5a007782da801de0682007782f2801de0a82007780d4801de00de007782a1801de082200778036801de010600778029801de00ba00778038801de033a007780d0801de03460077854a801de124a00778064801de00e60077803a801de0f5200778015801de06ae007780b7801de0b220077835f801de133a007781a8801de06960664803ac2d9400eb0339003ac107400eb0a91003ac0d4409e9002b81f2800ae019e002b82e2800ae0fca002b82ca800ae0342002b8492800ae0346002b80c4800ae0fc6002b83f0800ae0f52002b803a800ae0ada002b82b8800ae0ad2002b85da800ae0a06002b8371800ae086e002b821d800ae113e002b82ee800ae0d7e002b834f800ae0172002b8204800ae0d42002b801581d3200eb07e5003ac171400eb03ef003ac0fc400eb074d003ac02e400eb05dd003ac1d440b21007381f2801ce0fc6007383f0801ce104e007380a7801ce02a2007383f6801ce0a0600738095801ce0ea2007381f8815b200e306bb0038c209c0d71006f8250801be093201cc8036c171400db07e50036c165400db094f0036c068400db06bb0036c209c0d71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x351044e407ce082201f380d9807ce032e01f380d1807ce010e01f38202813d200ef0b65003bc16d400ef0767003bc0d8400ef05e3003bc086400ef002b003bc0a0c00ef04a1003bc1f9400ef0a2f003bc01dc03e7027b00f9c07cc0643046d0190c26dc0643057d0190c11740643045f0190c128c064302a10190c1304064309e70190c2554064305fb0190c198c064302310190c089406430ba90190c11fc064307170190c17d4040d021985b28086605060219811e80866048e021982878139a03e70b6500f9c0a0c03e705e300f9c09ec03e7025d00f9c11b403e704a500f9c26dc03e7029300f9c115c0c81007785b2801de0506007782f1801de145e007783b3801de06c200778015801de0942) (ReplayFast.packedGroup 2 0x6430b650190c1044064301b30190c1d9c064303610190c01ec0643091d0190c1284064305b50190c1de40643050f0190c0544064309550190c139c0643031f0190c0cec064302550190c07bc064301f30190c1aec06430ab70190c1fa4064304230190c0d5c064300e70190c0dbc064306630190c0fdc0643))))
def a2 : List (Nat × Nat) := [(4,0x5702b013809002680b802000d), (18,0xcbe10007e83841980c1038813c082010), (21,0x8003f41f20f207203841bc0cf064831418204e), (23,0x1ac41c80d406702b813809004201e40e206402a013c09a04101f007c020004), (54,0xd620e406a02000fe07903881900bc054027813407c030), (55,0x8003f41f20f2070837c1a80c1), (56,0x1ac42fc0d404001fc0f206e03201780a803e), (57,0x2000ff07903901bc0c104e024011c02e0140078038010), (58,0x17808003f41e40df06a02f00f2076038815c08e038), (59,0x3969ac42000fd07803b81c80e106a033c1980c9060821009c041), (60,0x5e02e010007e83e817808003c81d80e206e034013c09a038), (61,0x8003f41c20de064831418209d), (115,0x3841820a10480078030010), (132,0x39c1920c1058027812008801700a003c010), (133,0x6b10b803901820af05682a4100071033019009e04d), (152,0x10007f83f41e40e406f03501820af), (237,0x1ac42000ff07e83901bc0c10570278120079038819009e04d02080f803c010), (247,0x74030415c09004401c4082031), (249,0x17f03c81d80e205802080f8060020), (268,0xfd07903841bc0cf064831c18a0c1), (357,0x3969ac42f010007f83f41de0e406f02f817808003c81c40d4038), (372,0x5e026c0b604001e40ec06801f00e006e016), (400,0x6b108003f41d00e106f03581a80d0064830415c09e03f81e40e206e02a010407c010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25835780096028e002580b38009611f20025828d80096171a002580758009608260025820b80e4a00170b650005c01ac001707670005c2514001709170005c252400170a550005c252c0017053b0005c14f4001705c50005c1eb4001705b50005c1dfc00170a490005c00940017002b0005c1cbc001705430005c002c0077031f001dc0894007701d9001dc075400770077001dc1504007705e5001d401de03aa007780ec801de063e00778208801de0366007783bf801de01b60077802f801de0ece0077854b801de069e007781a1801de0a7a007782e2801de0a9e007783f2801de0b6a007783e3801de00da007784a6801de0f02007780a3801de03420077809c801de00ee007b828d801ee00e2007b84e0801ee082e007b83f4801ee0e42007b81d5801ee140a007b83da81f1200770b65001dc1044007701b3001dc036c0077005f001dc1d9c00770a97001dc0d7c0077053d001dc1f94007705c5001dc16d400770b3f001dc04c400770a45001dc1e040077034d001dc253c00770147001dc04e400770141001dc052c00770167001dc146c00770b9f001dc2e3400770417001dc23bc0395000b85b28002e0a7a000b82e28002e0f5a000b83978002e0a86000b82088002e0366000b806d8002e00be000b83b38002e152e000b82728002e0942000b82a78002e06c2000b83f28002e0fc6000b83f08002e0b6a000b81968002e0f02000b82ca8002e129e000b80a58002e02ce000b80368002e0a82000b82f28002e0262000b803d8002e12aa000b82878002e0672000b83cb8002e0526000b80528002e0c6e000b81228002e0076000b854a8002e0192000b80078002e0022000b83df8002e00160321800680c860f0e032182a480c860ada0321829a80c860a5e0321828180c8613920321821b80c86043a032181658291200770797001dc02940077033f001dc16d4007705c5001dc1eb40077005f001dc06cc0077006d001dc150400770131001dc1f9400770595001dc253c00770141001dc04ec00770767001dc2a5c007708ef001dc10bc00770431001dc00ec0643021d0190c0854064301cb0190c00dc0643000504914072e0fca01cb82e28072e075601cb85028072e075e01cb800881f0200770b65001dc0cfc007705b5001dc04c400770167001dc05240077013d001dc051c00770411001dc06cc007700db001dc1284007705c5001dc153c007707e5001dc291400770b8d001dc0b2c00770437001dc04ac007708a3001dc1af400770759001dc133c007704d1001dc001400770007001dc0c940077068d001dc189c007709fb001dc0bc400770391001dc0714007701cb001dc0c8400770125001dc00ec079f08d101e7c146c079f053701e7c104c0f09039181d580e46009203ae80e5c27ec0397005f00e5c072c072301c501c8c0c840723003b01c8c146c0723040301c8c104c0723078501c8c0eec072303bf01c8c2104159d032181c880c86009203928036c1e5400d9002b85b2800ae004a002b802f800ae0ece002b8524800ae0a76002b83bf800ae00d6002b84a2800ae122e002b84a4800ae14aa002b81b0800ae0a7a002b82e2800ae0f5a002b82da800ae049e002b8129800ae00560321845880c860c6e032183c080c860682032182f280c8600de032182a080c860a86032180d4801b200570b650015c1d9c005703610015c2924005702530015c093c005703470015c00940057005f0015c14ec0057077f0015c12840057006b0015c2514005709170015c252400570a550015c252c0057053d0015c1714005707ad0015c1f94005705b50015c08c4005702250015c00ac064305430190c07340643098d0190c2e74064304e70190c0d4c064305410190c143c064301a90190c1f1c06430a750190c1e5c064301a10190c1aec0643042f036d400ae16ca002b80ea800ae03b2002b8112800ae063e002b81a3800ae00be002b81a1800ae0942002b829e800ae0b8a002b82a7800ae0ece002b81b0800ae0f5a002b83f2800ae0b6a002b80d9800ae0822002b8190800ae0a82002b83e3800ae14ea002b801580f3e028e03cf80d080f3e130e03cf803880f3e082e03cf81a080f3e0fd203cf83ca80f3e140a03cf856981e0206430b650190c14f4064307e50190c1714064305b50190c2cfc064305e50190c2914064307810190c0d34064304c70190c253c064309b50190c059c064303490165400ae0822002b80d9800ae063e002b806d800ae00be002b83b3800ae152e002b83f2800ae0b8a002b83e3800ae14ea002b80a3800ae0342002b809c800ae130e002b8038800ae082e002b83f4800ae0e42002b8502800ae0756002b83da81f12004b0b650012c1d9c004b0a490012c14ec004b077f0012c0d3c004b04a10012c01ac004b09170012c14f4004b05c50012c2524004b054f0012c2514004b0a550012c252c004b03610012c1eb4004b07e50012c16d4004b00250015c1e04005705e30015c22bc005702830015c24740057002b0190c150c064301b30190c1044064302190190c01dc064309c30190c2704064305410190c0cb4064302310190c0894064302350190c07540643032101e7c0d1c079f04c701e7c17fc079f09b501e7c228c079f061501e7c1354079f04dd01e7c053c079f08e101e7c1994079f0b2101e7c0d44079f0a7501e7c059c0d7d032185b280c860b8a032183d680c860a82032181a680c860a860321820880c8603660321848e80c86069e0321825080c860ece032183f280c860b6a0321819080f3e052603cf832080f3e079e042382688108e08b6042384da8108e1146042383088108e09aa0423826e8108e09c20423808f8108e029e042384708108e0cca042385908108e06a20423853a8108e02ce06be81e7c0f3c08470ab30211c133c084704b70211c26d4084707130211c1354084705f50211c19940847047f010340f3e0d1a03cf822c80f3e0c2203cf838c80f3e0c3203cf82fa80f3e08f602048196c2d94065b05e30196c2554065b08b10196c0a4c0a1d) (ReplayFast.packedGroup 3 0x3610012c14ec004b053d0012c1714004b07ad0012c16d4004b05e50012c00ac004b05430012c0094007701d9001dc1a2c00770269001dc09ac1331002b85b2800ae0942002b83b3800ae06c2002b824c800ae1636002b811282e1a004b0b650012c14ec004b053d0012c16d4004b07670012c2514004b05e50012c0d84004b035f0012c002c004b03350012c23ac004b00df0012c017c004b02a70012c01ac004b09170012c2524004b07e50012c1714004b01b30012c1044004b01230012c00940057051d0015c2e3c005707810015c059c0057059503574009616ca00258091800960822002580d9800960b6a002582f28009601be0025802f80096063e002581128009603ba0025852280096069a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b81b0800ee06be003b8005800ee066a003b8475800ee01be003b802f800ee054e003b8035800ee128a003b852a800ee0822003b8091800ee0d5e003b80d0800ee02ce003b8038800ee0682003b83ca800ee171e003b83c0800ee063e003b83b6800ee067608f88012c2d94004b000b0012c0a9c004b04a10012c1d9c004b09450012c2524004b) (ReplayFast.packedGroup 1 0xee0a76003b829e800ee0fca003b82e2800ee0ece003b848b800ee0f5a003b8012800ee0a82003b83e3800ee0352))))
def a3 : List (Nat × Nat) := [(5,0x32f84001fa0e106603040e2041), (18,0x65f08003fc1fa0e106081c4082011), (21,0x4001fe0fd07c83c81c80e106a0334182041), (29,0x65f08003f41c20c103c81c4082011), (54,0x6b1072035010007f03c81c40c8054027813407c030), (406,0x10007e83c81c20d4067832418a0a0), (456,0x5d02b813c09c03580ac03c01c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3782e8800de0822003783bf800de152e00378250800de0a9e003781af800de067e00378287800de0552003783cb800de014a00378018800de006e00df80758037e0a8e00df809d8037e058a00df806f806a606a20664809dc0e1c02770b67009dc0e0c0277037d009dc1054027709270549403ae014a00eb80c9803ae032200eb804b803ae02de074c806fc14ec01bf0781006fc245c01bf053d006fc171401bf0949006fc1f9401bf058d006fc2cd401bf014f006fc1afc01bf05c9006fc10ec01bf0379006fc005c16a90037829d800de0a7a003782da800de0ece003781b0800de1292003784a2800de005600378524800de051a00378068800de05e200368068c2d9401a309550068c18dc01a302930287400de16ca003781ab800de03ee003780fc800de03fa003780ff800de06520037829d800de0a7a003782da800de0ece003781b0800de128a003784a4800de005600378524800de065a003783c0800de0b8a003783d6800de1296003785ca800de0a8600378208800de051a003783bf800de152e00378035800de122e003782a7800de14aa003781af800de0fca003781a0800de0bca003782e8800de14f600378259800de0a82003783cb800de0526003780d3800de0b1a00378038800de014a0037841a800de032e003780c3800de031e003780c8800de0326003780ce800de03460037819f800de0552003783a6800de00620037804b800de166a003782a3800de029e0037826e800de0c8e003781a3800de04ae0037835f800de0e7a00378202800de010e00378560800de0a6a003783c5800de0f0e003780208257a006300d10018c2e7c006300c30018c00dc00630031006fc004407550097803d8025e0046009781ba8025e06e60097800b8025e008e06aa803dc0dec00f7037d003dc0de400f70415003dc011c0ed5002b85b2800ae0ece002b8166800ae050e002b8153800ae107a002b8012800ae046a002b841a800ae0d16002b8253829ea004b0b790012c18cc004b04dd04da4002e0a76000b829e8002e0b8a000b83d68002e0a7e000b80358002e0ece000b84a28002e122e000b84a48002e14aa000b84a58002e06c2000b81af8002e00160025819a80096054e0025847580096004a002b8015801ee0366007b8208801ee0246007b804b801ee00f600df809d8037e034200df80b38037e01d600df82a08037e00e200df803b8037e068200df83f48037e0f2e00df806f806a6171e01a98073806a6085201a98218806a603b201a980ea806a610a6036e8075c2d9401d701670075c051c01d707670075c0d8401d7035f0075c002c01d703350075c23ac01d701230075c104401d701b30075c0d5401d702a70075c140401d7006b0075c251401d709170075c252401d7094b0075c14ec01d7053d0075c16d401d705e50075c04c401d700df0075c2e3c01d7031f0075c08c401d702250075c08d401d701d90075c077401d70a450075c27c401d70b8d0075c04e401d700870075c23e401d704130075c105c01d700eb01c9404e6069e01398590804e613620698804bc14f4012f05c5004bc1eb4012f07e5004bc16d4012f0595004bc1f1c012f0781004bc025c0a81007b85b2801ee0246007b80d9801ee054e007b81a7801ee0942007b829e801ee0b8a007b83d6801ee0fca007b82da801ee00f6013982a0804e60bca01398098804e6012e013983c0804e601aa0139840f804e60bce01398359804e60d5e013981a5804e6065201398029804e6121a01398342804e60f0e01398171804e605ce01398246804e601be01398507804e6164201398468804e60c160139823381c2201bf02a7006fc0a2401bf01df02f94025e16ca009781538025e167e009781128147200f70b65003dc06cc00f70355003dc0a9c00f70767003dc140400f7053d003dc153400f705b5003dc01ec012f0341004bc1fa4012f0795004bc1e04012f06f9004bc09fc012f0ab5004bc25f4012f031f004bc0894012f0235004bc077c012f01d9004bc0754012f00e7004bc1dec012f0a1b004bc0dbc012f0429004bc10c4012f037d004bc105c012f005305ad401ee16ca007b81ad801ee0246007b8208801ee0366007b8153801ee069e007b8250801ee0ece007b81b0801ee06be007b829e801ee0fca007b82e2801ee0b6a007b8038801ee0312007b80ce801ee0346007b803b801ee00f6009780a78025e0fda009784518025e012e00df83608037e081200df81a88037e0d2200df83428037e069600df81348037e04c600df83598037e0d6200df85658037e01aa00df804f8037e010600df802c8037e0f0200df83528037e0bc600df837c8037e0faa00df84e080e92012f0b65004bc14f4012f05b5004bc0cec012f0097006fc026c01bf06b3006fc112401bf00db006fc178c0ed900db806481e0200f70123003dc1d7c00f70653003dc0d4400f7009b003dc1a1400f7034b0359401de0ef20077854e801de02a206528015c2d94005705c50015c1eb40057053f0015c0a9c005704a10015c1d9c005703610015c0d7c005707e50015c16d4005705430015c258c005704e30015c126400570b870015c0734005705fd0015c00ac00ef034b003bc0b4400ef0269003bc0c7c00ef01df003bc076400ef01dd003bc075400ef0357003bc150400ef04e7003bc06a400ef07c7003bc144400ef0295003bc1dcc00ef0779003bc00ec00ef018d003bc068400ef080b003bc016400ef037b003bc0dcc00ef0389003bc0da400ef07e9003bc007c0f41003b836d800ee084206b88012c1d9c004b03610012c0d7c004b053b0012c14f4004b05c50012c1eb4004b053f0012c002c004b03350012c23ac004b02a70012c1284004b006b0012c2514004b09170012c2954004b07e50012c16d4004b005f0012c037c004b0025001dc1504007701a9001dc1f1c0077003b003bc150c00ef0963003bc126400ef01cd003bc17f400ef034b003bc09a400ef0357003bc1ab400ef04e7003bc068400ef0295003bc1b6c00ef06b9003bc10840ef1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaab004bc11ec012f0619004bc025c0277007b009dc008c158500eb83f2803ae0b8a00eb831a803ae16f200eb81a3803ae114600eb80a781afa01bf0b65006fc171401bf07ad006fc16d401bf05e5006fc150401bf033b006fc2bcc01bf0293006fc0d4401bf0779006fc05440dbd003785b2800de03ee003780fc800de03fa003780ff800de06520037829d800de0a7a003783b3800de14aa0037848b800de128a00378035800de0b6a003781b0800de129200378015800de149200378196800de0f02003782e2800de0fca003783d6800de051a00378068800de0bca003782a0800de0b1a003781a0800de1296003785ca800de0a86003780d3800de00e2003780d1800de033a003780c8800de030e) (ReplayFast.packedGroup 2 0x6a6072201a9820b806a60dea01a98043806a6006a039a809dc030c027706bd009dc0c5c02770315033c400660a76001983c0800660ece0019854b80066122e0019852a800661296001981af800660a7a001985c98006600620019806180066003206bc804bc1d9c012f05ed004bc124c012f))))
def a4 : List (Nat × Nat) := [(5,0x197c2000e106081f00e2041), (12,0x197c29c14c08803381820b0057027813807c03701b00bc05c0268128082011), (18,0x2000fb07903c41d80e407083401820b0), (21,0x2000fd07903c41c80e106a0334182041), (24,0x35885382200ce057027813808403701900bc054027813409404502080c0022004), (27,0xcbe10007e83c41c20dd06082c4140041), (29,0x5f810007f03d01b80ae03e), (59,0xd6217806b035010007f03c81a00a8049), (61,0x4b015c0ac054027812006b026810403c010), (75,0x4b82580f607403041600ae056029813c09c04b02400dc06b02d813c09a04101f00d8036010), (104,0x10007e83c81c20de068032418a0a0), (109,0x344853819c06e02f0140094046), (111,0xd6217808003f41c20df06c83501920bc04001e40a8038), (117,0x35885e02000f107603901c20d006082c010007f03c81d00c8038), (156,0x3a01900b805802b813009004201c4082031), (157,0x5382980ce06502a813408b03701b00bc05c028013c09a04a), (212,0x28013a05d02b813c09c04c02000fe06b02d810407c03801900c005601e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50f0013c00a4004f02c50013c0b3c004f09b50013c151c004f02b90013c2a84004f09f50013c0d34004f09c70013c27ac004f04d10013c1e04004f05410013c029c004f01a70013c1e54004f01510013c009c006304e70018c2a44006303510018c1b7c006309110018c10740063078f0018c2d54006300db0018c296c00630b9101b54009e08220027819d8009e04aa0027836f8009e0cfe002782028009e0812002781a88009e010e002783b98009e158e002785618009e141e0027803d8009e16020027859681e1200470b650011c0064004702350011c0894004707670011c14ec0047053d0011c16d4004709490011c2514004705c50011c1eb40047053f0011c002c004707f30011c00ac00470a490011c0d840047033d0011c008c004f03410013c037c004f00fd0013c1504004f09c705224008e16ca002383b38008e0a760023829e8008e0b6a002384a48008e128a002382e28008e0f5a0023829f8008e0016002383f98008e0056002385248008e14aa0023820d8008e0ef2002381498008e067a0023800c8008e046a002381128008e051a002383bf8008e122e002381b08008e0fca002380188008e09ce0023819f8008e01be002380528008e0046002781a68009e0b1a002785228150200470b650011c1d9c004703610011c0d7c004703630011c06740047018b0011c0774004701d90011c077c004702350011c0c7c00470a970011c01ac0047094b0011c14ec0047053d0011c1f84004700370011c04ec004700270011c152c004707910011c1e3c0047002304294009e033a002780c68009e0b0e0027805f8009e0d6a0027835b8009e004e009781f4816da006f0b65001bc1d9c006f0361001bc0d7c006f0363001bc0674006f018b001bc0754006f01dd001bc0764006f01df001bc08d4006f031f001bc2a5c006f053b001bc14f4006f07e3001bc1f84006f09cb001bc14c4006f0037004bc039c012f036f004bc152c012f03f7004bc105c012f06e9004bc294c012f05b7004bc02dc012f00db004bc0f940185003780ce800de0316003783b3800de152e003785c9800de006e0096806fc2d9401bf028d006fc14f401bf05b5006fc1e0401bf09d7006fc2b3401bf0219006fc28bc01bf027b006fc0b1401bf046d02be4025e0ece009781b08025e06be009781b18025e0f7e00c2801bc212c006f0a05001bc0fdc006f00050529400c616ca003183b3800c60a760031829e800c60b6a003184a4800c6128a003182e2800c60f5a0031829f800c60016003183f9800c6005600318524800c614aa0031820d800c60ef200318149800c6067a003180ce800c6030e0031800c800c603aa003180ec800c603be0031811a800c6044a00318118800c6051a003183bf800c6152e0031848b800c60a9e003184a5800c606be003183f2800c60bca003182f1800c6055e00318257800c6096200318259800c60a82003183c0800c60b1a00318052800c60052003181a5800c6058a00318167800c6136a003182a3800c60afe0031815c800c602de003183a8800c6154200318320800c613d600318268800c601be0031804b800c6035200318018800de00a20036804bc14ec012f077f004bc1e04012f00a5004bc1d44012f019d004bc066c012f0191004bc0634012f0767004bc2a5c012f0a49004bc2514012f0949004bc2954012f094b004bc0d84012f035f004bc14f4012f013b004bc06cc012f00b3004bc025c0e9901b38061806ce152601b3800b82d9a0277053b009dc1e0402770b93009dc003c018500df829d8037e0f0200df81008037e0bda00df80d98037e172600df80078030a006f01a9001bc015c07910029801282a0200330b65000cc14ec0033053d000cc1714003307ad000cc1d9c00330361000cc252c00330945000cc14fc0033000b000cc1fcc003305b5000cc25240033002b000cc292400330b95000cc150c00330411000cc0a34003304a1000cc01ac00330917000cc2954003307e5000cc0cb400330781000cc034400330341000cc1794003305d1000cc1504003301a7000cc163400330071000cc068c003300df000cc20d40033050f000cc0a84003302a9000cc1c6c00330037000cc1e5c003304af000cc12c4003300190014c0094005300eb0014c0d440cc9001985b2800660a76001983c0800660efe0019805280066067e001980ce800660336001980ca800660326001980c880066030e001980c680066032e001983b380066122e0019829e800660b8a001984a4800660fca001982c680066152e00198524800660f5a0019829f8006600d6001982a780066128a001984a58006606c2001981af800660fc2001982da8006606960019816280066059e0019817980066136a001982a3800660afe0019815c8006602de001983a880066154200198320800660e9a001981928006613d6001982688006606360019800c800a60052013b804b804ee0352013b82df804ee1466013b809d806ee037601cb81e18072e079201cb820a8072e00aa092680ddc1f94037705c500ddc011c037703c100ddc284c0377004f00ddc163c0f8501a981bd806a6008e037c804bc0c6c012f00a5004bc008c012f009700d4c0dd40353004701b94025e16ca009781928025e0b7e009785198025e03760097809d8025e012e01a981d9806a6076e01a9820a806a600aa0926804bc011c012f0017004bc21bc071d002983b3800a6152e002981b0800a6012e002982df800a6037600298546800a60dfe002980e5800a6039a00298249800a615560029827f800a60656002980d4800a6005202a7801180a9e077e02a7802380eea039b0b6500e6c1e24039b01b300e6c14d4039b002300e6c1ccc039b03b500e6c0ef4039b03b900e6c1524115501cb84c98072e039601cd80d9807360f2601cd801180736009e03b480e5c1d9c0397049300e5c2aac039704ff00e5c0cac039701cb00e6c27f4039b090f00e6c2c04039b06f503c24072e005201cb80118072e0f0a01cb8580827ea036703cd00d9c011c0795) (ReplayFast.packedGroup 3 0x7e50014c1714005307950014c163400e1002785b28009e0a7a002782e28009e0f5a002783f28009e0b6a002781a08009e0bca002782f18009e0a82002783c08009e034e002782c6801c200470b650011c0064004701d50011c0774004701d90011c077c004702350011c08c40047031f0011c14ec0047053d0011c1714004707ad0011c1d9c004703610011c252c004709450011c14fc0047000b0011c1fcc004705b50011c25240047002b0011c292400470b950011c150c004704110011c0a340047077f0011c2a5c004704a10011c01ac004709170011c153c00470a550011c1534004707e50011c062c004701970011c06440047019d0011c068c004700230013c1e5c004f077b0013c2ae4004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb848b8002e1292000b852a8002e1296000b81b08002e0b6a000b8005800660fe600198015800661492001985ca800660a860019800c8008e044a0023811a8008e004600318013800c600620097801b8025e0a82009784e382912006f01a70014400c6051a0031829e800c60b6a003183c0800c601be003184fa800c60542003181298139a0053) (ReplayFast.packedGroup 1 0x2e16ca000b829d8002e0a7a000b82e28002e0f5a000b829f8002e00d6000b83b38002e128a))))
def a5 : List (Nat × Nat) := [(5,0xcbe10007083040f8041), (19,0x1a242fc0e4070837c1a8079032015008203e), (20,0x1ac42fc0e406a02000fe079032015009e03e), (27,0x1ac42fc0e406a01fc0f206402a013c08203e), (212,0x5702b013c09003580ac03c010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e50018c245c006305950018c002c006307d30018c245400630a550018c1fdc006303630018c1044006301b50018c0d54006307ad0018c14fc006304a10018c01ac006309490018c153c006309450018c16d400630031004bc0184012f0947004bc020c012f04fd004bc0524012f014b004bc059c012f0a95004bc0c5c012f00ad004bc036c012f0097006fc26d401bf0547006fc0d1401bf012b006fc02fc01bf0653006fc1b3c01bf0425006fc03b40f5100bf81f2802fe0fc600bf83f0802fe01c600bf8081802fe0a0600bf835e802fe07d6056c804bc14f4012f07e5004bc1714012f04c5004bc025c114500ad83fb802b6014a00ad8056802fe149a06ce804bc2d94012f0767004bc0d7c012f04a1004bc06d4012f0411004bc0d84012f0363004bc14f4012f05c5004bc1f94012f0595004bc020c012f04fd004bc052c012f0167004bc0b8c012f0079004bc0524012f0033004bc00fc012f05b5004bc04c4012f00db004bc110c012f0951004bc1afc012f0103004bc0d44012f06bd004bc1994012f0315004bc1354012f05ab004bc2914012f021d00ed401e6069600798057801e60cca0079806d801e606a20079822181afa00c3053b0030c14f400c305c50030c1f9400c309170030c165400c309490030c153c00c3035f0030c053400c3011d0030c059400c309250030c1acc00c300db0030c04ac00c30b350030c151c00c304430030c0b8c00f1003185b2800c60822003180da800c60942003182da800c6063e00318112800c6128e00318522800c6029a003180b2800c60d660031809580b2a0027053b0009c14f4002705c50009c1f94002707670009c245c00270aa30009c16540027000b0009c1f4c002709150009c16d4002709490009c2514002707ad0009c14fc002701310009c2954002707f70009c06d4002704a10009c01ac0027054f0009c0d84002707830009c2924002701230009c00ac002704050009c0ff4002703510009c177c002703570009c0b8c002705470009c1cac002700130018c0c7c00630b6f0018c0534006301150018c1acc0063034b0018c112c006306850018c019c0063026f0018c1e1411ed001382e28004e0a9e001383f28004e0942001383b38004e06c2001383e98004e0fee001385518004e0b2a001380158004e06a2001382ef8004e05c6001382a38004e0a9a001381728004e0ef6001380558004e07fa001382038004e0812001382028004e0246001380728004e036a001382908004e0a5a001382958004e06aa001382da8004e0026003184f8800c605f2003182ad800c6047600318240800c608f200318241800c6092e003182a9800c6120e00318292800c60abe003182ae800c60a4e003182b0800c60ac600318294800c60ace0031812f8159200270b650009c17140027054f0009c1f94002704a10009c1d9c002703610009c1f4c002707f70009c2a8c002705950009c00ac002703510009c177c002702e30009c151c002703570009c0ff4002704050009c048c002700e50009c16d4002701310009c0d7c002703630009c06d40027054d0009c2914002707250009c004c006300310030c13f400c306b30030c020c00c3034b0030c112c00c30b6f0030c1a1400c301150030c09bc00c300670030c1e1411ed003183fb800c60296003180a6800c611fe00318367800c6062e0031819f800c60d3606848009c0874002704a10009c1d9c002703610009c1f4c002707f70009c171400270aa30009c1f94002705950009c00ac002703510009c177c002702e50009c1dec002700ab0009c0d5c002701230009c06d4002700130018c0d2c006302d10018c1acc00630b210018c0534006307590018c073c006309310018c00cc0351001381108004e043a001382508004e0ece001381b08004e0fa6001383fb8004e0b8a001383f28004e0b2a001380158004e06a2001382ef8004e06ae001382028004e01ca001381af8004e0116001381b18004e0822001380da8004e151e001383428004e0ef60013819f8004e0556001380558004e0d9e001385898004e022e0013808e8004e0e8e0013828d8004e105a0013847f8004e07de001381be8004e16ce00138009816da005701230015c0394005704110015c06d4005708710015c20c4005701670015c020c09f9002385b28008e0a760023829e8008e0ece0023852a8008e0016002383e98008e0fee002382088008e036a002382e28008e0f5a002382a08008e0a7e002382508008e128a002384a48008e06c2002382da8008e138e002385228008e043a002381128008e0046002b83c1800ae1492002b8069800ae059a002b8078800ae0c66002b801f800ae0072002b8019800ae0516002b8135800ae04ce002b84cc80dba00470b650011c14ec0047053d0011c1714004707ad0011c1504004707670011c25240047053f0011c2514004705b50011c271c00470a450011c085c004702250011c08840047021d0011c04c400470a550011c002c004707d30011c1fdc0047006b0011c245c0047054f0011c252c004703610011c0d7c004707e50011c0cc4004705010011c25cc004708eb0011c0b14004702cf0011c0334004709b50011c0ae400470aa10011c2ee4004702450011c0934004702510011c008c005704a50015c0b7c0057068d0015c279c005704610015c1c44005707190015c24dc0057048b05844008e16ca002382da8008e0b8a002383d68008e0a82002383928008e148a0023810b8008e1076002381128008e04420023810e8008e0262002382088008e0fa6002380da8008e06aa002382508008e0ece002381b08008e067a002381728008e149a002382fc8008e06a6002382698008e0cfe002385468008e00320023819f8008e054a002381798008e0d9e002385898008e09220023808b8008e02260023837d8008e0dfe002382028008e07fa0023831f8008e010e0023818c8008e158e00238030817b200330411000cc06d4003304a1000cc198c0033048f000cc0d44003307fd000cc2c4c0df5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5c50009c1eb40027053f0009c1504002701310009c29540027000b0009c1f4c002707f70009c0d840027035f0009c0d8c002704110009c06d4002703550009c1284002709170009c1f94002707e30009c1f84002700230009c2a8c002709150009c1654002700130018c0cc4006308eb0018c2a5c00630031005fc0d1c017f0125005fc047c017f0591005fc04ac017f00a7005fc025c017f014d005fc046c017f011d005fc0594017f094f005fc2a54017f00db005fc014c017f005f005fc0164017f03e5005fc1e1c017f0535005fc2734017f0531005fc037c017f05b7005fc0fac017f06bd005fc03b4017f0a4d005f4037e16ca00df82a58037e10c600df850b8037e08ea085c805fc2514017f053b005fc14f4017f0a55005fc1534017f033f005fc03b4017f077b005fc2ae4017f02e5005fc1094017f0663005fc0d4409e9009783b38025e06c2009781af8025e11d60097854b8025e0a760097829e8025e0b8a009783f28025e122e009782ca8025e0016009783e98025e122a0097852a8025e0fee009781b18025e0822009780da8025e0f5a0097829f8025e0942009784a28025e0a9a009784a38025e0106009783568025e0292009780a58025e02ce0097854a8025e01b60097805f8025e0d9e0097819f8025e01da009783bd8025e1572009781728025e084a009783318025e06a204f48018c1d9c006303610018c0d7c006303310018c23ac00630a970018c14ec0063053d0018c17140063) (ReplayFast.packedGroup 0 0x27053b0009c14f4002705b50009c1d9c002709490009c25140027))))
def a6 : List (Nat × Nat) := [(9,0xcbe10006f030416007e03e01e409e041), (12,0x10007e83e81c00dc06603041700b0056028013c09004201e40ec06102f01600a0041), (21,0x18207903a01c40dc06102f0140092041), (48,0x65f0e285842000ff07e833817808003c81c40d005e028013c09a038), (60,0x1a242f014e08003f41f40ce05e02000f206e03681a00ce05e028013408a038), (75,0xcbe16008003fc18207c03c81c40d80660278128090041), (86,0x1ac42c00f804001840a80500278134096045)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab85d3802ae0e1a00ab8048802ae083600ab819e802ae01da00ab83bc802ae0afe00ab8258802ae096600ab8333802ae0e7a00ab81ab802ae0e8e00ab818d802ae015600bf8187802fe136e00bf8340802fe0cf200bf818a802fe0d7a00bf8223802fe152a00bf81f28036a015700a70055c03340157053d0055c1fdc015707e30055c1f84015700990055c2a54015700db0055c0fbc0157056d02814026616ca0099805380266019a009983f2802660b8a009982c480266088e009983c3802660d7a0099829a8026607da00998577802660b6e0099851d802660b3e0862804bc1a14012f048f03474024616ca009182a6802460f2e009183bd8024614f60091825c817ea008f053d0023c16d4008f09c70023c1d9c008f03610023c0d7c008f03630023c1f94008f05c50023c26d4008f08a30023c0b14008f02e30023c011c0123043b0048c10e4012305fb0048c036c012304b90048c02940ef5007984e3801e6068e0079815c801e6008e09b4803ac07fc00eb0bb9003ac25cc00eb02b9003ac0b141369006185b280186036a006181aa801860942006182da8018600c200758252801d60ef200758548801d6067a0075825c801d6097e00758071801d6091e0075854d801d616960075818f801d6007e00758019801d60d1e036e8030c1d9c00c303610030c1e5c00c304b30030c03b400c304fb0030c25d400c3003f0030c00e400c300330030c0dbc00c3085501b24011e0822004782508011e0ece004781b08011e058a004781718011e12e6004783328011e0446004781a88011e0cce004781a981afa00470b650011c1d9c004709450011c14ec0047053d0011c16d40047050d0011c29540047000b0011c1f4c004707f70011c0d840047035f0011c0d8c004704110011c06d4004703550011c1714004707ad0011c14fc004704a10011c245c004709490011c252c004707e50011c1f8c004709150011c1654004700230023c0cc4008f05010023c23ac008f0a970023c011c00c30bb10030c253c00c3031f0030c00fc00c3003d0030c00e400c300330030c04f400c3014b0030c053400c301670030c272c00c30a950030c02b400c305310030c036c00c30061003ac01d400f30097003cc0d1400f30443003cc111400f30093003cc26d400f30b49003cc1afc00f3089b003cc1de400f302e3003cc0cec00f30351003cc128c00f304b1003cc12cc00f30a73003cc198c00f30a4f003cc194400f3058f003cc296c00f307710425401d6122e0075829d801d60a7a007582e2801d61292007582a7801d606be007583f2801d602560075859a801d60a8e00758171801e200c3053b0030c14f400c307670030c0d7c00c30a550030c002c00c307d30030c0d5400c301b50030c245400c303610030c23ac00c300ad0030c252400c307e50030c171400c3011f0030c164400c3012b004b4011e0ece004781b08011e06be004780118011e0662004784758011e152e0047829d8011e0a7a004782e28011e0fca0047848b8011e0b2a004780058011e0fa60047848a8011e14aa004783fb8011e06c6004782088011e036a004783d68011e0a7e004782508011e128a004784a48011e0b6a004780418011e128e004780a68011e02360047808e8011e02ca004780308011e124a0047854a8011e01b60047808f8011e026e004780188011e157200478212801d2006303e50018c1f8c006307e10018c106c006300ed0018c140c006306bd0018c0fac0ad9002385b28008e0a760023829e8008e0b8a002383f28008e0ece0023848b8008e0b2a002380058008e0fa60023848a8008e128a002382da8008e0a1a0023852a8008e0fee002381b08008e06be002381b18008e036a002383d68008e0a7e002382508008e00d6002384a48008e0a9e002384a58008e0f06002385248008e0246002380158008e080a002382038008e07fa002381a88008e0e56002382ef8008e1522002381ab8008e05f6002381718008e05ee002383cb8008e0a8e002380558008e004600318194800c60106003185b7800c6029a0031808a800c6023a00318359800c611fe003181a5800c608960031818b800c60d0a00318033800c604de003183c2800c60a6e0031847b800c6145600318284800c6106607f08011c2d94004705df0011c0d5c004701230011c03940047053d0011c1714004707e50011c1654004707f70011c1044004701b50011c073c004704fd0011c0c7c0047003f0011c00cc0047013d0011c05140047014b0011c0534004708ff0011c036c004706cf0011c0c5c004700990011c0cfc0047042b0011c1b1c004706850011c0194004702690011c09c40047037f0011c274c078d001385b28004e0a760013829e8004e0ece0013852a8004e0016001383e98004e0fee001381b08004e06be001381b18004e0822001380da8004e0b8a001383d68004e0a820013829f8004e0942001380358004e122e001384a48004e0a9e001384a28004e0a9a001382da8004e0026002381948008e0446002385228008e069a002384e38008e15460023848a8008e004600318198800c6011600318072800c6024600318015800c6039e00318524800c609fa00318202800c607fa003181a8800c6007e0031801e800c6007200318019800c6028a003180a5800c6029a003180b3800c60e56003182ef800c611fe00318367800c60596003181ab800c605ca0031819f800c60ef600318342800c60d2200318055800c60856003181a5800c604e20031806d800c600ca003183ac800c6146200318048800c60f0a003181f8800c60a6e003185da800c6008e05568011c2d940047053b0011c14f40047000b0011c1f4c004707670011c1714004705b50011c2524004707ad0011c14fc004709450011c2914004709c70011c2a8c004709150011c0d34004704110011c06d4004703550011c1284004709170011c153c00470a550011c0d840047035f0011c1f94004708eb0011c253c0047014d0011c059c004700ad0011c0b2c004704370011c04ac012d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b10078c0c5401e3067b0078c199c01e303570078c1d1c01e3031b0078c0fb401e300df0078c0c3c01e301e50078c16dc01e3056d0078c140c01e300c70078c2a6401e3007b0078c001c142500df85b28037e136e00df8340819e2017f04a1005fc0854174d00ab85b2802ae0a7a00ab82e2802ae0a9e00ab83f2802ae0a9a00ab80da802ae0fee00ab8066802ae0b6a00ab8286802ae0ece00ab81b0802ae138e00ab803a802ae00c200ab808e802ae02ca00ab8023802ae098a00ab82a3802ae014e00ab81a2802ae00f200ab808d802ae022e00ab854b802ae0a0200ab81af802ae06c600ab8250802ae12e600ab8323802ae065200ab811a802ae044600ab80fb802ae03f200ab8126802ae04a2) (ReplayFast.packedGroup 2 0x1e30b650078c029c01e303450078c131401e3011d0078c046c01e301110078c033401e307670078c2a5c01e305b50078c271c01e3050d0078c1fdc01e303610078c0d7c01e303630078c1f8c01e307e10078c106c01e3033d0078c03b401e307790078c15fc01e306bd0078c12bc01e3))))
def a7 : List (Nat × Nat) := [(9,0x65f080037818207e03e01e409e041), (17,0xcbe10007f837c18207c03c81c409e041), (24,0x6b10a601b00cc06102d814009a04a024011c01e004), (35,0x6db34485e029c10007f83f41e20e6072037c1920c104001e40c805e028013c09a041), (48,0x6b10b004001fa0df06a032418209e04801e40c205e02a014009a041), (58,0x2000fd07903c41dc0e40648314182091), (60,0x17808003fc1fa0f207883a41c80c906082000f2041), (72,0x35884001fa0ec06f83500b4054), (75,0x8003f41d80dc05e028013a09a), (76,0x35885302800e406702b815809e04c02400f206f03581900c205c027813408203e018006c00c004), (85,0x68908003fc1fa0f107603901be0d4064830410807903201840a804f026812008203e), (95,0x38a10007f83f41e40ee06f83501820bb), (111,0x19c0ca05702a813c09a048023010c084), (120,0x1ac42c210007f83c41d00e7072037c1a80cc06082f815c0ac055024010806c03581840b60540278134090041)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b50053c0d7c014f07e50053c1714014f0a0f0053c17b4014f00790053c0244014f07850053c0e2c014f03850053c1f6c014f05d30053c049416610091820982bc200f3003d003cc00cc06c9004782088011e036a004781aa8011e0b8a004783d68011e0a82004783f28011e0b6a004784da8011e1146004781718011e023e004782fc8011e09de004781a98011e0e0e004780a38011e02ce004783298011e0d7e0047825b8011e01d2004782028011e0c7e0047851d8011e007e0047801980d9200330b65000cc16d4003305c5000cc1eb400330541000cc142c003309c3000cc28bc003300190023c008c008f09b50023c0b8c008f04d90023c17e4008f027b0023c08f40e0d002385b28008e098a0023811f8008e04f6002382368008e136e002382be8008e08ae0023822e8008e0946002381728008e0976002383208008e0cc60023832f8008e091e0656800cc16d4003305c5000cc1eb400330541000cc270c00330249000cc09ec0033046d000cc13640033057d000cc26d4003302e5000cc13240bf10013829d8004e0a7a001382da8004e1292001384e18004e128a001384a58004e06c2001382e18004e13ea001384bc8004e0d4e001381628004e14920013815c826d2000f0b650003c14ec000f053d0003c1714000f07ad0003c1504000f000b0003c1f4c000f053f0003c01ac000f07670003c2514000f09490003c2954000f05b50003c004c000f050d0003c008c000f07f30003c271c000f0007000cc0cc400330a49000cc0b3400330091000cc106c00330779000cc129c003304b3000cc0064008f01ff0023c0a2c0c65001980698006601ca001983fb80066036a001982e2800660f5a0019800c8011e1262004785b78011e16960047818f8011e007a004780198011e06ca004781b78011e08e609ac800cc0b34003300e5000cc1044003301b5000cc128400330767000cc0d8400330117000cc041c00330165000cc003400330329000cc08bc00330235000cc07dc003301fd000cc2464003300190023c191c008f03470023c1b04008f04050023c0d44008f0a3b0023c262c008f003f0023c00cc06dd00198166800660942001981358006604ce0019849780066131e001984cc80066091e001983c58006606e2001981d9800660bde00198560800660ff608448006c0b34001b06490006c18cc001b03470006c24bc001b035103604001e16ca0007829d8001e0a7a000782da8001e0ece000784a28001e0b8a000783d68001e0a7e000784a48001e0046000783f98001e138e0007805f8001e0a1a0007852a8001e0016000783e98001e0fee000782088001e036a000781aa8001e0942000780358001e122e000782a78001e0a9a000784a58001e06c2000781af8001e0fca000783c18001e11d6000780668001e00ea000780308001e023a000780b28001e00f2000780238001e098a000782a38001e014e000780558001e0696000781678001e0032000780fb8001e0436000785508001e048a00078003800360f2e000d8526800361522000d85b88003606a2000d81a981b7a000f0b650003c086c000f03270003c0d14000f011d0003c046c000f01130003c041c000f010d0003c0334000f07670003c2a5c000f05b50003c271c000f050d0003c1fdc000f03610003c0d7c000f03630003c106c000f00ed0003c1de4000f06bd0003c12c4000f06670003c19ec000f03570003c0c8c000f01e90003c079c000f01e10003c1d1c000f03ed0003c0034000f00c70003c0264000f03e90003c0f7c000f00fd0003c04dc000f00070078c03c40781013782f6804de10f6037e807ec00cc0d6d00f1801f803c600b606a8804cc1f8c013307e1004cc15b40a05000d83b380036152e000d81b08003606be000d81b1800361532000d8006802660a46009985da80266000e0a128006c0034013303e1004cc17b40133087b01bf4006616ca0019829d800660a7a001982e2800660f5a0019829f800660046001983f9800660ece001984a58006614aa001984a480066122e001984a28006600d600198005800660fa6001983c18006606c2001981af8006611d60019805580066059e001981a5800660a9e001983f2800660a9a001980da800660fee00198066800660b6a0019828680066138e0019803a8006600c20019808e8006602ca0019802380066098a001982a380066014e001981a28006600f20019808d80066022e0019854b800660a020019805f8006606c6001983868006601e200198111800660442001981128006605fa0019817d80066042e0019855080066048a001981268006604a20019833d8006600320099820d80266067a00998076802660ef2009982bf802660d7a0099825980266062a0099831f8026601fa009980638026601b60099818b8026607d6009982c480266089a009983a38026606360099806f802660cf2009981878026603ca009982a28026601320137856382d9a01fb00cd007ec046c01fb00a7007ec03b401fb06bd007ec0c5401fb041b007ec047401fb07f7007ec1f8c01fb07e1007ec00c401fb0a95007ec113401fb0747007ec0c6c01fb03ed007ec037c01fb030f007ec15b40a05001985b2800660ece001981b08006604a200198126800660a760019829e8006614aa001984a2800660b8a001983d6800660a7e00198005800660fa6001983fb80066019a0019803080066023a00198083800660a02001981af8006606c6001981aa800660942001982a680066122e001984a4800661296001983f2800660b6a001983cb800660ef60019855c80066149a001985488006609720019825f80066003200fd8246803f6091e00fd8212803f602a600fd849b803f60d1e00fd8316803f6018e00fd806d803f60bda00fd8589803f60b1200fd8007803f6158e0ba08078c2d9401e304c50078c16d401e307670078c271c01e300bf0078c1c3401e301650078c104401e301b50078c0d5401e304a10078c03c401fb0797007ec293401fb0a91007ec2dc401fb0351007ec0d4c0dbd) (ReplayFast.packedGroup 3 0x19810e80066043600198285800661386001981aa800660fa6001982508006606c2001981a5800660032004781278011e048a004781268011e04a2004780f78011e008e00918262802460c060091849a80246012200a782fc8029e0cf600a781728029e0e2200a782528029e08c2068c8048c0854012302170048c0894012302210048c088c0123021d0048c086c012307670048c0d4c012302df0048c1de4012300910053c18fc014f062d0053c1804014f0ae70053c122c014f04550053c16e4168d0091807180246036a0091805380246007e0091805580246024a0091805f80246082600918048803c6149600f1807d80f12017f03c7005fc0e8c017f00fb005fc16b407b100ab847c813ba014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2382858008e1386002383f28008e0bf2002381718008e136a002384f38008e008e002381268008e00460a2e8023c1904008f068d0023c1184008f07190023c1c44008f062d0023c122c126d001985b2800660b8a001983d6800660a82001982da8006615d6001983b3800660a020019855180066167e0019810b80066044a00198110800660446) (ReplayFast.packedGroup 0 0x2385b28008e047a002382da8008e0b8a002383d68008e0a82))))
def a8 : List (Nat × Nat) := [(3,0x32f840018207e03e01e409e041), (6,0x17808003f41e20ee06683141780b004001e40b0038), (9,0x65f0e284001fe0fd078833c1820b0), (12,0x35884001fa0f007683901c00d4067832418208403f01e40c8054028013808203e), (17,0xe5a6b108003f41f00f607403901c00d706a033c1980c906282f01700b605802b814009e04402100fc04e), (35,0x7b03a01bc0d806b832418c0c505c02d81600ae053828013c088), (60,0x2781300900308104042010), (76,0x35881980ac048023802800c004), (126,0x8f01840bc04101f007c02c00e), (155,0x26c0ba05b0278120041013007802c010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9181298024604ae009184da8024611460091816280246029e009184b98024609e20091811780246046a009180fb8024606ae009183c3802460cca009182fd802460a6a009182478024606a20091819f802460c5a0091835f8024612c2009180b28024614a20091827d8024601d20091806c821320003053b0000c14f4000307670000c29540003000b0000c1f4c000300070000c1e9c000301ab0000c1714000307ad0000c14fc000304a10000c01ac000309170000c25240003054f0000c25140003094b0000c0d840003035f0000c1f94000303350000c1404000308eb0000c004c000305430000c1044000300370000c01c4000300e50000c1e040003034d0000c23f4000307c70000c28dc000307f30000c0ca40003022f0000c088c000301f70000c07fc000301fd0000c07e4000305c30000c1bac000303470000c184c000304c50000c132c000304c90000c1334000305470000c113400030ac50000c13c4000301510000c1de4000300910000c11fc000303510000c0814000306c10000c0f54000303db0000c17b4000301590000c0004014f03f9040c402460f0e0091829a8024601ca009182088024606c2009181af802460dca009184c580246067e009181308024614be0091813d8024603820091825980246148e00918100802460b46009181ea802460bda0091800082992002704a10009c1f94002705c50009c138c002705df0009c0d5c002704f10009c1ae4002703530009c1f1c0027043f0009c2ac4002707f30009c0adc11450007829d8001e0a7a000782e28001e0f5a0007829f8001e0ece000781b08001e000e001382a18004e00260091800c802461492009181348024604ce0962800cc093c0033024d038e4004e16ca0013829d8004e0a7a001383b38004e14aa001380058004e0fa6001382e28004e0f5a001382a08004e000e001382a18004e1656001383fb8004e06c2001381af8004e06c60013829f8004e173a0013810a8004e042e001381128004e04460013810e8004e0b6a001384a48004e128a0013824c8004e09420013857a8004e0262001382718004e122e001383f28004e0026001983bf8006614920019806680066175a001983fa8006615a20019857e800660f460019816b8006605ea00198551800660ef2001982fe800660cca001980db800660b2a0019819f8006606960019800c80246012200a783678029e0dde00a7819d8029e007200a780198029e148e00a7839d8029e075e00a781d48029e075600a781d68029e102a078a8048c1714012307e50048c16540123014d0048c0474012306b30048c2a54012303470048c0c5c012308d9038e40066036e00198066800661642001985898006609d6001980a6813ea00270b650009c14ec0027053d0009c1d9c00270a550009c002c002707d30009c1714002707ad0009c1504002700070009c150c00270b2b0009c1fdc0027053f0009c2e74002702250009c088c0027021d0009c16d4002709490009c2514002704990009c128400270af50009c04c4002704e30009c245c0027094b0009c0d840027035f0009c1f94002703350009c1404002705df0009c2b8c00270b190009c23ac002702f50009c2d7c002709ef0009c2a8c002700d30009c07440027099f0009c06dc002705950009c0cec00270013000cc0d2c00330271000cc1acc003305a7000cc053400330b6f000cc00fc00f1001385b28004e036e001383b38004e06c2001381af8004e0a86001385958004e06c60013829f8004e12c60013856a8004e067e0013834c8004e0d9e001380a681aba000f0b650003c14ec000f053d0003c1714000f07ad0003c1504000f000b0003c1f4c000f053f0003c01ac000f07670003c2514000f0a550003c1534000f09170003c2524000f094b0003c0d84000f05b50003c001c002707810009c2cfc002709c30009c142c0027021d0009c088c002702210009c0894002702150009c004c00330aa3000cc2454003300190048c1e0c01230a490048c029c012304a50048c1dec012300230048c16c4012309d10048c02ac0123027b0048c098c012302650048c0984012100ab83b3802ae06c200ab8134802ae04d600ab813380242014f0b650053c0a8c014f02e50053c0964014f066b0053c17ec014f0269058b4024601ca0091820880246036a0091825080246133200918342802461626009181a8802461666009180b2821c2004705b50011c1714004707ad0011c1504004709c30011c090c004704b50011c26d4004702e302fc4006616ca001982e2800661546001982da800660f5a001982a080066167e001981108006604460019810e800660a16001984e1800660ece001981b08006615d60019800c8008e01220023811e8008e004600a781288029e145e00a7813d8029e08ae00a78236826da00470b650011c08f4004704a30011c1d9c004705010011c171400470aa30011c16d4004707ad0011c150400470b3f0011c0884004702230011c142c004709c30011c0d54004704a10011c0d84004700230053c093c014f0a2f0053c09ec014f046d0053c26dc014f057d0053c117c014f04c50053c298c014f06150053c12340c35009185b2802460822009183e980246036a009182e2802460f5a009182a0802460942009182da80246094a009183bc8024605ca009185478024601c6009182fd802460bf2009181a880246067e009181528024606a60091827a802461626009180b281b2a00470b650011c1714004707ad0011c1504004705b50011c2bac00470b3f0011c086c004701ef0011c1d9c004705010011c0854004702170011c0894004702210011c088c0047021d0011c1044004707d30011c06d4004703550011c12840047054f0011c0d84004707e50011c008c012303530048c0b7c012302f50048c12ac012304b70048c228c012306650048c18fc0123011f0048c0d44012308bb0048c1afc012301670048c05640123015d0048c13f40123059b0048c1104012309b30048c1e4c012305590048c256c0f09) (ReplayFast.packedGroup 3 0x91801b8024600e2009183c080246069a0091847e802460f8e009183f9802460b860091803a80246012200ab84fa802ae0c8e00ab8117802ae046a00ab8111802ae03ee00ab80fe802ae058a00ab84da802ae0a8e00ab811f802ae089a00ab8562802ae09e200ab81a9802ae02a200ab8398802ae0ef200ab8055803c608fa00f1823f803c6017e00f18579803c6096600f18320803c60bde00f1822d81842017f04a3005fc1f54017f0275005fc11b40af900ab8053802ae0c8200ab8253802ae095a00ab813a802ae08be07688053c116c014f06110053c1c44014f01c703b4402460b6a009183b38024606c20091803a802460822009180d5802460942009183f2802460b8a009181a3802460572))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x54f0000c25140003094b0000c1f94000300010048c2924012300910055c150c015704e30055c1264015706930055c0d4c015704f10055c1aec015703570055c1134015707c70055c1994015705470055c0b140fe5009185b2802460efe0091829e802460f4e009180d5802460942009182e2802460a9e009183b38024606c2009183f2802460b6a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x53b0000c14f4000307670000c29540003000b0000c1f4c000300070000c1e9c000301ab0000c1714000307ad0000c14fc000304a10000c01ac000309170000c25240003) (ReplayFast.packedGroup 0 0x3))))))
def a9 : List (Nat × Nat) := [(0,0xcbe17e08003040f8041), (3,0xcbe10006081f80f8041), (9,0xd6217e08003f41f20e4066831418208003f81900bc03e), (12,0x1fa0f9068832418a0c1), (17,0x6b108003f41c80de06b833c18e07e), (83,0x35c17c0b805902b81500a70480224108036), (95,0x1dc0ea07383781ae0d0067833018c04e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61834b801860e360061805f826d2008b000b0022c1d9c008b09450022c024c008b05010022c14ec008b053d0022c1f4c008b0a550022c02ac008b0a4d0022c0cf4008b06510022c0c74008b05c50022c1eb4008b05430022c038c008b07790022c0cfc008b03610022c0d7c008b03310022c23ac008b0a970022c16d4008b09490022c14fc008b00310022c01d4008b00010022c068c008b019f0022c0674008b01930022c063c008b00070022c1e9c008b01ab0022c1284008b006b0022c245c008b054f0022c252c008b07e50022c13ec008b003f0022c00cc008b00830022c283c008b00b90022c2cd4008b05470022c053c008b02c50022c298c008b09730022c1994008b02230022c07f4008b03570022c0184008b07810022c1634008b0a950022c0294008b074d0022c07e4008b07e30022c1f84008b04350022c0324008b03ef0022c0254008b04450022c15ac008b0bb50022c257c008b04f70022c1c7c008b004503ba4018616ca006182da801860ece006181b08018600ea006181af8018606c6006182e180186047a0061813d8018613c60060805cc2d940173053d005cc1de401730767005cc2a5c017305b5005cc0d8401730075005cc140401730331005cc067c0173019d005cc1e9c0173035f005cc1f94017305c5005cc10dc01730349005cc05bc017300a9005cc228c0173074d005cc0904017300b3005cc0d8c017305c3005cc02fc017304f90030402ce0a7a00b383f2802ce0b8a00b383c0802ce0b1a00b3854a802ce019200b381f7802ce07ca00988049c1d9c012703610049c0d7c012703310049c23ac0127053b0049c14f4012705b50049c2524012705c50049c1eb40127053f0049c00c4012700750049c02ac012705430049c0004012701a30049c067c0127019d0049c066c012701910049c065c01270a550049c002c012707d30049c001c012707a70049c06ac0127035b0049c12840127006b0049c245c0127054f0049c25140127094b0049c1f94012705390049c198c012705cb0049c29c4012706850049c0d5c012709b50049c151c0127034b0049c0ae4012700930059c02cc017300e9005cc038c01730a4d005cc1de40173033d005cc02a401730703005cc1d340173031b005cc02e4017704fb005dc1af40177031f005dc00fc01770039005dc00cc01770315005dc1f5c017705b3005dc1ddc0177036f005dc125c017701c5005dc26ac01770213005dc188c017701f7005dc29e401770317005dc002401770781005dc2424018500b98074802e6082200b9819b802e6020a00b9806c802e6154200b98194802e6123200b9851d802e6082a00b981b9802e60a3e03688059c2d940167053d0059c16d4016706cd0059c1b3c0167003f0059c00cc016703370059c033401670aa10059c1e04016701f70059c07f40167007b0059c13e4016709e105174024e0a760093829e8024e0b8a009383d68024e0a86009382088024e0ece0093852a8024e0f4e009380d58024e128a009382a68024e06be009380598024e01ea0093805d8024e01da009383bd8024e1572009385268024e1536009382618024e02a20093801f8024e007a009380418024e00fa0093836f8024e080e009383618024e06e60093828f80da20063053b0018c14f4006305c50018c1eb4006300ab0018c150c006304110018c0d3c006300010018c068c0063019f0018c06740063018f0018c1d9c00630a550018c002c006307d30018c001c006307a70018c06ac0063053f0018c1284006309170018c25240063054f0018c0d840063035f0018c1f94006307e30018c1f84006305b50018c0d34006309d70018c1e040063011b0018c0cc4006308eb0018c2a5c006300cd0018c02b400630a950018c0324006303e50018c00c40127033f0049c02e4012700ed0049c198c01270a710049c2ae401270a4d0049c2a6c012703570049c151c012701510049c215c012700930098c00fc0263003d0098c00cc026300830098c1d44026306df0098c0fc4026304070098c15d4026305690098c2ed4026304ed0098c162c0263004d0362400c60b8a003183d6800c60a86003180cf800c60336003183f2800c60d9e00318071800c6149a00318098800c60cca003181a5800c6058a00318018804ee086e05468098c0f94026305b50098c0d5c026304dd0098c1d34026309b50098c0fbc02630345004c4046e0f06011b85248046e01ca011b80698046e0dca011b819f81b3a015700010055c067c0157018f0055c14ec0157053d0055c1d9c01570a550055c002c015707d30055c001c015707a70055c06ac015705c50055c1eb40157053f0055c1284015709170055c2524015703610055c0d7c015705b50055c02ac02370783008dc29240237092f008dc0b34023705df008dc1b940237098b008dc0cfc023705a3008dc00fc02370039008dc020402370083008dc03c4023704dd008dc2acc023709f70558403c60fca00f182e2803c60b6a00f183b2803c616ae00f1839c803c60c8e00f180fb803c603fe00f181a3803c6056e00f181ba803c606e200f181b9803c6114600f18020803c607f206c88055c2d94015704990055c00040157019f0055c14ec0157053d0055c1d9c01570a550055c002c015707d30055c001c015707a70055c06ac015705c50055c1eb40157053f0055c1284015709450055c25240157094b0055c0d840157035f0055c16d4015703310055c140401570b430055c2eb4015700190055c0af4015706930055c23ac015700750055c246c0157071d0055c2a84015707370055c2e2c015702c50055c0cec015702470055c0a5c015702350055c088c015701fd0055c2a34015709b50055c1294015702db0055c0244015700ab0078c198c01e302eb0078c130c01e3083b0078c124401e306ff0078c16cc01e306050078c115401e304630078c266c01e3027d0078c1e0401e300cd0078c1b4401e3003f003c402ae067e00ab8152802ae0d9e00ab8366802ae019a00ab813d82c2a012304bb0048c13040cc5) (ReplayFast.packedGroup 3 0xa5853c81dda012b0877004ac1b0c06f5006184fa801860c660061815c80186058a09b48022c024c008b07670022c0d84008b035f0022c0cc4008b08eb0022c1404008b00310022c14ec008b053d0022c1714008b07ad0022c02ac008b05430022c0004008b01970022c002c008b07d30022c14fc008b006b0022c2514008b09490022c2954008b094b0022c16d4008b00e90022c038c008b0a4d0022c1de4008b033d0022c1944008b00450030c0cdc00c301050030c033400c300d90030c1e0400c30061004ac27d4012b0633004ac0ae4012b02c504da40186047a006183b38018606c20061803a801860a02006181948018603f20061851d8018608260061820a8018606d2006181c48018610aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4584a4801161296004581b08011606be004582da8011606620045803a8011611d60045804980116067e00458022802960d9a00a5836780296063e00a5801f80296007a00a5801c80296006600a580418029600fa00a5819b80296019a00a5805a80296016e00a583eb802960f0200a5803080296044600a580fe8029603f200a5804a8029613ca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x45800080116033e004580c8801160a760045829e801160ece0045852a801160016004583e980116000e004583d3801160356004582e2801160f5a0045829f80116128a) (ReplayFast.packedGroup 0 0x4585b2801160062))))))
def a10 : List (Nat × Nat) := [(24,0x32f84001e80f107783040f8041), (34,0x32f84001e80f106483040f8041), (48,0x10007e83c81e20ee07203501a00cf0648314160084), (72,0x2000fd07a036c1960bc), (74,0x4b01580a804f02400d803c018007802000c), (85,0x32f84001f20f407883040f8041), (89,0x34485381c80ce03f81980c805e02b01500a004d0250120036004), (92,0x1a242fe10007e83c41dc0e406a032418208403f81e40d606403081700b605602a014009a041), (120,0x6b109404001f20f107703b01c80d0066830413806401c00c0038010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f0006c1d9c001b03610006c16d4001b09d70006c170c001b0aa90006c0964001b07390006c03c4001b07650006c19d4001b02230006c07fc001b09e30006c0c540129000b85b28002e0a76000b829e8002e0ece000b80008002e0362000b80d08002e000e000b83f98002e14aa000b83d38002e033e000b80c78002e0932000b820c8002e128a000b82a68002e122e000b84a48002e1296000b81b08002e06be000b82da8002e0696000b80058003611d6000d83bf80036118e000d801f80036007a000d801c800360066000d804080036001a00a1836780286067e00a18077802860ef600a180498028606c600a184eb802860b8600a185548028601e200a181118028603fe00a184f180286141600a181b280286097e097a8049c2ae40127035f0049c0d84012708eb0049c022c0127019d0049c245c01270a550049c14ec0127053d0049c1f8c012707e10049c1e04012708ff0049c0234012700db0049c1124012703f30049c195401270b350049c15bc012701550049c0f840e95000d85b2800360a7a000d83b38003606be000d80d880036033e000d8463800360066000d801c80036007a000d801f80036063e000d83d380036034a000d80ce80036031e000d824c800360832000d819d800360206000d8070800360142000d83bc800360f52000d80b5800360dae000d81a880036112e000d84d4800360152000d83c58003603fe000d8145800361552000d83c08003611fe000d818b800360c76000d84ee80036037e08448005c0d2c0017053b0005c14f400170a550005c1e9c001701a50005c067c0017019d0005c2514001709490005c252c001703610005c0d7c001705b50005c0cd4001700f30005c02bc00170b450005c1b3c0017033b0005c18bc001703510005c1b5c0017016b0005c2ae40017041d0005c036c001709d70005c170c0c8d0007848b8001e06c2000781af8001e0a760007829e8001e0fca000782e28001e0f92000783e38001e11d60007809781ab2000307670000c245c000309490000c29540003053b0000c14f4000305c50000c1eb4000307e50000c16d40003053f0000c002c000307d30000c001c000301ab0000c1e9c000300010006c067c001b01a10006c003401270aa30049c2454012707c70049c01f4012705430049c024c015700830055c1abc015706ad0055c0d1c0157034b0055c1c74015709630055c0cec0157033f03674024e09320093827d8024e0da20093819f8024e06760093857b8024e133e0093838e8024e099209b4803ec1d9c00fb0915003ec295400fb0361003ec0d7c00fb053b003ec14f400fb0075003ec020c00fb04f3003ec251c00fb00e50475401d6122a007584a4801d606c2007581af801d60a760075829e801d60fca007582e2801d609fa00758356801d60246007582c8801d6025608ea8018c0174132d000d85b2800360002000d80d180036033e000d80c880036031e000d80cb800360a76000d829e800360ece000d852a800360016000d83e980036000e000d83d3800360356000d82e2800360f5a000d829f8003600d6000d84a280036122e000d84a4800361296000d81b08003606be000d82da80036001a00318246800c6090a00318247800c608fe003181a8800c609c6003182a1800c6082200318018801d6066200758475801d601260075819b801d6019a0075806c801d6016a0075805e801d6016e007583c0801d613ae00758030801d600ea007d8194801f6046a007d8111801f603ee007d80fe801f603f2007d848c801f6014a007d8055801f60066007d803e802e6012a00b98493802e613ca03728055c1044015709190055c1d9c0157035f0055c1f94015705c50055c1b3401570a3b0055c26440157033b0055c03a4015700e30055c100c015703730055c0da4015703870055c1de40157096d0055c1804015701b90055c2974015708f30055c228c0157071103984029616ca00a58507802960f1600a581b8802960eea00a584f180296082a00a584278029600660a3a8049c14f4012705c50049c1eb4012705430049c1044012701a30049c067c012707a70049c06ac0127054f0049c1d9c012703610049c1f94012700450049c0cec012700e90049c038c01270a4d0049c1de4012700ed0049c13ec012700390049c00cc012700930052c1afc014b03470052c0294015705470055c1724015702c50055c02ac017300b3005cc00fc015100b380ff802ce052206348055c07f401570937031a402a606e200a981b3802a606f200a980e28160a014b00ed0052c1d9c014b0a970052c0cc4014b019d0052c14f4014b07a70052c16d4014b04370052c05bc014b00a90052c02e4014b074d0052c275c0165009380768024e0ece0093854b8024e0662009380ce8024e0a7a009383d38024e0b6a009384138024e029e009383f68024e01520093805c8024e0e9a009384eb802ca008b07a70022c1b7c008b06cf0022c0544008b00ed03d4400c608220031829d800c60a7a003183b3800c614aa003183d3800c60356003181ad800c6128a0031848b800c61292003181af800c60fca003182e2800c60f0600318524800c6126200318072800c60ebe00318439800c60d82003181a9800c6029e003180a8800c6068e0031804e800c6024e0031854f800c61146003183bc800c6120600318367800c60da2003181a4800c60946003182f6800c6067e0031801e800c60bd600318381800c6041e00318101800c60ec2003180e380d9a001b00010006c068c001b019f0006c063c001b01970006c14ec001b053d0006c1d9c001b0a550006c002c001b07d30006c001c001b07a70006c06ac001b05c50006c1eb4001b053f0006c1284001b006b0006c0d84001b035f0006c02ac001b05430006c1044001b00310006c0114001b07830006c2924001b09310006c0394001b092f0006c0b34001b06e50006c262c001b07650006c0034012705c70049c0cfc012703290049c07fc012706cf0049c2464012703730049c0dc40127009f0049c0fe41031) (ReplayFast.packedGroup 3 0x437005dc05a401770451005dc228c017707dd005dc208401770351005dc19cc01770695005cc1d9c01730361005cc08a4017301f9005cc0da401730373005cc2cdc06f500af81f9802be157200af81af802be06c200af8475802be011600af829d802be0a7a00af83f1802be0fc200af859a802be0caa00af80aa802be0ade00af81f081d2a014306750050c18d4014301ff0050402ae07e600ab83f1802ae0fc200ab82da802ae068e00ab84fb802ae0dc200ab81a4802ae07ba00ab82b781952014303150050c1d9c014303610050c08a4014301fd0050c07e4014300950050c0284015703710055c234c06e500a185b280286037a00a1859b802860a8a00a183c78152a001b0b650006c0644001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d0006c00fc001b008b0006c0cc4001b077f0006c002c001b01a10006c001c001b07f30006c0694001b019d0006c0664001b01910006c1264001b04190006c245c001b09490006c252c001b07e50006c1f84001b05c50006c0034014307810050c23fc0143008d0050c036c014303330050c0fcc014300ab0050c02840177028b005dc02bc0177) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b10006c067c001b06cf0006c03bc001b0ab90006c2514001b054d0006c1dec001b033f0006c0d7c001b03610006c23ac001b08c70006c0204001b00330006c00e4001b) (ReplayFast.packedGroup 0 0x1b07670006c0004001b053b0006c14f4001b0a550006c1e9c001b))))))
def a11 : List (Nat × Nat) := [(0,0x65f08003040f8041), (3,0x65f0e285c010007f03e81c40a0030), (5,0x32f85fc2000f906081fc0dc06d0308140082030), (6,0xcbe17f08003e41d80c103f81b80c20580280130082030), (24,0xb802000f20710370140082029), (34,0x6b10bc058010007f03c81d00c205802a014009a038), (58,0x65f0e285c010007903881b80c2030), (62,0x197c2e016006082000f207103701840bc041), (73,0x32f87142fe0ce03f81b80da05e02d01600a004c), (82,0x2800f206a033c1820be05602a012008403c818408203e01800a0038010), (84,0x1b00d705c02a012002800f0070030010), (85,0xd6214807c83c41d205a02c014009804b024811801e004), (87,0x32f87142fe07f03501780b4058026012c08c00f), (89,0x4001e20ec0740324182091), (92,0xf1072036c1900c1058824008202c00f0070030010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9450026c245c009b09490026c252c009b03610026c1714009b07ad0026c1f94009b04fb0026c1b3c009b09750026c0c7c009b003f0026c00e4009b00330026c020c009b033b0026c03a4009b05410026c2cac009b00b90026c22b4009b08a30026c013401db01350076c10fc01db04410076c1fcc01db08fb0076c2d1401db062f0076c19bc01db03510076c0b5c01db02d90076c165c01db07790076c05e401db041f0076c254c01db05ed0076c247c0731004d82da801360676004d824c801360b8a004d83d6801360a82004d845680136136a004d81a4801360fca004d8451801360ece004d81b08013606be004d85958013606c6004d807980136152e004d819a801360176004d80d8801360832004d83f180136009a00ed83f9803b611f600ed85a2803b613fa00ed84e5803b60c5e00ed8337803b60a6200ed8244803b606a200ed816b803b605b200ed82cb803b60ef200ed80ba803b602f200ed80bf803b6083a00ed820f803b6152a00ed8064803b6016200ed81f9803b601da00f18543803c6176a00f184dc803c6047600f181f1803c6052200f1810a804da01db0b650076c163c01db0a5b0076c247c1095004d85b2801360b8a004d83d6801360a82004d819d8013601e6004d854b801360176004d83f1801360fc2004d82da8013609d6004d844080136028a004d80a5801360306004d81fe8013606a2004d854a801360cda004d8349801360c5e004d81a98013605ae004d81a380136094a004d83bc80136067a004d820e801360192004d83ad8013607e6004d81f1801360aee004d83db80136176a004d833080136009a00ed82ec801a201d3053d0074c1f9401d305c50074c03a401db07810076c1634155900e9819a803a60ece00e981b0803a60fca00e982e2803a6018600e98074803b6154600ed83e3803b6117200ed82f081ea201d304990074c0d6401d307670074c0d8401d305b50074c2d1401d30aff0074c275c01d305c30074c18bc01d3066f0074c08a401d302230074c07dc01d301ff0074c07e401d306470074c11fc01d303530074c183c01d307410074c1aec01d304d70074c136c01d308fd0074c0824071500c3819a8030e0b6a00c381a58030e025e00c383f98030e168a00c384eb8030e0b860646805dc1714017707ad005dc1fdc017707a7005dc2cf40a81000b80008002e0362000b83b38002e14aa000b81b08002e06be000b829d8002e0a7a000b82e28002e0f5a000b80cf8002e034a000b8005802ee010600bb805e802ee11d600bb8079802ee09f600bb805d8030e0f4e00c3805c81502017b05c5005ec1eb4017b08c7005ec2504017b0541005ec1fdc165500bb8336802ee09f600bb8377802ee085e07a88005c06840017019f0005c1264001700010005c06c4001704190005c1d9c001709450005c245c00170a550005c252c001703610005c14ec0017053d0005c1714001707ad0005c1f940017000b005dc150401770b2b005dc1fdc017700bb005ec02e4017b000d005ec2a8c017b05950275402ee16ca00bb829d802ee0a7a00bb83b3802ee14aa00bb82e2802ee0f5a00bb8005802ee0a8200bb8595802ee0fee00bb80d0802ee033e00bb824c802ee000200bb80d8802ee128a00bb848b802ee129200bb84a5802ee06c200bb81af802ee0fca00bb82da802ee11d600bb83bf802ee066200bb84a0802ee16e600bb818f802ee007e00bb801e802ee007200bb8019802ee0fe600bb84e3802ee11f600bb8570802ee169a00bb81b7802ee06ca00bb824f802ee12f600bb8239802ee105600bb8408802ee13b600bb83d8802ee044600bb8574802ee04d60b18805cc0d2c0173053b005cc14f401730767005cc295401730b2b005cc1fdc01730001005cc06c401730945005cc2524017305b5005cc0cd4017300f3005cc04bc017306ed005cc04cc01730a49005cc13ec017307f3005cc0af4017300b3005cc00fc017309c7005cc23ec01730649005cc07e406f5000b80d08002e033e000b824c8002e0002000b80d88002e0832000b83b38002e128a000b848b8002e1292000b852a8002e1296000b81b08002e0a76000b829e8002e0fca000b82e28002e0f4e000b80038002e0fe6000b8005802e6069a00b9847e802e60b1a00b983c0802e60b8600b98050802e6066a00b98006802e6168a00b981a58191a01430b650050c1d9c014303610050c25240143094b0050c2514014305c30050c06c401430a550050c0d7c0143053b0050c14f4014305b50050c23ac0143077f0050c231c01430b570050c0c7c0143003f0050c00e4014300330050c088c014301f70050c07fc0143037d0050c279406e9000d80d280036033e000d819a8003601e6000d85a2800360b2e000d83678003606a2000d819d818ba0017053b0005c14f4001707670005c0004001701b10005c0684001700070005c1fcc00170a550005c1e9c001701a50005c067c001704990005c1064001709450005c252c001703610005c002c001b000d0050c0cd4014300f30050c2d14014305970050c1b3c014303510050c0cec0c5d000d800580036034a000d80cf800360002000d80d8800360ece000d852a8003606c2000d81af800360a76000d829e8003611d6000d846380036001a00a180818028601c200a183368028602d607a88006c14ec001b053d0006c1d9c001b035f0006c2954001b00010006c06c4001b019f0006c0d84001b08eb0006c231c001b00330006c00e4001b003d0006c00fc001b03310006c1dfc001b000b0006c0684001b00070006c1fcc001b07a70006c0694001b01910006c1264001b03430006c1064001b09170006c1714001b09490006c153c001b09450006c1534001b07e50006c16d4001b06cf0006c0cfc001b00ef0006c1e5c001b077b0006c0034014302c70050c09a4014302710050c26d4014305470050c27dc014301690050c1f74014304070050c0d440143062f0050c19cc014306590050c133c014308090050c2d5c014301f70050c07fc014300b90050c25bc06e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4190031c0d6400c707e50031c171400c70aa30031c23a400c705950031c04bc00c706b30031c014c00c7005f0031c206c00c703290031c01fc00c70a950031c0d1c00c704090031c0ff400c703510031c0c5c00c706930031c18bc00c703530031c0b5400c702d70031c0b6400c7033b0031c0a7400c708a30031c1de400c7043b0031c10f400c700c90031c1d1400c700630076c02c401db03f30076c0f8401db05ed0076c1e2401db08990076c2ed401db08d90076c14d401db09850076c075c108900b983b3802e606c200b981af802e606c600b98079802e6152e00b9805d802e6036200b9820c802e60b8a00b9818f802e6007e00b9801e802e6006600b98040802e6010600b98076802e6152a00b9805c803c6154600f18097813aa01730b65005cc0c5c01730335005cc1f8c017305b5005cc271c017308fb005cc2d14017309fd005cc272c01730531005cc03c401730351005cc165c017300b9007ac0d2c01eb00b3052d403c6093200f185a1803c60c5e00f181b2803c603fe08d88076c126401db07e50076c171401db034d0076c165401db05890076c1fcc01db08fb0076c27f401db00b90076c0ff401db03510076c1a4c01db0b430076c0b5401db02d90076c0e6401db08dd0451402e60b2e00b983d2802e6069600b98543825ca009b07670026c0cd4009b0a490026c0004009b00f30026c002c009b053b0026c14f4009b0a550026c02ec009b04990026c06c4009b04190026c01ac009b) (ReplayFast.packedGroup 1 0xc707670031c0d8400c7035f0031c0d8c00c7011d0031c044c00c7014d0031c03cc00c70a970031c02ec00c704990031c06c400c7))))
def a12 : List (Nat × Nat) := [(5,0x32f85fc2000f906081840a0041), (6,0xbf84001f20f106a031417008404001f40d806102f014009a03c), (38,0x65f0b004001f20c1030814009a041), (49,0x35885842000ff07c83c01c80d406483040fa06403081500a004f026810407c020), (80,0xcbe16007c83c41dc0cf06081fc0fa061028013008202e), (92,0x35885f02e014e09b04b02000ff07c83901a80c906082100fa06403081500a004f026810407c021), (93,0xd621c507c81840be054), (94,0x35885801f20c104001f40c2054028012408a020), (97,0x1ac42000f9072035019e0c504201f40da04d), (116,0x34485f82000f907203601a80c9060821010007f03e81900bc054026810407c010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bb007ac271401eb0b290339401a6093a0069823a801a60f9a00698192801a6140200698506801a614da006981c5801a6109e00698428801a60042006981fd801a2014305570050c1274014305550050c11d4014307cd0050c028401eb05ff007ac138401eb059d030c403c616ca00f183f1803c60fc200f184fe803c6139e00f182c3803c60a5e05488059c2d94016707670059c0d840167035f0059c2cac016703630059c0cc4016704990059c1f94016705c50059c16d40167050d0059c23ec016709db0059c2c3c01670a150059c2a8c016708e90059c0d34016705e70059c207c016700530059c017c016703290059c23fc016707870059c0c5c016700a10059c283c016701d30059c08ec016704870059c122401e900a182ab802860aaa00a1824e8028611c600a1823a81f3201030b650040c1d9c010303610040c0d7c0103053b0040c14f4010305c50040c1eb40103000b0040c150401030b2b0040c0d8c0103004d0040c23ac0103008b0040c0cc40103077f0040c2954010300bb0040c0004010301b10040c0d0c010304190040c0d64010309450040c245c010309490040c252c010307e50040c16d40103031f0040c00fc0103003d0040c00e4010300330040c0204014300830050c0284016700b30078c2a8c01e30b730078c052c01e308ff0078c0c5c01e300f10081c088c020701030087c1434021f06210087c1894021f0adf0087c0c64021f01c90087c1294021f07790087c130c021f00e10087c0234021f06270087c0d4c0ea9010385b28040e0446010381148040e00660103801c8040e007a0103801f8040e063e010385958040e0932010383b38040e06c2010383f18040e0b6a010384e58040e0a62010380818043e00f2010f81b78043e14b6010f84bd8043e08e6010f81be8043e10560a148081c2cac020701fb0081c07d4020701050081c040c021f03970087c212c0b1d010385b28040e1182010382d78040e08e60ada8078c0c5c01e3053b0078c14f401e309490078c245c01e309450078c028401e30b2b0078c0d7c01e303610078c022c01e3094b0078c03c4020701030087c086c021f021d0087c0414021f01bf0087c18ec021f02670087c2024021f03970087c212c0b1d010581d580416140a058e8081c2d94020703170081c2cac0207053b0081c14f4020705c50081c245c020707e50081c2a8c02070b730081c060c0207013f0081c0d7c020703610081c022c020703310081c1264020703590081c2514020709490081c252c020707e30081c16d4020708bf0081c08ec020708010081c121c020704890081c126c020705c10081c03d4020709c90081c0ea4020703af0081c2814020705350081c223c0207058f0081c2cd4020707870081c048402070ad90081c25a4108500f585b2803d60a1a00f58310803d60c4a00f5856f803d608c200f580e1803d6039200f5822c803d60c3600f5832c81f2a01e30b650078c2cac01e304990078c1f8c01e307e10078c16d401e300ed0078c08ec01e3049f0078c1e4401e308510078c0dbc01e3054b0078c14d401e3050d0078c163c01e30a1503c3403b616ca00ed810d803b6043a00ed81be803b6139600ed82988296a01670b650059c00cc016700390059c00fc0167031f0059c1264016707670059c0d84016705b50059c271c016708fb0059c2b8401670b4d0059c01e40167036f0059c127c0167097b0059c11cc016708110059c20ac016707b10059c276c01670ae90059c088c0167026b058c40286165600a1824c802860fca00a182e2802860b2a00a182c4802860fe600a1847d8028615c200a181b78028606fa00a1824f8028603ee00a1810d808ea0017053b0005c01340017077f0005c1d9c001703610005c0d7c001708eb0005c002c0143053d0050c2954014300bb0050c0004014301b10050c10640143006b0050c2514014309170050c25240143094b0050c1f94014305c50050c02e40143034d0050c23f4014307c70050c1fcc0143058d0050c1e04014300b30050402e6117200b9835c802e602d607a88059c2d94016701070059c045c016707670059c0d840167053d0059c1f94016705c50059c16d40167034d0059c23f4016707c70059c1fcc016705c30059c1d9401670b570059c0ca4016702350059c088c016701f70059c07fc016701fd0059c1e1c016705350059c018c016700870059c102c0167040d0059c2e04016703830059c0f4401670a1703e74018e007e006380198018e12c20063853c8213a009b000b0026c14ec009b053d0026c1d9c009b0a550026c02ec009b00010026c06c4009b04190026c01ac009b09450026c245c009b09490026c252c009b03610026c1714009b07ad0026c1f94009b05b50026c0cd4009b00f30026c2924009b004d0031c045c00c7010f0031c060400c700630059c1e0401670b3d0059c030c016705410059c19b4016705970059c05ac016701690059c1004016704070059c0d4401670ab90059c2cd4016708b90059c23f4016707c70059c1fcc01670aff0059c2d0c016703290059c07dc016701fd0059c021c016708d50059c00f4073d006383b38018e0176006380d88018e0b8a006383d68018e0fca00638031802ce0a8200b382c682ab200c707670031c0d8400c7035f0031c0d8c00c701810031c047400c701130031c044400c7014d0031c041c00c701170031c03cc00c70a970031c0cd400c700bb0031c126400c701b10031c106400c705b50031c02e400c700630059c271c016708fb0059c2d14016700ed0059c03c4016705970059c1d0c0167034b0059c02cc01eb0647007ac298401eb0973007ac093401eb0251007ac0ca401eb01f9007ac18bc01eb0087007ac2dfc01eb078d007ac123c01eb040f007ac2e8c01eb062d0426403c6080200f181a8803c6010e00f18317803c6065200f1812681e8a01db09c70076c126401db01b10076c0d0c01db04190076c1d9c01db03610076c08d401db0aed0076c25cc01db024d0076c0d2c01db062f0076c0d440b2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3fb0034c256c00d300670034c0d4c00d3035703334005e0ece001781af8005e06c2001780458005e002e006983c3801a2002f0b2b000bc1f8c002f05b5000bc014c002f0017007ac013c01eb058f007ac1fcc01eb0b4d0503401a616ca006983b3801a606be006981b0801a6011600698595801a601e2006983f1801a60fc20069829a801a6139a00698298801a600d200f5802e803d600b600f583f9803d615c200f58427803d60a9605868034c2d9400d305350034c14cc00d303310034c126400d307670034c1f9400d305c50034c16d400d305550034c2d3400d30aa30034c179c00d300530034c017c00d305570034c028400d30a350034c2c8c00d307930034c01a401eb04c5007ac0b5401eb) (ReplayFast.packedGroup 2 0x5e16ca001783b38005e06be001781b08005e0116001785958005e01e20017818b8005e0b6a0017803f8005e002e006984f6801a6145200698557801a60b7600698284801a6145600698516801a6064a00698191801a600d200f582aa803d600aa05568034c14dc00d307890034c1e1400d3))))
def a13 : List (Nat × Nat) := [(5,0x32f84001f20c103f81840a0041), (11,0x6b10b804e826c10007f83e41c80e006a03341820be0580278108080037014009204101f00f006200f), (38,0x32f84001f20c1030814009a041), (49,0x17481e40d406782f81400900420184082021), (64,0x32f84001f20c10308140082021), (80,0x2fd17441e40ef07203341820b805802b8058028), (89,0x1ac42e014e08003fc1f80f907203801a80cd06082f813e08404001900bc0540280124082020), (92,0xd6217e04001fc0fa06e03201780a803e), (118,0x1fe0c105f824009e02200f004001e004), (120,0x1ac4ba009e042013c01e004), (130,0xae04f027010804f00f007001e004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8983c5802260702008981c180226144e008984e680226109e0089847e802260a620089845a802260172008982a580226032607b88026c2d94009b05b50026c1d9c009b03610026c275c009b00810026c2d5c009b01fd0026c07fc009b01f70026c088c009b02290026c08d4009b03290026c1d94009b05c50026c1eb4009b0b3d0026c1504009b00bb0026c1264009b01b10026c0d0c009b03590026c153c009b035f0026c1f94009b004d0044c01a4011300ab0044c0224019b04c50066c033401a708a30069c09e401a700d30081c12bc020700390081c00cc020700790081c1294020707b301b74022603620089820c802260ece008981b0802260fca008982da802260a8e008984fb8022602d200898323802260696008981368022604e20089807a80226010e0089837e802260112010380bd8040e11fa0103836c8040e07060103820381b1a01eb0039007ac00cc01eb0079007ac202406dd00cd80d880336068600cd81ac803360ece00cd81b0803360fca00cd82e2803360b6a00cd826280336114600cd8066803d601a600f5803c803d612f600f58239820aa01a704190069c021c01a701970069c02e401a708fd0069c110401a708cf01c140336016600cd83d78033608c606068059c12e40b0100ab85b2802ae0bb200ab81b0802ae13ae00ab8040802ae04ee00ab83d5802ae04f600ab84db802ae162a00ab8231802ae08d600ab8582802ae041600ab823e802ae08fe00ab8344802ae11da00ab84da802ae0f5e00ab817781602010302630040c096c010309f70323401a616ca0069827c82daa009b0b650026c16d4009b004d0034c279400d304f90034c278400d306210034c29fc04ed004d80d8801360832004d8026801a611fa0069805c801a6032e006980c7801a6010e00698019801a606f20069843b81b1a009b03830026c0e1c009b038b0026c0df4009b003304d34005e06c2001781af8005e019a00178069823aa00170b650005c14ec0017053d0005c1d9c00170a550005c02ec001700010005c06c4001704190005c0d640017006b0005c2514001709170005c25240017094b0005c0d840017035f0005c1714001707ad0005c1f94001707e30005c1f84001705b50005c0134001708eb0005c1dfc0017008b0005c002c002f0541000bc2cac002f0363000bc0204002f00bd000bc045c002f010d000bc041c002f014d000bc044c002f0115000bc0474002f00170034c086c00d3021d0034c088c00d302250034c085c00d302150034c01a4015700870055c02ac01670b4d0059c2a8c016705950059c179c016700530059c017c016708ff0059c1e1c016703170059c03c4016705350059c155c016709cd0059c229c016705310059c26ec0167054b0059c161c06f900ab8040802ae00d600ab829d802ae0a7a00ab83b3802ae06be00ab852a802ae000200ab80d8802ae06c200ab8026802ae11d600ab805e802ae022e00ab820c802ae0b6a00ab84a4802ae06b200ab805d802ae0efe00ab82e2802ae0f5a00ab8005802ae0a8200ab8086802ae129600ab848b802ae128a00ab8083802ae029a00ab8089802ae022a00ab808e802ae002e00ab810d802ae043a00ab8111802ae042e00ab810a802ae00d200ab8043802ae043e00ab808c802ae165600ab81b1802ae011600ab8059802ae01ea00ab83f9802ae138e00ab8570802ae163200ab8134802ae04be00ab8324802ae015600e18081803860f0a00e180288038616020a0e8055c0d840157035f0055c23ac0157053b0055c14f4015705c50055c2524015709170055c1f94015702b70055c228c0157008f0055c16d4015709f70055c022c01570a550055c02ec015703fb0055c29dc015708dd0055c23fc015700c90055c10d401570ab90055c0384015500f583f2803d60b8a00f582ca803d6103e00f58029803d611fe00f583c3803d60aaa00f08059c2cac016707e50059c1714016705b50059c02cc01eb0aa3007ac165401eb081f007ac014c07a900b383c4802ce0ece00b381b0802ce15c200b3858c802ce0bda00b38134802ce04d600b38028802ce14ae00b383c9820a200d30b650034c2cac00d307670034c0d8400d3040b0034c103c00d3007f0034c103400d308e70034c2b8400d30b4d0034c2c6400d305ed0034c0f6400d303a10034c0f5400d3083f0034c0f1400d3026b0034c099c00d300110034c208c00d3080902e04005e16ca001783b38005e06c2001781af8005e1656001781b18005e06620017805d8005e0932001781a18005e0fca001782e28005e0b6a0017800b801a606520069811a801a6045200698583801a611ce00698043801a61202006984e3801a603ee00698205801a6081a0069851a801a60efa00698591801a60f26006982f6801a60b120069800882392002f0b65000bc02cc002f0b2b000bc1d9c002f035f000bc0d84002f008b000bc0cc4002f07e5000bc1714002f05b5000bc005c00d3034d0034c165400d305890034c28d400d307f30034c2c8c00d30ae10034c2d3400d30b190034c09a400d3026b0034c099c00d306490034c0adc00d309f70034c228c00d3043f0034c110400d30069007ac03d4021f040b0087c103c021f040d0087c17b4021f05550087c0f54021f00f10087c28c4021f0b1d0087c262407a500f58570803d6010e00f5807a8043e0bda010f802d8043e14ae010f858e80f5201eb0441007ac10fc01eb0ae1007ac1d9c01eb08dd007ac256c01eb032b007ac03d4021f01030087c126c021f0af90087c295c021f03830087c0154070d010381eb8040e00b6038a807ac1d9c01eb0361007ac2c7401eb0a8b007ac295c01eb0385007ac015407110069829b801a60f12006983c3801a608160069858f801a612b6006980f881e12002f0b65000bc02cc002f0767000bc0d84002f035f000bc2cac002f0363000bc022c002f0331000bc16d4002f08ff000bc03c4002f00170034c239c00d300870034c271c00d30b4d0034c102c00d3040d0034c28d400d305550034c2c8c0f11) (ReplayFast.packedGroup 3 0x3830055c0e1c0157007904c840256032e009580c880256010e0095801980252011304190044c0ffc011304010044c1034011305970044c0e04011303830044c05d410d9004d85b2801360a76004d829e801360b8a004d83d6801360ece004d800580136002e004d859e801360a82004d848a801360fe6004d82da801361292004d83c08013613ae004d819b8013614aa004d805d801360002004d80d88013600d6004d84a280136122e004d84a58013606c2004d81af801360fca004d83f1801360fc2004d8475801360efe004d80458013601ba004d804f80136013a004d83b28013616ae004d819480136046a004d81118013603ee004d80ff8013603fa004d802680226081600898206802260bda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d84eb801360a82004d802680226066a0089806c80226016a0089805b802261492008985a28022615fe0089839b802260652008980fb8022603fe008980fe8022601120095827c8025613c20a2e8044c06c4011300f30044c0224012b053d004ac1d9c012b00bb004ac1064012b035f004ac0254015700b90055c03a4015708fd0055c0a740157) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb852a8002e1296000b81b08002e06be000b829d8002e0a7a000b82e28002e0f5a000b82da8002e0016004d819b80136122a004d83f980136002e004d83c080136167a) (ReplayFast.packedGroup 0 0x2e16ca000b80008002e00d6000b83b38002e128a000b848b8002e1292))))))
def a14 : List (Nat × Nat) := [(5,0xcbe10007c83040c2041), (11,0x65f0e281840a204f), (52,0x79035019e0be05d828013e084), (64,0x2000f907903c41dc0d006783341960c5), (89,0x1f80e006f83741a809c), (112,0x2e815c0a80480104074031), (122,0xdc060827812008c0308104042010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd83f0803760b6a00dd81a680376138e00dd82a080376017200dd855280376034600dd8367803760ebe00dd80778037602a20ab88069c2d9401a7053b0069c14f401a705c50069c1eb401a7000b0069c150c01a707830069c039401a707670069c292401a700330069c00e401a7003d0069c00fc01a7031f0069c029401a707810069c013401a700010069c06c401a7006b0069c251401a70a550069c153401a709170069c252401a7094b0069c0d8401a700dd0069c08bc01a702290069c07dc01a700d30081c0c5c020701030083c1ca4020f03670083c0dc4020f05f10083c25ec020f046904db4040e0fee010383f28040e0b8a010380b28040e02c6010383678040e11fe010380778040e0b12010383bd8040e06d6010381ba8040e166e037c806ec2d9401bb003f006ec114c01bb0411006ec06c401bb0419006ec1d9c01bb0361006ec171401bb07ad006ec16d401bb0633006ec18c401bb034b006ec09b401bb0271006ec0d1c01bb00f5006ec1b0401bb01a3006ec061401bb0037006ec1b6401bb0541006ec0d5c01bb050d006ec08740c5100d385b28034e0ece00d385248034e0f0600d380198034e007200d3801e8034e007e00d3818f8034e0a7600d3829e8034e0b8a00d383d68034e001600d382a18034e068600d380008034e128a00d384a48034e129600d381b08034e0b6a00d381178034e044600d38069803760e5200dd81b38037606e200dd81bc8037612f600dd82398037611ea00dd856e80376105609f28069c2d9401a702230069c08bc01a7053b0069c14f401a705c50069c1eb401a7000b0069c150c01a707830069c039401a700330069c00e401a7003f0069c0c7c01a707670069c295401a707f70069c000401a701b10069c0d0c01a7006b0069c251401a709170069c252401a7094b0069c068c01a701650069c00dc01a706cf0069c150401a700ef0069c1e5c01a70ab90069c196c01a70b710069c023401a703530069c1d5c01a703190069c225401a700790069c0dbc01a70473040840296009a00a5829d802960a7a00a582e2802960f5a00a58005802960a8600a5820880296000200a580d880296083200a583b380296122e00a584a4802960a9e00a584a280296129600a581b08029606be00a582da8029606c600a582e18029613ae00a580528034e063e00d380418034e016a00d380668034e0f0600d385248034e01ca00d383b28034e011200d381118034e03ee00d380318034e0a6a00d383c58034e0f1a00d383c38034e0e5200d381fc8034e02b200d380ad8034e12da00d384b781fb2019b0b650066c00cc019b00390066c00fc019b031f0066c1d9c019b03610066c0d7c019b03630066c28bc019b04f90066c01e4019b036f0066c125c019b08550066c11cc019b071b0066c20ac0a3d00b585b2802d6006600b5801c802d6007e00b5818f802d613c200b5803c802d606de00b5824b802d60be200b584db802d608c600b582348164a014b053b0052c14f4014b05b50052c1d9c014b09490052c275c014b03610052c252c014b09450052c170c014b035f0052c0d8c014b05c50052c1eb4014b000b0052c150c014b00010052c06c4014b04190052c01ac014b0a550052c0294016b0335005ac03cc016b0a49005ac02ac016b0a3b005ac0ca4016b09f5005ac2b34016b02b9005ac0924016b034b005ac26d4016b0929005ac1364016b0181005ac09ec016b0341027d402ae01e600ab82e2802ae0f5a00ab82a1802ae082200ab80d8802ae083200ab808b802ae02f600ab8489802ae09f600ab849f802ae085e0a4c8052c1d9c014b03610052c0d7c014b03630052c0004014b053b0052c14f4014b05c50052c1eb4014b000b0052c150c014b04530052c1044014b01b10052c1064014b006b0052c245c014b09490052c153c014b09450052c2954014b094b0052c23ac014b077f0052c0cc4014b00e50052c0224014b03290052c28ec014b0b250052c057c014b09130052c1bc4014b042903d4402260b86008982e2802260f5a008982a18022608a6008982da8022613ea0089804480296068e00a580c281b02009b07670026c2514009b09490026c252c009b03610026c0d7c009b053b0026c14f4009b05b50026c0cdc009b00170026c1e04009b09d70026c0254009b004d0052c0364014b00dd04754025603fa0b5c8026c14ec009b053d0026c16d4009b07670026c2524009b00170026c1e04009b09d70026c0cdc009b00010026c1714009b07ad0026c002c009b05430026c114c009b04110026c06c4009b04190026c01ac009b09170026c153c009b09450026c252c009b03610026c0d7c009b004d004ac23ac012b077f004ac0cc4012b00e5004ac027c012b009d004ac1d94012b06c1004ac057c012b0159004ac0614012b0089004ac0ca4012b0235004ac088c012b0a3b004ac2464012b00a5004ac018c012b06c7004ac0fe40f19008985b2802260b6a008984eb802260b8a008983d6802260a8600898229802260fca008984fa802260c6600898309802260696008981638022604c60089859d802260db2008982a3802260a16008980b481502009b053b0026c14f4009b05b50026c1d9c009b09490026c005c009b07810026c275c009b03370026c1714009b07ad0026c002c009b05430026c0004009b006b0026c2514009b09170026c252c009b03610026c0cd4009b0a490026c0134011301f90044c1cdc01130acd0044c0ae4011302c904da4013616ca004d83b38013606be004d805a801360362004d8229801360832004d8079801360b2e004d80c28013602ea004d80bd80136066a004d82da8013613ae004d819b801360822004d81ac8013606c2004d82e2801360f5a004d83f280136009a008984fa80226159a008981a380226057200898124802260c1e008982eb8022611460089826c80226029e0089813d802260a1605408026c1044009b07670026c0d7c009b03290026c08d4009b02230026c28ec009b09190026c0294009b00630026c249c0f19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd3818f8034e0a7600d3829e8034e0ece00d3852a8034e014a00d383c08034e0fee00d380268034e0b8a00d383d68034e001600d382a18034e082200d380008034e036200d380358034e128a00d382a68034e122e00d384a48034e06c200d382da8034e0f0600d385248034e01ca00d3806e8034e01a6010381358040e04ce0103807a8040e0206010783948041e0346010780b28041e006e010783678041e0a82010780778041e043a010782868041e0ef60107855c8041e0c52010783158041e011a010782618041e06a6010782748041e063207568081c0d9c0207080901b84037601ca00dd822980376122e00dd84a48037614aa00dd829d803760a7a00dd82e2803760f5a00dd84d1803760fc6) (ReplayFast.packedGroup 2 0x69c2d9401a700f30069c06c401a704190069c1d9c01a703610069c0d7c01a705c50069c1eb401a705b50069c068c01a701850069c00dc01a70a3d0069c24fc01a709290069c150401a703570069c0d2c01a709c70069c25cc01a702230069c07e401a706290069c143406f5003d85b2800f60072003d801e8034e007e))))
def a15 : List (Nat × Nat) := [(30,0xcbe10007883201820a80480184082021), (38,0x32f84001e20c104801840a2041), (68,0x3969ac42000f807883901a80cf066832018a0b0054021010007d02c0138078038), (74,0x2000f207883b81a80d00628304152084), (82,0x65f08003c419e0c105402400c2041), (85,0x1ac42820f803e81840a80500268114082020), (90,0x67830412008f0420184082021), (102,0xf207703901a80d006783241820900470184082021), (105,0x35885e42000f107203501920c104801f40f2064030815009e04d02080f803c010), (110,0x65f0e283c41de08003e81e40c205e028012407c038)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53d0039c171400e707ad0039c1d9c00e70a550039c1e9c00e705410039c000400e7000b0039c150c00e7003d0039c2a8c00e700e50039c114c00e704110039c21c400e7015f0039c059400e700d30039c245c00e709450039c245400e7004d0039c048c00e701670039c21a400e703310039c292400e701b10039c106400e7006b0039c252400e7094b0039c0d8400e705b50039c203400e705150039c299c00e70a3b0039c2ccc00e700530039c2ae400e700fb0039c01cc01c700dd0071c087413c500dd81bc80376114e037a8069c2d9401a707670069c245401a704110069c06c401a704190069c01ac01a7094b0069c26fc01a709e10069c02d401a704f30069c203401a70a3b0069c2ccc01a700530069c2ae401a700fb01be402ae16ca00ab813a802ae04ee00ab812c802ae04b600ab8252802ae048609b48044c2d94011302810044c2744011302750044c09dc0113032f0044c0994011306e10044c0c441305004d85b2801360b8a004d83d6801360fca004d82da801360682004d8285801360056004d83e381502007b0b65001ec14ec007b053d001ec1714007b07ad001ec002c007b0543001ec1044007b0001001ec06c4007b0419001ec1d9c007b0917001ec2524007b054f001ec2514007b094b001ec0d84007b05b5001ec00f4009b01ff0026c0134011307810044c170c011309d70044c27d4011301030044c2744011306330044c0294011307830044c2924011300e500444029613ae00a5815c80296049200a584da8029609b202788026c14ec009b053d0026c1714009b07ad0026c002c009b05430026c1044009b00010026c06c4009b006b0026c1d9c009b09450026c245c009b09490026c2954009b03610026c0d7c009b05b50026c1fdc009b00170026c0134014b09c70052c0374014b05410052c23ac014b00370052c068c01d9004d83b380136002e004d829d801360a7a004d852a801360fee004d81b08013606be004d81b180136007a004d80ff801360002004d82e2801360f5a004d8005801360a86004d8229801360822004d80d8801360832004d802680296066200a581488029612e600a5847580296015600a5831880296069600a5807980296063e00a5812b802960b2e00a5831c80296030200a580be80296062a00a5805681af2009b00170026c14ec009b053d0026c2954009b07f70026c114c009b09170026c1714009b09490026c153c009b03610026c1f94009b07830026c2924009b00e50026c0a2c009b06330026c18c4009b034b0026c0b1c009b03470026c151c009b06c10026c20c4009b01850026c058c009b031f0026c1b64009b069b0026c1134009b0317047f400f60a76003d829e800f60b8a003d83d6800f60016003d82a1800f60002003d8035800f60ece003d84a2800f6122e003d84a4800f614aa003d84a5800f606c2003d81af800f60b6a003d8026800f6007a00a58081802960f0200a583fb80296014a00d383c18034e11d600d380558034e007e00d380198034e01a600e380768038e0a8200e384e38038a020705c30081c275c012900a585b2802960ece00a5819880296149200a5829d802960a7a00a582e2802960f5a00a58005802960a8600a5807280296007a00a580fe80296009a00a580008029608a600a5820880296036200a581ac8029600d600a584a28029614aa00a582a680296122e00a584a480296129600a581b0802960b6a00a583fb8029601ba00a5804a8029604d200a581358029604ce00a584538029616c600a5832480296136a00a581a3802960d8200a5841880296034600a580b280296007e00a5807a80296006e00a58367802960a8200a5807780296043a00a58286802960ef600a58176818a2007b004d001ec0004007b053b001ec14f4007b05c5001ec1eb4007b000b001ec150c007b0453001ec1044007b01b1001ec01ac007b0767001ec2954007b0361001ec0294007b0781001ec1fdc007b003d0081c02ac020703310081c0394020700dd0081c292402070b250081c20c4020703290081c0d1c020706310081c09a40c9100ab829d802ae0a7a00ab82e2802ae0f5a00ab8005802ae0a8600ab8208802ae000200ab80d8802ae083200ab8035802ae0ece00ab84a2802ae122e00ab84a4802ae14aa00ab81b0802ae06be00ab82da802ae0f0600ab8475802ae01e600ab80558040e169e0103827d8040e1476010385bd8040e0302010381948040e0a82010384948040e138e010381a5825ca007b053b001ec0294007b0781001ec0134007b053d001ec1714007b07ad001ec002c007b0543001ec0004007b006b001ec1d9c007b0945001ec245c007b0949001ec2954007b0361001ec0d7c007b05b5001ec00fc007b0033001ec00f4020703310081c23ac020700d30081c03b4020705410081c271c01c500ed83fb803b60b8a00ed83d6803b60a8600ed8229803b6082200ed80d8803b6083200ed84d1803b60fca00ed83f1803b60fc200ed801b803b60b1a00ed8552803b6034a00ed8022803b6127e00ed80b58293201c70b650071c171401c707ad0071c150c01c7003f0071c00cc01c700d30071c03cc01c707670071c2a5c01c700830071c00e401c7031f0071c114c01c701b10071c106401c703610071c1f9401c707e30071c1f8401c700e30076c01e401db036f0076c272c01db05310076c152c01db01030076c25cc01db05e90076c0d2c01db021b0076c085c01db00ed0083c165c020f037d0083c17b4020f01770083c162414b1010385b28040e0fc6010384e58040e0a62010384278040e0fee010383f28040e0b8a010380fb8040e03f2010381be8040e0f1a010382c48040e14b6010383a18040e02fe0a948071c2d9401c700f30071c1fdc01c705c50071c1eb401c705430071c06c401c704190071c1d9c01c7035f0071c16d401c7021d0071c143401c706290071c18ac01c703570071c0d4c01c7093f0071c216c01c701810071c038c02070a4d0081c02b4020707790081c1d24020704b70081c0c6c09d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1230026c21c4009b0a490026c057c009b01650026c0584009b004d0039c022400e700d30039c02ac00e7026b0039c099c00e700730071c00ac01c708310071c24c401c706cf0071c1f1c01c7031f0071c03d401c700ef0071c150401c7021d0071c1dec01c708850071c130c0c51007383b3801ce06c200738198801ce149200738133801ce04d60073829d801ce0a7a0073848b801ce128a007382e2801ce0f5a00738005801ce0a8600738000801ce08a60073801e801ce15460073848a801ce009a00738208801ce10e2007380c2801ce03620073820c801ce14aa007383d3801ce0a82007380398038e007e00e3807a8038e020200e3810e8038e0dae00e381ab818a200e70b650039c14ec00e7) (ReplayFast.packedGroup 2 0x9b053b0026c1e04009b07670026c14f4009b05c50026c00f4009b0aa30026c2454009b00010026c1eb4009b000b0026c150c009b04530026c1044009b01b10026c2514009b0a550026c1534009b09170026c2524009b094b0026c0d84009b07e50026c16d4009b03310026c0394009b))))
def a16 : List (Nat × Nat) := [(30,0xcbe10007883040c2041), (38,0x32f84001dc0c10308138092041), (68,0x2900ee06f033c19a0c5060824410806802c014009c049), (82,0x3c81e20ed07483901a00cf064831411c04e), (85,0x1e40ee07203781a80d0067833411c04e), (105,0x65f0b0050019e0c1048023c0fa07903881840b0041), (110,0x1a20cd062830413c09001600a003c010), (118,0x35885e01f00e406a01fc0fa06403081500a004f026811408203e), (129,0x2000f207883901a80cf0628304152084)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46b02d4403ee16ca00fb8194803ee160600fb8590803ee092a00fb824e803ee08ea00fb82c2803ee136e00fb8231803ee08d605a88074c2d9401d302830074c178c01d307670074c0d8401d304990074c2cf401d302990074c139c01d308b10074c12ec01d3031f0074c08d401d3027b0074c236c01d302490074c092c01d30b030074c24d41641004d85b2801360ece004d84a2801360a76004d829e801360b6a004d8005801360fa6004d82f1801360002004d80d780136069e004d81ac8013600d6004d848b801361292004d852a801361296004d82e2801360f5a004d84e1801361382004d82a080136009a00e982a1803a601f600e983bf803a6149200e98141803a6053200e985ac803a6116200e98273803a6063e00e980ea803a6067e00e9846d803a600a600e9802f803a6160600e981be803a616c200e983f4803a606a200e9807480406034a08b2807dc2d9401f70499007dc270401f709c3007dc0d3c01f707ff007dc201401f7031f007dc08d401f708db007dc014c01f7005f007dc017401f70059007dc1e1c01f700a10507403e616ca00f984a2803e60a7600f9829e803e60b6a00f982f1803e6149200f981418144a009b0b650026c14ec009b053d0026c1714009b07ad0026c16d4009b07670026c2524009b09c30026c1504009b034d0026c2514009b000b0026c1f4c009b05e30026c0004009b01af0026c1064009b03590026c01ac009b09170026c2954009b035f0026c1f94009b04110026c114c009b003d0026c02e4009b004d007cc061401f306f1007cc1de401f307a9007cc128c01f3016b007cc2adc01f3014f007cc1f7c01f30a41007cc1e0c01f30501007cc0a0c16f9004d829d801360a7a004d82e2801360f5a004d82da801360ece004d84a4801361386004d82a08013614aa004d848b8013600d6004d800080136035e004d81a6801360832004d820880136007a004d805c801360fd2004d8229801361382004d8005801360fa6004d82a780136128a004d82a6801360fca004d843a80136166a004d82a3801360b22004d80a78013609aa004d8270801360bae004d85bb8013602be004d80b3801360ef6004d8026803e6010e00f982cc803e6063e00f9839181dfa009b0b650026c1d9c009b09450026c14ec009b053d0026c16d4009b000b0026c1f4c009b05e30026c252c009b03610026c0ca4009b00530026c017c009b005d0026c0164009b07870026c2344009b09fd0026c283c009b01d50026c2784009b07230026c255c1491003d8229800f61292003d829d800f60a7a003d83f2800f60b8a003d80d1800f6034a003d843a800f6166a003d82c8800f6029e06be8005c0004001704190005c01ac001707670005c245c001709490005c29540017053b0005c14f4001705c50005c1eb4001709a30005c1f8c001707e10005c16d4001701b10005c002c007b0543001ec1044007b003d0026c2a8c009b00730026c1e04009b004d007cc0d3401f309c3007cc150401f307a7007cc26bc01f30aa5003e401ce0ece0073848a801ce08a60073820c801ce122e0073852a801ce06c2007381af801ce0a760073829e801ce0fca007382e2801ce0fee007382ca801ce005600738475801ce10360073804182202009b0b650026c1d9c009b053b0026c14f4009b05c50026c00f4009b0aa30026c2454009b00010026c1eb4009b000b0026c150c009b04530026c1044009b01b10026c1064009b006b0026c2514009b09490026c2954009b094b0026c0d84009b035f0026c16d4009b07810026c013400e707830039c23ac00e700f30039c22cc00e7017b0039c060c00e701810039c03ec00e70073007cc28bc01f30a25007cc26fc01f309e1007cc02d401f300d3007cc251c01f3080d007cc28ec01f30a4d007cc03e40203005301be401ce16ca00738000801ce03620073829d801ce0a7a007382e2801ce0f5a00738005801ce0a860073801e801ce1546007383c0801ce08a6007383b3801ce06c2007381af801ce009a00738475801ce01e600738459801ce0306007380c0801ce01f6007380bd801ce0f060073820c801ce00d6007384a5801ce050a00738127801ce04a20073803980406137e0101805a8040603de0a3a807dc2d9401f70767007dc251401f70917007dc14ec01f7053d007dc171401f707ad007dc1f9401f705b5007dc0d0401f7050b007dc01f401f707c702a0401ce0ece007381b0801ce009a007383c1801ce04a200738122801ce049e0073829d801ce0f0200738142801ce00020073829e801ce0b8a0073801e801ce1546007380d8801ce0f5a00738005801ce0a8600738229801ce06be00738475801ce01e600738459801ce030a007380c0801ce030600738097801ce122a00738208801ce122e007384a4801ce14aa007383f2801ce04e600738039803ee149a00fb8071803ee09de00fb8359803ee0d7e00fb80f7803ee0f8e00fb81a9803ee0a8200fb810d818aa01c703590071c0d0c01c707670071c140401c709450071c0cf401c7064f0071c04bc01c709150071c06c401c704530071c03cc01c708b30071c05f401c703330071c1af401c703150071c0d8401c702510071c093c01c702850071c060401c701830071c05ec01c704110071c106401c7006b0071c245c01c709490071c295401c7053b0071c14f401c707e50071c171401c701250071c047c01c705910071c228c01c703490071c15f401c7046f0071c11c401c700e3007dc251c01f7080d007dc28ec01f700f9007dc0ca401f70053007dc07bc01f70abb00844038e0ece00e3848a8038e036200e384a28038e0a7600e3829e8038e0b8a00e383d68038e0b6a00e3818f8038e007e00e380418038e01ea00e384428038e000e00e3810e8150200e704110039c1d9c00e7035f0039c171400e707ad0039c1f9400e704f50039c1b0400e700450039c1b2c00e703530039c049400e7011f0039c150400e7003f0039c00cc00e700830039c18ac00e708a30039c174c00e7021d0039c088c0211) (ReplayFast.packedGroup 3 0x8e68074c2d9401d3053b0074c1e0401d3004d0074c1d9c01d309450074c14f401d305b50074c002c01d307d30074c178c01d300010074c06bc01d3034f0074c106401d303590074c01ac01d309170074c252401d30a550074c252c01d303610074c171401d307ad0074c268c01d307e30074c1f8401d30a490074c0a0c01d30a250074c28bc01d30b7d0074c26fc01d3033d0074c2ae401d300e90086c150c021b04110086c114c021b00fb0086c041c021b031f0086c0894021b00870086c2dd4021b015f0086c05ec021b01970086c1504021b06f104964041e0506010783458041e0c6e0107825d8041e048e027a8080c2d94020304950080c1274020304750080c1614020309b70080c118c0203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9bf0087c03ec021f03610087c0d7c021f03350087c23ac021f00010087c06bc021f04190087c0d64021f006b0087c1714021f07ad0087c0c7c021f02250087c23a4021f05430087c1044021f00870087c2dd4021f01470087c057c021f05410087c001c021f009b04334043616ca010d813f804360ece010d8280804360e46010d84be80436063e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x94b0087c0d3c021f053b0087c1e04021f053d0087c16d4021f09490087c2514021f004d0087c03a4021f000b0087c1f4c021f05e30087c09fc021f00ab0087c2744021f) (ReplayFast.packedGroup 0 0x21f0b650087c1d9c021f))))))
def a17 : List (Nat × Nat) := [(5,0x65f08003040c2041), (30,0xcbe1c50bf82000fe07d03c81c4078038), (38,0x197c2000ef06783040e2041), (57,0x32f83040fa079038818409e041), (113,0x32f83b81a20cf065832418208e03e81e40e2069030816c09a041), (116,0x197c2000cc06081c409c041), (124,0x65f0e284001f80e106d036019e0cc), (125,0x78030415c0900478210082031), (128,0x1820b005682a411e084), (131,0x2000ee07083781b60cf064831414004e), (134,0x10007e03c01c20de06d835019e0cd0608260082030), (135,0x197c2000c105081c409c041)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19d0062c23fc018b03170062c03c4018b09bb0062c2d440ee900a385b28028e009a00a3829d8028e0a7a00a380058028e0fa600a3814c8028e0f0600a383b38028e14aa00a384a28028e052a00a383bc8028e011a00a3806a8028e09ca00a385248028e0b6a00a382888028e053e00a3819e8028e053600a3819d8028e093200a3800a8028e00b200a3802e8028e00be00a380298028e010600a381948028e0b8a00a383f28028e122e00a382ca8028e06c200a381af8028e06c600a380008028e035e00a3820c8028e00d600a384a48028e129600a383d68028e018a00a383458028e115200a381a08028e0a8200a380888028e012600a380c48028e033a00a380d08028e034a00a383598028e11fe00a380648028e068e00a38051803fe024200ff8057803fe027200ff8451803fe10ea00ff82fb803fe06ce00ff85a080da2018b0b650062c0a64018b07830062c2954018b053b0062c14f4018b09450062c0a54018b07790062c0234018b00d50062c1394018b05b50062c1444018b033d0062c2924018b029b0062c0cec018b05c50062c1f94018b09170062c1654018b09490062c0d84018b035f0062c1eb4018b02b10062c00d4018b00430062c1504018b01110062c1e54018b00930062c0624018b019d0062c0684018b01a50062c23fc018b00c90062c1acc018b00af0062c028c018b08750062c17dc018b03670062c229c06d1004385b28010e04360a14801ac0e0c006b08a701c34005616ca0015829d800560a7a001582e2800560fca001583b380056122e00158026800560b2a001581b08005606be001581b1800560002001580d780056069e00158005800560fa6001581ac8005600d6001584a28005612920015852a800561296001583d6800560fc6001583f0800560b6a001580898005601d20015808680056021e0015819b80056066a0015814480056102e00158475800560676001580458005616e6001580d0800560282001580a1800560296001580b38005603060015808a800560a82001584f680056022e001582a18005611ce0015828880056052a0015814d80056067a001583bc80056011a0015800a800d602320035801a8010e0022004380628010e0d56004383698010e08a2004381fa8010e166a0043832a8010e0086056e801ac2d94006b0119001ac03fc006b0767001ac0d84006b0267001ac09ac006b07e5001ac1f8c006b07e1001ac1714006b05b5001ac1f5c006b011b001ac0d94006b09cb001ac00d4023b0531008ec1544023b0a5b008ec152c023b0879008ec1f0406fd011b85b28046e0ece011b81b08046e04ce011b812f8046e043a011b85868046e10ca011b85878046e0bda011b84b28046e06da011b801a80dda02330767008cc0d8402330787008cc14d402330aef008cc2c3402330b11008cc21440233003501b54005616ca001583bc80056011a0015819e800560ece001581af8005606c200158045800560fa60015814480056066a0015819b800560b8a001583f2800560b2a001581b1800560b6a0015847f80056062e001580648005607e60015800a804660f0e0119829a8046612b20119857780466043a0119831280466161a01198587804660e020119858880466061e0bb4800ac2d94002b03f3000ac06bc002b07e3000ac1f84002b0011000ac00540233058f008cc15bc02330573008cc152c02330655008cc1e3c02330129008cc113c02330035008cc1b540cd9011782088219a022b079505564044e16ca0113829d8044e0a7a011382e28044e0fca0113848b8044e0b2a011384a28044e14aa011381b08044e06be011383d68044e0b6a011381a08044e0bca011382a08044e155a011380d08044e16e6011380038044e019e08ea8087c0134021f00010087c06bc021f053b0087c14f4021f000b0087c1f4c021f006b0087c1d9c021f09450087c245c021f09490087c2954021f03610087c0d7c021f05c50087c1eb4021f07e50087c03a4021f010d0087c0cd4021f02890087c205c021f02690087c097c021f08eb0087c0cec021f0b730087c0684021f01410087c0514021f01670087c043c022705430089c104410cd010f85b28043e035e010f81a78043e0832010f81ac8043e0b8a010f82a78043e0ece010f83f28043e0b6a010f84738043e0a22010f814a8043e0536010f83bc8043e0222010f851a8043e043a010f810a8043e0436010f85778043e021e011383348044e042e0113829a8044e05da0113829b8044e0f0e011383c48044e0a8e011383c2801260092097e8087c2d94021f05b50087c28d4021f021b0087c0bd4021d011182e2804460f5a011182a0804460f2a07d08087c2d94021f07e50087c1714021f05b50087c28d4021f073f0087c0b54021f021d0087c26d4021f08a30087c2bbc021f06770087c14d4021f03250087c1e1c021f088903c4404360ece010d8000804360a76010d829e804360016010d83e980436009a010d8074804360b8a010d83f280436122e010d82ca80436035e010d81b0804360f5a010d83bf804361492010d80978043609d6010d84aa80436049e010d8126804360306010d819f804361166010d84948043606a2010d82a1804360932062e8074c14ec01d3053d0074c171401d307e50074c245c01d305950074c1eb401d3068b0074c18dc01d3033f0074c03a4021b077f0086c2924021b00cf0086c0a64021b08bd0086c114c0a8500e985b2803a60c6e00e9819d803a6035e00e9848b803a606c200e981af803a60a7600e9829e803a60b8a00e983d6803a60fca00e982da803a6066a00e98417803a611d600e982a1803a616e600e98208803a602ce08668026c2d94009b034f0026c14ec009b053d0026c002c009b07d30026c0004009b03590026c1d9c009b09450026c2524009b094b0026c0d84009b05b50026c1e04009b05e30026c013401d300e90086c1be4021b027f0086c02ac021b09bf0086c2744021b00fb0086c0434021f04a50087c043c0223068b0088c18dc022302610088c12a404f5) (ReplayFast.packedGroup 3 0x289007fc0a3c149100c585b2803160a9a00c582e2803160f5a00c582da803160c6e00c5832180316068200c582f280316067e00c5825c803160a8200c58252803160ef600c5855680316096200c580b580316034a00c583388031606a206d68051c2d94014700150051c01640147005d0051c0ca40147053b0051c14f4014705c50051c1f94014707670051c245c0147004d0051c1654014703610051c0d7c014703630051c0004014701af0051c002c014707d30051c01ac014709450051c252401470a550051c252c014705b50051c0a64014702950051c0a6c014707830051c2924014707790051c022c014700d50051c028c018b0ad70062c1ffc018b09050062c0a24018b01110062c0d04018b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10d82e2804360fca010d82ca804360932010d805180436018a010d807f80436002a010d802e8043600be010d81948043606c2010d83d6804360efe010d852480436025e010d81278043604a2010d83178043603de010d824480436091a010d81a8804360476010d83fc80436126e010d8108804360436010d81bc80436070a010d843f8150201ff) (ReplayFast.packedGroup 1 0x4360ece010d829d804360a7a010d8005804360fa6010d852a80436122e010d84a28043600d6010d8000804360832010d80d780436009a))))
def a18 : List (Nat × Nat) := [(10,0x197c2000c105001c4082030), (26,0x1a20cd062830415c09001700b0050010), (33,0x7f83e41e40e406f03501820af), (36,0xe284e80fa06b01e00ec06e02f), (38,0xcbe10006081c409c041), (81,0x32f84001f20d906082800e2041), (98,0x6b108003e41c20d806a03401700a004001f40dc06402a013c07c03c), (116,0x32f87142000e106f034014007d038813c082030), (127,0x65f0e283841a2091), (134,0x32f84001f20cc06082800e2041), (136,0x35885f81fc0e406a02000fa06402b815009e03e), (138,0x1ac42fc0d404001fc0fa06e032015009e03e), (139,0x5e00fa0790388160092041)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3610064c022c019305c50064c1f94019305950064c0d8c0193034f0064c1f8c019307e10064c16d40193005f0064c0164019300c90086c0c5c021b00dd0086c0434021f09cd0087c213c021f05310087c152c0b0d010d85b2804360f16010d83c6804361362010d84f480436098e06168064c2d94019305b50064c0324021b010f0086c14d4021b078b0086c1e1c021b01010086c26c4021b09e90086c131c0c2d010985b28042601aa010983b38042606be010981b0804260116010982e2804260fca010982ca8042606c6010981a7804260b6a010984738042600a60109802f8042600b20109808680426021e0109829a80426021207868087c2d94021f07e30087c1f84021f09cd0087c213c021f08510087c14c4021f08ef0087c152c021f08ff0087c032c106d010d85b2804360fc6010d83f0804360b6a010d806e804360212010d84e680436109e010d8298804360a9605868084c1e2c021308c903c64037616ce00dd82c380df20193037b0064c0da4019303730064c23bc019308ff0064c032c0193082505214028e16ca00a3829d8028e0a7a00a380058028e0fa600a3800a8028e03ba00a380ef8028e046a00a381128028e046200a3818f8028e0b8a00a383f28028e0ece00a3848b8028e009a00a382ca8028e06c200a381af8028e06c600a380008028e035e00a381a78028e083200a381ac8028e00d600a384a48028e0a9e00a384a28028e14aa00a384a58028e0f5a00a382da8028e067600a381598028e014600c9819a803260a0200c984758032601aa00c984618032601ba00c982a18032611ce00c9828880326052a00c980298032600be00c9802c80326067a00c983bc80326141e00c9804680326021200c982a080326022200c983ca80326012600c980ce80326034a00c980648043611fe010d805780436062e010d843a8043606a2010d80868043e034206b28086c1f94021b05c50086c0d1c021b01210086c04e4021b08a30086c23140ce5010985b280426008601098511804260f0e00a0806ec035401bb033b006ec171401bb07e5006ec165401bb01af006ec1eb401bb0355006ec048c01bb0117006ec197401bb01a3006ec059c01bb04ab006ec045401bb06b3006ec150401bb0129006ec189c01bb062b006ec13740a8d00a3819d8028e0a7600a3829e8028e001600a383e98028e002a00a380ea8028e03ba00a380ec8028e03be00a3811a8028e046200a3818f8028e0b8a00a383f28028e0ece00a3848b8028e009a00a382ca8028e000200a380d78028e083200a380358028e128a00a384a48028e14aa00a381b08028e06be00a383d68028e0efe00a385248028e025e00a3814c8028e052600a3812a8028e04a600a382a18028e0ef200a382088028e08a600a384ae8028e14d200a384518028e014600dd827580376028e00868051c06bc014700530051c017c014701ef0051c042401470b530051c0d9c014703710051c007c014709670051c05c410b10015829d800560a7a001582e2800560fca001583b380056122e00158026800560b2a001581b08005606be001581b1800560002001580d7800560016001583e980056128a001584a48005614aa001583d680056002a00a3803f8028e014600dd82a18037608a600dd806e80436021a010f83458043e0c6e010f819f8043e0676010f80878044e0efe011385248044e019e011384598044e0526011380c18044e02fe011380c28044e0ef2011384928044e0dbe011383788044e084a00c88087c2d94021f033f0087c114c021f053b0087c14f4021f05c50087c1f94021f09170087c1654021f01af0087c1064021f0a550087c0d84021f035f0087c16d4021f03350087c1f64021f08eb0087c1e5c021f00d50087c048c021f01170087c059c021f01850087c058c021f06b30087c1b5c021f07df0087c10bc021f04330087c023c0191010d85b28043601ba010d829d804360a7a010d82e2804360f5a010d8051804360a86010d800a8043600b2010d802e8043600be010d8029804360fca010d83b380436122e010d8026804360b2a010d800080436035e010d8005804360fa6010d8035804361292010d82a780436128a010d852a8043606c2010d82da80436066e010d807f80436021a010f819d8043e049a010f83c18043e1492010f80918043e022e010f801a8043e0346010f80b38043e022a010f83598043e0a82010f80948043e0436010f84f68043e0a8e010f83158043e0c52010f82558043e05da04a48086c2d94021b07670086c14ec021b053d0086c002c021b07d30086c03fc021b03370086c0374021b00010086c1714021b07ad0086c028c021b05430086c114c021b00150086c1f94021b09170086c0134021b05950086c06bc021b04190086c01ac021b09450086c2524021b0a550086c0d84021b05b50086c205c021b06450086c1dfc021b0a490086c0cfc021b012f0086c093c021b02510086c165c021b01ef0086c0694021b01830086c0454021b06b30086c1504021b011f0086c086c021b09ed0086c228c021b062b0086c18a4021b02df0086c12f4094900dd85b2803760a7600dd829e803760b8a00dd83d680376014600dd82a180376002a00dd803f80376000200dd80d780376001600dd83e980376083200dd8035803760ece00dd84a280376122e00dd84a48037614aa00dd82da803760bca00dd801380376007a05408051c2d94014700150051c01640147005d0051c017c0147053b0051c14f4014705c50051c1f94014707670051c245c0147004d0051c1654014703610051c0d7c014703630051c0004014701af0051c002c014707d30051c10640147006b0051c251401470a550051c252c014707ad0051c1f8c014707e10051c16d4014704990051c028c01bb00c5006ec0cdc01bb00ff006ec043401bb0335006ec205c01bb08eb006ec0d0401bb05e5006ec174401bb008b006ec150401bb00dd0087c2ab4021f019d0087c23fc021f05870087c152c021f05310087c2734021f078b0087c229c0f19) (ReplayFast.packedGroup 3 0x10d80bf804360a960a928017c00bc06f90109822980426035e010983b38042606c2010980d080426030601098013804261166010984b380426067e010981b88042606e6010982738042608ea0936806ac04bc01ab01af006ac0d3c01ab0419006ac0d6401ab08e9006ac13ac01ab0543006ac051c01ab04110043403260a7600c9829e803260b8a00c983f2803260ece00c9848b803260b2a00c980d780326083200c981ac8032600d600c984a280326129200c9852a80326129600c981b08032606be00c983d680326066a00c982808032611d600c9806a80326118600c98084803260a8600c9820880326105a00c98064804361142010d80a38021a01930b650064c0354019307670064c0d7c0193))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3630017c06bc005f07e30017c1f84005f04530017c0424005f06b30017c047c005f002f0085c04340217010b0087c0dec021f078d0087c0dcc021f08ef0087c2734021f09670087c14c4021f017f0087c152c1525010d85b280436019e010d80d7804360fc6010d83f0804360f16010d81bc8043606e2010d84e68043611de010d84b3804360a62) (ReplayFast.packedGroup 1 0x17c2d94005f00cf0017c04bc005f07670017c2a5c005f053d0017c1714005f07e50017c1654005f03610017c0d7c005f))))
def a19 : List (Nat × Nat) := [(10,0xcbe10006082800e2041), (23,0xd120e407083601a80c906082e016009e04e024010807d03c81c40c8054027813408203e01700b0050010), (81,0xcbe10006c83040e2041), (100,0x197c19a0c105f02e016009e04e026012007d038813c082020), (106,0x1dac18207d03881b809e04d02080f8060020), (110,0xae04f024010804f017004001e004), (134,0xd620ce054027813809004201f40e8071037015009e04d02080a0020004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5470017c133c005f01690017c19cc005f0351036c4006e0b8a001b83d68006e06b2001b82da8006e050e001b80168006e1506001b82a08006e03ba001b811a8006e0ece001b82808006e0a86001b84be8006e0822001b82298006e0ef6001b80758006e0696096a8007c1714001f07ad0007c0d64001f05b50007c0a1c001f002d0007c2a0c001f01dd0007c08d4001f07670007c1404001f06330007c2d5c001f034b0007c150c001f097d0007c25ac0ef5000585b280016050e000583b3800160a02000581b0800160a7a000582da800160f02000582f18001613ae00058081800160df2000580028003e046a000f83198003e16ae000f83188003e04c6000f859d8184a000b0b650002c178c000b06370002c1a2c000b082f0002c1974000b02610002c12a404f5000385b28000e0a760003829e8000e002a000383f98000e0016000383e98000e0002000381ac8000e00d6000383b38000e128a0003848b8000e12920003852a8000e1296000381b08000e0b6a000385248000e051a00038001800160f020005800d800160bc6000584eb80016046a0005808382df200070b650001c000c000b028d0002c1dfc000b03590002c14f4000b05c50002c1eb4000b05b50002c003c000b05e50002c2df4000b002d0002c18dc000b00050017c0a64005f01ad02a1400b6138e002d8112800b6046a002d8443800b60c56002d8318800b6099209b48002c2d94000b05b50002c271c000b05e50002c0a34000b04190002c1d9c000b03610002c18dc000b068b0002c0014005b04bd0016c088c0c51000f81ac8003e0a7a000f82e28003e0f5a000f82a08003e1506000f81468003e0832000f83b38003e06c2000f829e8003e0b8a000f83d68003e0fca000f82da8003e0b1a000f83ca8003e155a000f80cb8003e033e000f80d18003e003a000f8007800b6063e002d8118800b6046a002d8043800b61512002d82088150a003b05c5000ec1eb4003b033b000ec0a64003b0293000ec150c003b0779000ec1044003b0453000ec05440dbd000f85b28003e0f2a000f85568003e034a000f82a68003e06be000f82e28003e0f5a000f82da8003e106a000f831b8003e0972000f83bd8003e02d6000f849f8003e0a86000f824c8031200070b650001c0a340007077f0001c1064000703590001c14f40007054d0001c1d9c000703610001c0d7c000705c50001c1eb4000707e50001c16d4000703290001c02140007001b0001c000c001f00050007c23c4001f08350007c18dc001f05410007c0d04001f04b90007c1634001f0aad0007c1dec001f01a50007c1784001f016b0007c0d2c001f093f0007c25c40a8500058146800160b8a000583d6800161346000583f2800160b6a0005814c80016052600058129800160a86000583bc800160b4a000583188001608a60005826a80016138e000584da800160a820005808880016068a000580d2824aa000707670001c0d840007035f0001c0d8c000700830001c0214000703290001c0a3400070a970001c1064000703590001c1714000707ad0001c16d4000702310001c077c000701d90001c0774000701d50001c0074000700030002c0144000b005b0002c015c000b00050007c217c001f06330007c18c4001f05430007c0d2c001f02b90007c114c001f09b50007c0b24001f03b10007c0e74001f09770007c05cc10c1000585b2800160b8a000583d6800160b6a000584e38001613d6000582a0800160766000581cf8001607860005850b800160f2a0005807b80016000a000f800782b22003b028d000ec0254003b02c1000ec271c003b09eb000ec1694003b07eb000ec1354003b09df000ec24cc003b01e304da4006e16ca001b81468006e0a7a001b82da8006e0f02001b82f18006e13ae001b84fa8006e16fa001b815c8006e0492001b84da8006e04ba027a8001c01fc000700830001c0ca4000707670001c2a5c000704190001c0d840007035f0001c16d4000703630001c00740007004f0001c01540007001b0001c213c000708ef00014006e0a6a001b83c68006e0f0e001b855f8006e13d6001b81648006e0c62001b815c826d200070b650001c1f8c000707e10001c27340007084d0001c2144000705310001c03dc000703f70001c152c000705870001c2b24000708370001c000c0037002d000dc16dc003707e7000dc006c0d41001d85b2800760fc6001d83f0800760f16001d81bc8007606ce001d81b880076139a001d84778007601ee001d81fb800760a62001d82a5800760b0e001d856480076106e001d805b800760162001d8001800760196001d82db80076018e001d800d8007607be0994800ac2d94002b053b000ac14f4002b000b000ac1f4c002b0001000ac01ac002b0767000ac2514002b0917000ac2524002b0a55000ac252c002b0361000ac0d7c002b05c5000ac1eb4002b07e5000ac1f8c002b07e1000ac06bc002b004d000ac0d8c002b0595000ac0054003b031f000ec08c4003b0225000ec08d4003b022b000ec077c003b01d9000ec0774003b01d5000ec028c003b00c9000ec1dfc003b0a49000ec2a5c003b012f000ec033c003b00d5000ec014c003b005f000ec0174003b0059000ec00bc003b0543000ec0074021303470084c0b0c0213099d0084c1e2c021303790084c052c021309cd0084c23bc02130a930084c14c40a95001d85b2800760b8a001d83d68007601aa001d802e8007600be001d8029800760ece001d854b8007606c2001d81af8007606c6001d80d7800760b6a001d8337800760c5e001d82468007608fe001d81a880076021a001d8282800760cfa001d8269800760622001d84ec80076136a001d800e804260202010980f680426157a010982d48042609aa0109826b8042608ca0109851180426145601098106804260a82010981c5804260f2a08d6800ec0164003b005f000ec01fc003b01af000ec0d3c003b0b21000ec0dec003b0369000ec0dcc003b0a6f000ec259c003b03f7000ec17b4003b0171000ec00740d41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7670007c0d84001f07ad0007c1f94001f05b50007c00b4001f05410007c2a0c001f058d0007c1e54001f0aad0007c062c001f01970007c068c001f01a50007c003c003709eb000dc006c009b002f0026c0094009b0b790026c18d4009b09b50026c0afc009b05ff0026c137c009b004d0027c139c009f033f0027c1f64009f026f0027c1e5c009f060d0027c05ac009f06d70027c2a34009f04010027c1024009f03510027c1244009f00870027c1e7c009f0ac70027c0b74009f0ac30027c20ec009f069d0027c0c6c1609004d85b280136056a004d8288801360cea004d83358013608ca004d8303801360e0a004d82ec82242005f07e50017c16d4005f034b0017c1354005f02d30017c26d4005f) (ReplayFast.packedGroup 2 0x6e0832001b85638006e01c2001b85618006e02da001b80328006e00ce001b80108006e0096037c8007c2d94001f01dd0007c0764001f06ff0007c0754001f01df0007c08ac001f02350007c0894001f02310007c0c7c001f02870007c1064001f03590007c1714001f054f0007c1534001f))))
def a20 : List (Nat × Nat) := [(1,0x65f0800330182041), (2,0x1a242000f107203841a80cd060821009c041), (7,0x6b108003c41c80e106f035019a0c105082100fa06402a013c08203e), (10,0x65f08003040e2041), (13,0x4e81740ae05602a013c09c04801fc0fa04101f00c8062027), (14,0x1ac42f00e106c835019208003f81f40a8041), (23,0xe5a6b10be04001f20f107783b41c80b804001fc0fa03c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa390002c14fc000b07d30002c150c000b04110002c114c000b00030002c216c000b075f0002c2934000b08eb0002c05ac127d000380a88000e104e000383d48000e01de05188000c2d940003006b0000c1d9c000309170000c14ec0003053d0000c1714000309490000c153c000309450000c29540003094b0000c0d840003035f0000c1eb4000307e50000c16d4000300010001c0d64000704190001c002c000707d30001c0054000707f30001c000c000b03350002c1404000b02870002c23ac000b008b0002c0014001f03630007c003c0037001b000fc150c003f0499000fc2c9c003f082f000fc2a14003f080f000fc1504003f0a83000fc0d04003f058d000fc0454003f00c5000fc0624003f018d000fc0694003f033b000fc1444003f0295000fc0cf4003f0779000fc0234003f004b000fc2d5c003f09eb000fc00bc003f0b79000fc18d4003f09b5000fc228c003f0347000fc0afc003f0349000fc0554003f074f000fc0134003f074b000fc027c003f004f000fc201c003f0041000fc1e1c003f0535000fc007c00ab0a03002ac211400ab0849002ac2b9400ab0587041b4007e003e0055839380eaa00830b650020c055400830041002ac1e2c00ab0055002bc211400af0849002bc282400af0ae5002bc1e6411250055800f801560e4e03a68028c0e7400a3001f01e04013e1296004f830f8013a00970b650025c14ec0097053d0025c16d4009707670025c252c00970a550025c2524009709170025c25140097006b0025c00040097000b0025c1f4c009700150025c1fcc009700030025c0d840097035f0025c0cd4009708eb0025c003c009702870025c1714009707ad0025c00140097001b0025c150c0097082f0025c1064009704990025c0d6400970b270025c2a0c009707e50025c15040097058d0025c0314009705110025c12fc0097033d0025c0ab4009702950025c0cec009701150025c0694009701910025c065c009703410025c203c00970a850025c0d8c009705010025c153c009703290025c08a4009701f70025c07fc009701fd0025c07e40097061f0025c013c009705470025c27dc009701690025c012c00a306470028c0d2c00a306d90028c100400a300870028c2bbc00a305350028c1e2c00a3078d0028c26040f0d004f81b08013e06be004f84758013e14aa004f829d8013e0a7a004f84a28013e0ef2004f80468013e122e004f82e28013e1292004f83f28013e0b1a004f80458013e1296004f82628013e0692004f84518013e0af6004f80268013e013a004f806b8013e02aa004f83a58013e0632004f83a78013e0646004f81f38013e009e005182db801460a4600518189801460d06061c8027c2d94009f07e30027c1f84009f0b670027c152c009f00410027c14c4009f078b04e640136033a004d848b801360a76004d829e801360b8a004d84a4801360fca004d82c6801360182004d80578036a009701a50025c0624009709170025c14ec0097053d0025c1714009709490025c1f940097058d0025c0d840097035f0025c23ac009704190025c153c009705b50025c26d4009705470025c133c009701690025c19cc0097048f0025c0d440097068f0025c1b640097012d0025c024c0097078d0025c035c0097009f0025c21340097072701b94008608ce0021827081c2a00370b65000dc0a1c00370767000dc0d840037053d000dc1714003707ad000dc16d40037001b0010c009c004300370010c18dc0043068b0010c15040043026d0010c1f64004309c70010c18cc004304ab0010c088c0c55001b85b28006e08a6001b82088006e035a001b81438006e0832001b83b38006e06c2001b82e28006e0f5a001b82da8006e0346001b80d28006e0ebe001b81a98006e0022001b82a08006e0bca001b84e38006e0b9a001b83158006e0cd2001b81368006e044600248008c2d94002305b50008c0544002308270008c1de4002305190008c0cfc002308350008c129c0d15000f85b28003e000a000f81438003e0832000f81ac8003e0a7a000f82e28003e0f5a000f83f28003e0b6a000f811a8003e001e001181a0800460bca001182a0800461506001182c680046155a001180d180046034a001180088006e0a86001b82088006e08a6001b83af8006e01d6001b84138006e069606d88008c2d940023053d0008c00140023000f0008c0d04002305c50008c1f94002307ad0008c16d4002305e50008c15040023058d0008c0d6400230a830008c2ab4002301a50008c0674002301950008c061c002301970008c0abc002302b30008c0774002301d90008c1bfc002301d50008c077c0023022b0008c08d4002302250008c08c40023031f0008c1d9c002303610008c0d7c002303630008c022c002302870008c10640023054f0008c2d5c0023002f0008c26e4002309eb0008c15e400230b790008c0d1c002302bf0008c27dc002305ff0008c228c002303490008c137c0023008f0008c19d4002303150008c00840023079f0008c12340023047f0008c1f34002306070008c1154002304650008c1c3c00230b050008c00b400230011000dc17b40037040b000dc055c00370087000dc1d3c003700e1000dc0fec0035001185b28004601ae00118563800460eba0011840180046010e001180088012e081a0a168016c17d40409002185b280086011e002181a380086033a002180ca80086032e0021829e800860b8a002183d68008606b200218541800860a82002181a0800860ece002181b08008606be002181b18008601160021819a800860fc6002183f0800860b6a002181a98008605c200218258800860e9e00218252800860ef20021838a8008606460021819e800860bea0021846f800860042002d83e6800b613aa002d823d800b6061e002d8103800b60632002d83a5800b60136002d8060800b601b6002d81f9800b60ade06548010c106400430a8d0010c12440043032b0010c006c004300870010c103c0043040d0010c0e7c004303950010c0e8c0043039d0010c220c0719) (ReplayFast.packedGroup 3 0x53f000ac10640079000b82088002e0a76000b829e8002e0b8a000b80028002e1546000b80d28002e0346000b80008002e06ba000b83b38002e06c2000b81af8002e0f5a000b8005800560a820015817f800560a7e0015822980056001e00158438823aa001f00f304594002e0a76000b829e8002e0b8a000b80028002e1546000b80d08002e033e000b80008002e06ba000b83b38002e122e000b852a8002e0fca000b83d38002e0f8e007c8002c0694000b01a30002c0004000b02370002c08e4000b02270002c08cc000b035d0002c1d9c000b09450002c245c000b0a550002c0d84000b035f0002c14ec000b053d0002c1714000b07ad0002c0d3c000b03050002c0c34000b03090002c29f4000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x580028002e1546000b8005800560a86001582d080056060200158185800560a82001583e9800560f4e0015848a80056000e0015804180056017a0015827d8005601e608ea8005c14ec0017053d0005c1714001700050005c2a8c001700010005c0d74001707670005c1eb4001704110005c002c002b07d3000ac0c0c002b0307000ac1504002b) (ReplayFast.packedGroup 1 0x580008001606ba000583b38001614aa000581b08001606be0005829d800160a7a000582e2800160f5a000580cf800160342))))
def a21 : List (Nat × Nat) := [(0,0x32f8400182041), (1,0x1ac42f80d403f81f40f207703201840a803c), (2,0x32f85fc182041), (7,0xbe02000fa074038818409a041), (8,0x35887142f810007883841a80d005001fc0fa07903b81900a803c), (16,0xef05702b015608d), (22,0x7141ec0be05c02dc1640a6), (40,0x5602a013c09802b80b0050017)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x53d000ac1f4c002b0767000ac2454002b034f000ac2954002b0917000ac01ac002b0001000ac0014002b000b000ac1044002b0355000ac08dc002b0239000ac089c002b035d000ac2514002b0949000ac252c002b0361000ac0d7c002b07e5000ac1714002b05b5000ac0d64002b0419000ac114c002b0073000ac1a1c002b0781000ac270c002b050b000ac00540037001b000fc1e0c003f08eb000fc1404003f0a25000fc003c003f00f3000fc04bc003f017b000fc060c003f017d000fc0614003f06f1000fc1de4003f07a9000fc128c003f042d000fc193c003f06bd000fc0c54003f002f000fc228c003f001f001ac1754006b0a3b001ac01a4006b003f007a400be023e002f82eb800be087e06b2800fc2d94003f023d000fc1d9c003f0501000fc16d4003f09c3000fc0d84003f07e5000fc1714003f07ed000fc228c003f0349000fc1754003f00bf000fc287c003f024f000fc094403dd001b85b28006e0a76001b829e8006e0ece001b852a8006e122e001b80358006e0002001b80028006e0016001b80398006e0f02001b82298006e0832001b848a8006e0822001b811b8006e0472001b81138006e128a001b84a48006e1296001b81b08006e0b6a001b81988006e10e2001b80728006e0246001b85248006e02be001b80b38006e02ca001b80b08006e10d2001b80448006e01a6001b80558006e0036001f851d8007e0a2a001f84068007e00a6001f801a8007e141e001f850c8007e14520774800dc2d94003707e5000dc1714003705b5000dc020c00370063000dc13f400370535000dc1e340037059b000dc28640f0d001585b2800560a760015829e800560ece0015852a80056122e001580358005600020015800280056001600158039800560f020015822980056122a0015820880056046e0015811c80056044e001581ae80056128a001584a4800561296001581b0800560fca001582e2800560b6a0015800a8006e0b36001b800d8007e0662001f84388007e01ca001f80918007e1492001f80b38007e02ca001f80b08007e0da2001f84348007e0112001f80318007e0f1a001f829a8007e14320786800dc2d940037053b000dc14f400370767000dc295400370917000dc01ac00370001000dc00140037000b000dc01cc00370781000dc114c00370419000dc245400370355000dc0d7400370945000dc25240037094b000dc0d840037035f000dc16d400370783000dc23ac00370a25000dc003c003700f3000dc04bc0037081b000dc060c00370181000dc1b3c00370083000dc02d400370a4d000dc13bc003700cd000dc038c003702450139400560a760015829e800560ece0015852a80056122e0015803580056000200158002800560016001582298005608320015848a8005606c2001581af80056005600158475800561102001580418206a0017035d0005c1714001707ad0005c1f94001705430005c1684001703010005c0c24001700bb0005c150400170aa30005c1f1c0171) (ReplayFast.packedGroup 4 0x8a3000fc17b4003f033b000fc08f4003f04b3000fc0ae4003f0731000fc21ac003f0203000fc1904003f01eb000fc11f4003f05ef03084006e16ca001b83b38006e06c2001b84a48006e1296001b829d8006e0a7a001b800a8006e0fe6001b84a28006e14aa001b848b8006e00d6001b80008006e000a001b83e98006e0016001b851c8006e006e001b83c08006e0b86001b82e28006e0f5a001b81828006e0a7e001b83d38006e06ba001b80388006e069a001b82088006e06be001b83f28006e0b6a001b800d8007e0662001f82808007e145e001f84758007e016a001f80798007e16f6001f82788007e02a2001f80a78007e0ef2001f83f68007e1146001f811e8007e069200be800dc1d9c00370361000dc25240037094b000dc14ec0037053d000dc0054003707f3000dc251400370a55000dc245c0037006b000dc000400370005000dc1f4c0037000b000dc28e400370037000dc1e04003705c3000dc1714003707ad000dc0c140037053f000dc1e9c0037035d000dc01c40037034d000dc08e400370233000dc08dc00370227000dc29f400370411000dc0d540037022d000dc16d400370783000dc292400370aa7000dc02d401550015829d800560a7a001583b38005614aa0015848b8005600d60015800080056000a001583e9800560016001581ae80056128a001582e2800560f5a001583f280056002a001b829f8006e05fe001b82a08006e0f4e001b83e3801c2002b0b65000ac14ec002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x79001ac0dbc006b0473001ac20ac12f5001f800d8007e0ece001f81b08007e1292001f84a58007e0a76001f829e8007e002a001f83f98007e128a001f852a8007e122e001f80358007e0002001f80028007e0fa6001f80058007e1472001f801b8007e0f02001f82e18007e0b8a001f83d68007e060a001f829f8007e0f4e001f81ae8007e00e2001f81a68007e0472001f81198007e046e001f81138007e14fa001f82088007e06be001f82da8007e0662001f84758007e003e0035805a80332003f00f3000fc1e9c003f0071000fc0d34003f07e5000fc1714003f0b7b000fc24fc003f04f1000fc2b14003f0b4f000fc0604003f0353000fc0544003f014f000fc0364003f06cd000fc1de4003f) (ReplayFast.packedGroup 2 0x37006b000dc0014003707d3000dc002c00370a39000dc00dc00370781000dc08e400370233000dc08dc00370227000dc29f4003707a7000dc104400370355000dc08b40037035d000dc0d84003705b5000dc006c003f04f9000fc007c006707830019c292400670aa70019c00fc006700390019c00cc006b))))
def a22 : List (Nat × Nat) := [(5,0xd621c50bf040418207803201840a803e), (10,0x65f07003040e2041), (13,0xed66b1344997c38a10107883901c00d4060824812007d03801900a8041), (23,0x2f017004001f40f2071036019c0a0038)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1504 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1504 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1504 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1504 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1504 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1504 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1504 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1504 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1504 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1504 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1504 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1504 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1504 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1504 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1504 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1504 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1504 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1504 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1504 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1504 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1504 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1504 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1504 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1504 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1504 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1504 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1504 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1504 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1504 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1504 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1504 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1504 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1504 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1504 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1504 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1504 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1504 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1504 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1504 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1504 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1504 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1504 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1504 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1504 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1504 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1504 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1504 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1504 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1504 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1504 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1504 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1504 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1504 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1504 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1504 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1504 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1504 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1504 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1504 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1504 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1504 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1504 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1504 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1504 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1504 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1504 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1504 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1504 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1504 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1504 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1504 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1504 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1504 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1504 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1504 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1504 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1504 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1504 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1504 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1504 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1504 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1504 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1504 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1504 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1504 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1504 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1504 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1504 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1504 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1504 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1504 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1504 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1504 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1504 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1504 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1504 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1504 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1504 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1504 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1504 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1504 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1504 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1504 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1504 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1504 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1504 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1504 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1504 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1504 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1504 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1504 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1504 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1504 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1504 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1504 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1504 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1504 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1504 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1504 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1504 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1504 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1504 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1504 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1504 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1504 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1504 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1504 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1504 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1504 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1504 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1504 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1504 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1504 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1504 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1504 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1504 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1504 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1504 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 24, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1504 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8856) : outRef i%2≠0 → outRef i/2<1504 ∧ newAt (outRef i/2)=i := by
  by_cases he0_69 : i<4416
  · by_cases he0_34 : i<2176
    · by_cases he0_17 : i<1088
      · by_cases he0_8 : i<512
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
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
        · by_cases he8_12 : i<768
          · by_cases he8_10 : i<640
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
          · by_cases he12_14 : i<896
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · by_cases he15_16 : i<1024
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
      · by_cases he17_25 : i<1600
        · by_cases he17_21 : i<1344
          · by_cases he17_19 : i<1216
            · by_cases he17_18 : i<1152
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
          · by_cases he21_23 : i<1472
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_29 : i<1856
          · by_cases he25_27 : i<1728
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
          · by_cases he29_31 : i<1984
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · by_cases he32_33 : i<2112
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
    · by_cases he34_51 : i<3264
      · by_cases he34_42 : i<2688
        · by_cases he34_38 : i<2432
          · by_cases he34_36 : i<2304
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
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
        · by_cases he42_46 : i<2944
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
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
          · by_cases he46_48 : i<3072
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
      · by_cases he51_60 : i<3840
        · by_cases he51_55 : i<3520
          · by_cases he51_53 : i<3392
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
          · by_cases he55_57 : i<3648
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
        · by_cases he60_64 : i<4096
          · by_cases he60_62 : i<3968
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
          · by_cases he64_66 : i<4224
            · by_cases he64_65 : i<4160
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · by_cases he67_68 : i<4352
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
  · by_cases he69_104 : i<6656
    · by_cases he69_86 : i<5504
      · by_cases he69_77 : i<4928
        · by_cases he69_73 : i<4672
          · by_cases he69_71 : i<4544
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
        · by_cases he77_81 : i<5184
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
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
          · by_cases he81_83 : i<5312
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
            · by_cases he83_84 : i<5376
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
      · by_cases he86_95 : i<6080
        · by_cases he86_90 : i<5760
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
    · by_cases he104_121 : i<7744
      · by_cases he104_112 : i<7168
        · by_cases he104_108 : i<6912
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
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
        · by_cases he112_116 : i<7424
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
          · by_cases he116_118 : i<7552
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · by_cases he119_120 : i<7680
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
      · by_cases he121_130 : i<8320
        · by_cases he121_125 : i<8000
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
          · by_cases he125_127 : i<8128
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · by_cases he128_129 : i<8256
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
        · by_cases he130_134 : i<8576
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
          · by_cases he134_136 : i<8704
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · by_cases he137_138 : i<8832
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8856 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8856 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8856 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8856 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8856 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8856 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8856 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8856 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8856 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8856 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8856 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8856 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8856 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8856 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8856 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8856 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8856 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8856 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8856 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8856 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8856 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8856 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8856 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 32, newAt (1472+i.val)<8856 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1504) : newAt i<8856 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
