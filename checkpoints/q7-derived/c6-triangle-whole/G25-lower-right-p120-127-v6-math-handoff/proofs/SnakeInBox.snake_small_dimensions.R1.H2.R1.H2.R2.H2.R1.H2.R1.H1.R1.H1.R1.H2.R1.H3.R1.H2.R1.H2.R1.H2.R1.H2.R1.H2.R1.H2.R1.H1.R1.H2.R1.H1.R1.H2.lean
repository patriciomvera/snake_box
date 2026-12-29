import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x88561da88b21d90af42bc3d182bb3cf621387c4e1205e8e0a05e0e0805dce071760588161c5aa16a49001594bbf16ec5ba247891d15ccaab2aa859d23b61d72ef87d827082ad0aa82a8270c94c1f347ca05c07db05b47cf05ac7cb17685d7106c3400d1c28109f827a08ac233050c141 else (if page < 2 then 0x529c17f5279482040947b51e625c892a23f88621f64374c1e333cca732a8cb232d0bcc2f450982f5509e2f291e54250bda4294bcb48050974b80bd4427625389262174b8899d3c949a9273e24888f622e885a2091e607b117f0ef5182cfe63b645ea1840ee517c86053f3cec488f222d else 0x87890b657615da42d50cc575cffc5550ffb402155a5bdd55940195583c2cf0a3c514f93c3d6f43c454f75c362692f9cbf457195c82fdd5c92bb4aec554154b888c97225c497953b54e718c154718c862b538d5438a304101140447113625d895435f0b1d5060b0d503540824e51e8183)) else (if page < 4 then 0x65d198765d997561598d963618d450c14315b5176250c96d550d16d85d8d7645e3e2b88ade2b58aae29589b6263896e251891e23788821e58ada2b489b2262896a25088da21f4be530459f92f84c2172b8ace26b8986259893e21e486121a59697138aa229289aa260893a24488d221d else (if page < 5 then 0x6e01e546e51eae6de5e3c6e71edf6dede467a91b8d7a8dee07b75e006b75dff69c5a757759a6f7a099f867d5e7f774998b781190b77e1b2d6cfdb2073c5b386b49c1b732d9e86799cc76795c1865f98f763d5c1363d196e6b559d66b21a6d6979a6b6981a5a6961862671d9c6670997a else 0x83f613084c614784bdd6775b9d6675aa1487465d2374620cf72a5cb372a209e831dbbd6ef1bb6824dbb982f5ac0562958b57a55f157c15f357d95f269ea06569de060665599381559125259d714fe94014fed45f7cb1ee27529d507b8dd537b9df5472f12bd4ad52b14c391c946f5221))) else (if page < 9 then (if page < 7 then 0x13784cf12f44ab1258464504e05251b57ac5e917935dbd7655d217365c816db5a8968e59c155b53ed39d4d49268455d0d24028f553888dd133acbfa2be89db26087ed1de863c11483630b20254061010a810a043811e044812215e812a162811604b8131f347cc9efc8639ec37b3a0fb else (if page < 8 then 0x35e0d71355cd3b2e90ba22e80b992e44b7c2da0b5b2d40b432cccb212c38a932a40a8e2a24a7f29bca57292ca3f28c4a23284ca0327c48d5234c8d123248c3227088d220086f218885220f88111bf06fb1be46f51bc06d71b386c81afc6981a2867b1518545150c53c14cc52213ec4ed else 0x3be11df3741350372d16b3725168459d1663718dc01d8c2bf0ab028a05f415905562fb5e2d7875d6d7585d556c45b056bc5ad953c54e553254ad3db4f653d54f353c54eb92a14a71272469d1a1460517641dd073418d04940d10293f10f903e0cf693ac8eb03a84e9039e8e6f35fcd7c)) else (if page < 11 then (if page < 10 then 0x6f69bee6fc9bf17769f9b624188f774587661d5be767a99ca67219c563ed8f963718da635d89161a9868617985c637585f614963f5de0f525c9ce1d387d70c373d48b52296f3276567c543d677521c776594d6393fc4ade4d18ae53fc12cf2b8cfeb4b3496b3bec95a496c96a4784962 else 0x66d99aa4add2b64fe1e23822df666965fe94b69c3e569133446f12b46abd8cc821c3c2723c9a14ff60d8481a0926f6cde54db13726c1540d80cd4e17cfe19e867619c862e17c85c214384a6114612146a7445d057fc9d107addfb27429eb37ec5c9b7231f9e7269e5c7d45c937959f50) else (if page < 12 then 0x5dc97735dd96d158715a92a5c8d906f02da5c2d6ef59d553f5c9004e536978e5da141280813b75675faf4b1df4e475d7a85e862eb8baa2e98b9e2e68b962e48b8e2e28b862df8b7a2dc8b6e2da8b662d68b522d38b422ce8b362c98b222c58b122bd8af22ba0cec0345e511ee71114d9 else 0x7a61e1c5e161a057b4fdf606d1ca7fba014621d0d844053316831a0d191cbd968862ed01ed400574c64b1e59bdc01e596674ddbf96f99889774188e47092604e01f9066e59ac1d3074d53f95ff540149a4c7131b4d011633c90e0536f0dbb5a5969547450793f20eb4503d2c31d7c75e)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x70d18716ae1cdc3fd543a33557a07e640306bc8ae65ef9fcc5b71c5b5e34bef7a7e1a17fb5a273c013dc779912c4f7505a80414e06d21d3471acaac139d1ea14e50ff82ed3d447bdc515ba807813f0e3a5755bb180e17324d4534c7851cea728d38680bd5c16b70bab5f89e9e60310c2 else (if page < 15 then 0x70f208664c8203597dce682e1aac6ab432e76559646499919682991e764dd977c817af64d9a986a41aa05ec19468225e25787da3e68e17d45f45e998011f6765059b343798a18bd9216367922a4fc1bc113bd9cc01dd3564c5d25175049a37b3c3ec79a955584213946fd18502a648db else 0x4b4d8ff49387e849111080add8cf4fbc1cb11a56944cf13300ba83ea57e41fb368031d0c701fd07e833a064d36d4dbc3a90f0c3e457f1118444d1140fdda812285a8c61adf84500d93a64d19396f3dd2974a1d998085a18808a0257b5e15b74a995066ede116bf5a4f5a09fef7fb1c40)) else (if page < 17 then 0xac1c627280de33f650d425959a6711923f04d826f09b4dfb3cd47be26f41306845b072f5cfda4d8593d7661d754bf5a2450f579b7b44fdb71ed14570e1c087175d0364191c3676db345015fa080c602c7981880741193b77d58c46315e7c66d583366adcc362f58bb60755f836a588a else (if page < 18 then 0x1925cf4048535b8bd18c16410191678188b42892ef6a75cf801c9622620802b72d19bd8bdd35e62656dd457c5f9585835b71a5c7d76512fc76598a75c092c126061062f8501c5504fca3ad95ab5b4167650452c5474d07b59c527476f89ac05f82c17b702c94ff1a1b62918fc5184d98 else 0x5ff9e1643c1a2546fd4633f70a9b3035c5849787f15778cd260005de44f4cd7688de13498a08832816e757945d9867d0f7577db0d01c534e751d8816f007a62668b6a3374ca23368ca114193c66851a13386ce1a3d3c54871702be5d00f6b4d647f07e5461a74554be52fc6196210617))) else (if page < 22 then (if page < 20 then 0x5959bfa0819e9603d98fe51212075e6453d125c50d12b048120b89f32051c88729106c8350d8548984d00170ed1193065043a4ddc0b650db0fd47af436406c0fa43c510219dd3d28d994b792df0ec11ff0cc8bc83c70fd20f4c9616f1d2f007f93f7760429b3698fef3fb92193b1dc52 else (if page < 21 then 0x5b80f16082122b0c889a60fb83f40fe8f222b64edb42011ed0ca019b41f80634abcefe2f0cfd1062060c27dd09f3f74fcd17d05f31e5524a446dc5447989733774ee72ad0bd6177135c3c6533a3c8d2e944487b32f611dd4851305253cfe3178d55244fdbd84b011cb70e990156fd861 else 0x1784d94491942618d110a442440917a51e775fa0841f18ddf4b9101d76016471e741b65c015b818cc1a90e7c10d4ac98a54c7d38b4924dee193d4270f555b35915b5e0ca445105a020b0f80f561d44eef5bf59f07fd99e4043dc53192807d78b92d038fd1613c98e2343b458d028943b)) else (if page < 24 then (if page < 23 then 0x6765d0d0a091dc2031d5c7564be0403d239490432d6c2d98120385492370bad2a686443440d112bfd7b950bd7e844698033bb922c6f098f16c19d3a4234fd43f310ab6f7819a0c7c40e6c70cb54e710ec3bc9b0c1eb9c4205d11d9255cecb31f005a4280edc4fb5c43188c40072d864e else 0x4509d08334483136a8dae640d8fd023014947dd0da189c1c86bad3f333a9a9e6a9dc6c0cc5d7b0c81d7408444e03621c0747f864d5d81e2f70050d30420592047dd7d7781dcf510181f4244ad35008ed62f74f574f7d0842b7124017f43dd269d2e7177cfcb3b086127bb9c096138a9c) else (if page < 25 then 0x5ee18255f18bc06c557c0667980846c982c609d75e013182665a181301d507c5b297da012da866d697fa5eed8b275a17fb65a5811681d7f919b045475a57fd758d7b35f9c7ab64f9924674da7277b94153c11c4543f53f90fb41923c3099547ad35f437135d842cdd25c6d1561791707 else 0x22fc7158cab32b8caf06782f8334ccd95aa4cdb6c9587c33583fc32b09ab5efccd443d5bc83341b1342691f660298152564466)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x61ca36c446819f02808238db236c8db17318db12308db236c8db05200dc530322c236c02cc1c6514c96f8db135e6e205165904d086eb0091343168911cc526143451d510e36c405a36c7305b04388866b410c36f76c006212457f150bcd04347545b144028d000057717d0cd61248851 else (if page < 2 then 0x8db236c8db236c8db236c4eb963f227d62042fd0bb8db0d0e8db03ac68d1d600ce1a58622d1c7076e36c261236c8db1a99343c81933e183f33650653a2e36c8db05f64cc636c8db13502fce36c8db1304733e36c8db12508db0bf44381c3e0eaca720ea51308db131d4cad17250c90cd else 0x8db236c8db236c6e4e36c6eae36c8db236c8db236c8db1d818db236c8db236c8db1d9851515588db236c8db12338db236c8db236c8db236c8db10c68db236c8db10bc224a36c8db236c240236c8db236c8db236c8db236c8db236c8db236c8db1ca28db13258db066f8db124b8db236c)) else (if page < 4 then 0x446d4448db136c8db236c8db236c8db236c33ee36c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c016636c514a36c8db236c8db236c8db236c8db236c8db236c else (if page < 5 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db0f348db236c8db236c8db236c8db1d848db236c8db01cd8db236c8db236c8db0ce08db0d1c4008cdf8db236c8db236c8db236c8db236c8db236c8db236c8db1b848db236c8db236c3d2e36c447236c8db236c8db236c8db236c else 0x8db236c8db236c8db0500793a36c449636c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db07708db17c78db236c400e36c8db236c8db236c8db236c8db236c275e36c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db18d5))) else (if page < 9 then (if page < 7 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c6dcd1335f2236c8db236c8db236c105236c else (if page < 8 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c515d31f8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c)) else (if page < 11 then (if page < 10 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c) else (if page < 12 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c334a36c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c4c0236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else (if page < 15 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c)) else (if page < 17 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else (if page < 18 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c))) else (if page < 22 then (if page < 20 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else (if page < 21 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c)) else (if page < 24 then (if page < 23 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c) else (if page < 25 then 0x8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c130236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c else 0x236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c8db236c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x97847e5e1119684a65a111d603b015802f580bc05600bd603b01780afb01780ac017d80bc05a02b94847e52119ce037017809f7017809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809f08104042011c202100c804608084032011c202100e80460808403a0118202100e8066100e80640238408202100fe1010807c0230404201f008e1010807c0330404201f00cc201f00c80470808403e01d8202100f8076100f80740230807c03a0198f8446080fc04201fbe02100f805e100f80740376c07601b005f601f00d802fb00e806c017d807c03a01bc20590108066c80840320178403e01900bd701b805c00f5c06e01f00bee01f00b801eb80dc032017dc032017003ee01f00c805f08144042011820310108046100f804401f0807402200d9a02d0088036680b401a00bb403a00d005da011006802e100c804401324052011004d2019004801e48044012007,0xac00aaa0a940a7e0a680a3a0a0c09de09b10984096e0958092a08fd08cf08a208740847081a07ec07be079007620734070606d906ab067d064f062105f305c60598056a053d051004fa04cc049e04710443041603e903bc038e03600333030502d702aa027c024f022201f401c60199016c013e011000e300b60089005b002e0000) else (if page < 2 then (0x19c0ae04f023cf024811c00f9c09e049023e2815409a045c5024811400b8a0650248117140aa049022d0427741097d0425b4108fd0423340060020008203e01e00e006140060020008203c01c00c004182081020808704082031010e08104072021c102080f40438204101f8087f80fc05e01ffe03f01b807ff80fc06e02ffe03f01d807ff80fc07602ffc07602f00fff01f80ec06ff80ec06e02ffe04101f807ff810407e02f8203f017807ff810407e0378203f01b80bff810407e03b8203f01d807e080fc07602f9d84de7612f9d847ff81ec07e03b9d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401af603b015806e6e12f9b84b66e1299b847e6e11d9b02d807c03801b80c804c0169b02d80ec03e01c00dc064016e2031014804788104062029e203101680478810406202de203101680a7101680a4023c406202f008f101880bc053880bc052011c405e02d008c101880bc05b880bc05a0299784b65e129,0xb950b670b390b0b0adc0aad0a7e0a4f0a390a230a0d09f709e1097d091908ea08bb088c085d082e080007d207a407760748071b06ed06c0069206640636060805da05ac057e0550053a0524050e04e0047c041803b403860370035a0344032e031802b40250022201f401c60198016a013d010f00e100b400870059002c00160000) else (0x171088ff037813c05ffc0de067027ff03781ac09fc40de04f017ff03881bc05fc40de067027fd036813405bf40da065026f1036813405bf40e206d016fd03881b409bf40e206d032fd03681ac09bc40da06b016f103681ac09be40d2049014f10348124053e40e2069014f903881a4093e40d2065014f903881a40cbe40d2067014f9034819c093e40e2069033d84283fc0be04f00fff02f815c03ffc0be057027ff02f816c09ffc0c205f00fff030817c09ff40ba04d00ee102e813403bf40c205d026e102e816c09b59090f902c8124033840b204900cf902c8154033e40b2057024f10308144093c40a204d008f1030814409bc40a204f008d10278124023c40a204f024f1028813c09b4f0a6d380dc05e028013c0940460076781bc09e00fcf027811c01f9e051027803e9a13ba684df6813408a00dd604f025802f5816c09a04b9e04d025802f5813c09a04bb604f026812f4812408a009d205902481173813c08e007,0xb290b130ae50ab70a890a5b0a2d09ff09d109a309750947091908eb08bd088f08610833080507d707a9077b074d071f06f106c306ad067f0651062305f505c70599056b053d050f04e104cb049d046f0441041303e503b70389035b032d02ff02d102bb0257022801f901ca01b4019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x508264122089c90548264113920990488226a4132091044cc8244112085c904c822410f52099044821e64122089043c081e40e20418103e81c40830207d0388186040fa079038c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84defe12fbf84b6fe129bf847efe111be85e6fa171be8506fa13bbe84defa12fbe84a6fa11ffe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfe07d03d80eff81f40f606bbc85c6f2141bc84eef2137bc84bef211ffe07703380dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88506e213bb884bee212db884a6e211f,0x84b081c07ed07be078f07600731070206d306a406750646061705e805b9058a055b052c04fd04ce04b804a2048c04760460044a0434041e040803f203dc03c603b0039a0384036e03580342032c0316030002d202a402760248021a01ec01d601c001aa0194017e0168013a010c00de00b0009a0084006e00580042002c00160000) else (if page < 5 then (0xf105882a4123e20c105882a7c41620ad048f883041620adb105682a4123820b105682a7c41620af048f883041620afb105782a4123820b105782a7c41620af056d882bc15a091c105882bc15be20ef05882bf0417e0b1057df82bc1560a7b105782ac11f620af055829fb415a0a5046f682c415a08ded05882b414b5a0ab0528237b41620ad055dd82bc15608baf05682ac117760af05682afa41620a9052d882a414a089bf05b82bc14f5e0a9053821edc15e0a9053f08284132091e105082741234209f04c82470414209f04ed0827c13a091df04f826c11fbe09f04d825f7417a09d04ddd827c13608bbb04e826c1177609f04e826e7c13a09b045ec82e41320979904b82541136e09f04b821edc132097043db827c1320979f04c825c10f6209104682273c15e09f047e7827c11e08bcf057824411fba0cd04e8236c415a091046e682b413a08dcd056824411b9a09d0488236b413a091046ce824411a085cd04e82341175a09d046822e7412208d045d882a4122089,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x10107083741a30107083741b301070837c1b301070837c1bbc20df06e8367fc1be0cf04fff83841be09fe106f833c13fc20df06b827e020fd0708377f41ba0cd04efe83841ba09de106e833413bfa0e106e8337e41b20c904cfc83841b2099e106c8324133f20e106c8327c41c20d1066f8834419e091e1068833c123a20cf0648247841a20cf064e8833c19a091e1068833c19bdc0de068033c1940c60476f034019e0ca063023809ddc0d0067832818c08e0276f833c11e04fef067831c09fbe0cf063813f7c19e0cb027f7834419e04fd1067832c09fda0cd0628237b41ba0cd062e6832c18a08ddd066832c18bb20c906282272418e0c5044ec832418e0c5cf064831c10faa0cd0628116000c105f02f01700b00506082f81780b805802800810006082f81780b80500102000c105e02e01600a00204041820bf020c041820bf058df82ec16e0afc105f82bc13f820bf05b827f0417e0b7057e082fc17609fc105f82ec15f820bf05d82dfe817c0bc05d82c815409afa05f02f01760b205500ebe817c0bc05d82c813403afa05e02ec1640aa04d00eaec15609b01dfb02f81700b7059029806dec0be05c02dc16409601b5f82dc12e037,0xdc50d950d650d350d050cd60ca70c780c490c1a0bea0bbb0b8c0b5d0b2e0aff0ad00aa10a720a430a1409e509b609870958092908d3087d082707f807c9079a076b073c070d06de06af06800651062205f305c405950566050f04b90462040b03db03ab037c034d031e02ef02c002910262020c01b60160010a00db0085002f0000)))) else (if page < 9 then (if page < 7 then (0x1e60ac04800b0021e60a804800a0021e60900118043cc13c09000f0043cc13809000e0043cc12001300867831418204f02281078a0c4e2811202081fd03efc81e7cc0e7e2071ef037f681b7a40d3c2061df02fee8177640b39a04dc9024df80fef407b72039b1018d780beb405b5602ba7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083fc1c20c18083fc1f20c18083fc1fa0c18083c41d20b1f107683a4163e20ef06782be020fd07883b7f41da0cd056fe83c41da0ad8083841b20d1,0x82907ed07b107820746070a06db0692067c06660650063b0626061105fc05e705d205bd05a80593057e05690554053f052a0515050004eb04d604c104ac04970482046d04580443042e0419040403ef03da03c503b0039b03860371035c032c02fc02cc029c026c023c020c01dc01ac017c014c011c00ed00be008e005f00300000) else (if page < 8 then (0x1e60f0038008fcc1c0060011f98300080023f305700b8047fc0f304f01f803df80f304f01f003df00f304f01e003de60f004f01c003de60e004f018003de60cc04f013003de60c004f010003de60ba04f00e803de60b604f00d803de60ae04f00b803de60ac04f00b003de60a804f00a003de609e011807bf81e609c03f0073f01e609c03e0073e01e609c03c0073cc1e009c0380073cc1c009c0300073cc19809c0260073cc18009c0200073cc17409c01d0073cc16c09c01b0073cc15c09c0170073cc15809c0160073cc15009c0140073cc13802300e79827813801e00e7f03cc13007e00c7e03cc13007c00c7c03cc13007800c7983c013007000c79838013006000c79830013004000c7982e813003a00c7982d813003600c7982b813002e00c7982b013002c00c7982a013002800c798260046018f304e0260038018fe07981f8027f80f303e004fe01e6078009f983c00e0013f30700180027e60c0020004fcc17403a009f982d806c013f305700b8027e609e00f004fcc13801c009f98260030013fe07982400fc010fc07982400f8010f807982400f0010f307802400e0010f307002400c0010f30660240098010f305d0240074010f3057024005c010,0xe090dda0dab0d7c0d4d0d110cd50c990c5d0c210be50ba90b6d0b310af50ab90a7d0a4e0a1209d6099a095e092208e608aa086e083207f607ba077e074f071306d7069b065f062305e705ab056f053304f704bb047f0450041403e503b603870358032902fa02cb029c026d023e020f01e001a40168012c00f000b40078003c0000) else (0x1c80dc05304072037ea025ea03df404bd406798097d019f2033ec06e033ca02d012da029012f40320159602b005d601b005ec01e00b8e027003c7007801e7007801fb51d5ff81f00f303f01e3f01f00f303e01e3f81e60f003f01c3f01e60f003e01c3e01e60f003c01c3f81e60e003f0183f01e60e003e0183e01e60e003c0183cc1e00e00380183f81e60cc03f0133e01e60cc03c0133cc1e00cc0380133cc1c00cc0300133f81e60c003f0103f01e60c003e0103e01e60c003c0103cc1e00c00380103cc1c00c00300103cc1980c00260103e01e60ba03c00ebcc1e00ba03800ebcc1800ba02000ebcc1e00b603800dbcc1c00b603000dbcc1800b602000dbcc1740b601d00dbf81e60ae03f00bbe01e60ae03c00bbcc1c00ae03000bbcc1980ae02600bbcc1800ae02000bbcc1740ae01d00bbf81e60ac03f00b3cc1800ac02000b3cc1740ac01d00b3cc15c0ac01700b3f81e60a803f00a3f01e60a803e00a3cc1c00a803000a3cc1980a802600a3cc1800a802000a3cc1740a801d00a3f81e607e011fc03cc0f0023,0xc590c390c180c040bf00bdd0bc90bb60ba30b900b700b4f0b2f0b100aef0acf0ab00a8f0a6e0a4e0a3609fa09be09820946090a08ce08920856081a07de07a20766072a06ee06b20676063a05fe05c20586054a050e04d20496045a041e03e203a6036a032e02f202b6027a023e020201c6018a014e011200d6009a005e002f0000))) else (if page < 11 then (if page < 10 then (0x1e80bc05c02c8148094a504ade8256e412b720a5bd05cd6829410b520a5042d682a414b3a095042cc825410b3a09904ad5826c1179608d045d582341173608d045e3825c10f4e097043e3822410f4e089043cb822410f8a0a5042e2823410b4a08d042e2822410b4a089042c5821e2c10b0e085f207502afd03c81d7681ac057ec0da06bce047013e9033809f781a40cfb40ca025da065022e90328117681a40cb7c0b601bf605f02ddd02d812ef81740b7740aa045b205500adb02bdb02afd01e80b7d0168077e810407b0407a01d8203d016fd01e80efd01d8077d01d80b6080f4077e4072019f2039014f202900cf902080e6080e4033e4072037e406e019,0x7fd07b4079f078a07750760074b0729070706e506c306a1067f065d063b061905f705d505b30591056f054d052b050904e704c504a3048e0479046404430422040103e003bf039e037d035c033b031a02f902d802b70296027502540233021f020b01ea01ca01a90188016701460126010600e500c400a300830062004100200000) else (0xf307683301820b1055822bcc13c09c04d822bcc17c0bb04f8274075e60be05e02ec13c09c01d4001820ad0548280081e60f00748320151f00f307803a4191f20f3074036016fe60c8062827412208dfd07983b01b80bcbf02000fe07d037017807c03bf30700364190098f307703781a00cf065032009d7c03f81f40f407902e00f3cc1700b7057825806de60bc05d82bc13403aee05d82c015e0a60477303581900c70437c03cc1c00d90644001840bc05802800f804001f00d003bc41c20c105f02f01600999d01e807c03c01d80a80350006082f81780b705001038a0e5066e082dc082037e28334193e80c105d82dc1480949701b807c03001780a804d7e03f81e80ec06e02f00fafc08003f81e80ec05e01f54828013209604a0247841820be05e02e0160040e106f03701b00d0060f1409a049f3059fd83cfdc1e7ea0f3f3075f9839fcc1cbe60dbf306bf98357901a80cc0640314109c80d40660314108044fd05e8276f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe4172099b90548267e41820b9c105c8267041720a9f905c82dee416e099b905b82a7041720b7,0xd780d220ce60c9d0c470bfd0bc10b850b490b000ac40a600a2409c1096a092108d8088f08530817079a074406ed069606730644062105d80581052a04d3048a043403eb03c803b3039e03890374035f034a03350320030b02f602ad02640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 12 then (0x9d44bf07b03d00ec0749820f607a01d80e930c1e8074e046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018b5011c0880070022d4047023001c00ce58717073019b8b1bb41c8064e046d906d016b581a1c19804ceac72d07501aaaa022810800a00268832e8320091dac1f0078eae0f203971419c040e28338181c502701038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba36a0b03698aff3089373009332f892f2688bf17886f1688671608630c07ebfb0f3ff41e6f40379e786efbc0d47761a7e4c2ffc905fb7e0b56d20460032aa02181080060024eb07d01eafc08003f81f40dc05e01d80df7018209d04d0267cc190048,0x91c08d00891086c083a07ee07bc078a0758071a06dc06aa06780646061405e205a30571054c0527050404e104be049b0485046f04590443041e03f903e103c903b1039903810369035103390321030902f102d902c102a9029102790261024902310219020201eb01d401bd01a6018f01780161014a012600e700c2005e00220000) else (0x4001fa0f307803141780ac8003e41e60f005c02a3b5840418207c03c70235783cfcc19e0be05e02ec15c0ac027dc0100071037013c09a030016f9834419e0c50488213cc17c0b805b82b81500368003f41e60ec05e7101820bfdc05e028013a09a042d0018008002080f80760380185c010007103701a009a030be02000fa07403601700797809d04d026412208cdc05e02741320910467203001740b405602a0130038012bf02000fe07d037017807601fc104e826813208cdd86afaa808402780bc01e004f106082f81780b80500103ab1c0c1c807f037819009ffc0f207203881b80d006402f01500a003e01d80c00440128003f81e80ec06e01f00e006e032013005bcc1780b80520252aa021009e01f0078013cc14a0990488228113fc0f3070037c13db00b804f8274132096f30628270130095dc06682f013a09a042f983141580a8052f982f01700a904e8217cc17c0b805b8278130036f80798260082039f305702780fe04101ffc83cc1e20d805c7503681980cb0456d02e813c09b0455e40e803c01c00c8048014be81d007803801900900290d87ee0d006501400950c87ea0d00284321fa8328095fa0f2c18c046f307420be05e00f8079e50e7c17c0bc01f00f3ce1d282f0079d20dec164032de869e0b005500c0055a70c9414c026d4064e0a401269c32505200924c116c1bc05e92c45906f017b1b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040cbc63505d00eafe16a82500297e0b4c128014,0x1167111010c6108710620fff0f9b0f520efc0ebf0e9c0e530def0d980d410cf80caf0c400bdc0ba00b880b3c0ae60a8d09d00946090a08be0875083907f007b4076b072f06e606900654060b05cf05930557050004a9045d042b03f903c8037d0332030102d002850254022301f201c0018e015c012a00f800c60094006200310000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x8003e01c20dc06a03401900a004c5b82bc152091042f702f81600af055023bcc1980cb04dfc03cc17a08102080b7e01e60e004081fc083e60e004e0240082021b4e0fc07981f2000f907983a01715500140060026f033817c0b705882ac14009f04d0242700f403ba00cc050027012208e0450220109fa0f30760370177e60f003801a80cc064f305e02dc14809d04cf6b08003cc1920c103c6af07981fc0be05400ffe03cc1da0cc0566b1079fe83cc1d80e105e6e02f014009d04d0233cc1c20c005b81c40d2040014f983c01800b705402040fe040cf05f02c015e0aa0537983c017609e02000c78a0f30600214081c507982b80aa02eff07983b81c20bef30628134093e60e805f02dc15e0a904f0247f81e60ce04f7101e60e106e0274133e60e0048008403e01df306082c40e002e0087f03e81e409e04d01d80dfcc1b80bb04801f00e0010b802000fe071036013c09a030fc07983c01da0cc8003cc1c20c005c02640f0040fe07d03d01e409e04d01f00f006fc407e83cc19a0b80500274133c0c1e607f03881bc0c97481e6090042013c03e00f00279830415e0ad01d0042fc03cc1820b804a00b0051c0c1e607f037819009fe60c1048fc83cc1d00d8060f9833015807d03881b7f01e60ac04e00f7f01e609c02080f78a0f306082f816e0ae0547e03cc1ba0cc04e7c83cc1c20c104cff03cc15c09e02080fff41e60e106683075783cc0fe05f02a013fcc15c0ac055823ee803cc13c01ef306803241600a004e824411c084f307803b41980acf3067832418a0b00500274122084e060f303f81bc0c802f,0x125011df11a3115a112b10e210991050101e0fe10faf0f320f110ea10e650e1c0dd30d870d3b0cff0ce70cab0c620bff0b9c0b530b0a0acd0a900a540a2509c209930949090008b70862080c07a8076c07080699063505e90583053a04e104950473043703ee03b20376031f02e302a7025e022201d6019a016800f800bc004c0000) else (if page < 15 then (0xf806c83581a80c804c7c03801b20d606a0322e014009904b02501112803400c00520260045e010007903b01a00b1f80dd06d035019809cfc07003741b40d40665f02c015e0aa053023bb81600af055029811d2c03600c005a02a0064001c20dc06c0340141d00d8068032418c088d0058028012208e04468028012208e0460223401600a00488238119a00b00500244118088e106f03701b00d00504001c20de06c03401410007883b01d00d00586402601200890430213601700a004c8250111bc0be050027c12c08ede050027c1340960476f02f814009f04d023b201500900448218109700b00548298148088f807803a41cc0e40647c03c01d20e607202a3c01d20e60720320151d80bc05802b415408cec05e02b41540a40466602b013808d0450212b01380900468228109e00ed07503901980ac8003fc1e60cf05f7c83cc1e20d805bec030413a0990447502e81580ab04565e31a850018008001f00f0070030e2832410bd00e077804001e40e807103380de5804d01e00c005a02a01271416e037c105f02e016009f04e8103601700a004c82581296c09001b0043281760ad04e823811755005e01f0078012000fe07d03701b00bc05b02680fb8a0bb01dde010007d03c81d80d0038f106782f815e0aa053027e740ba03d00f807602a00d4001fa0f307882b65c03e01b80c005e02a014803a000f107703b01a00a9e2819409bb60d5e0d606a71008203fe4066032018a095f107203501a20cf0628212d30270039698130018,0x1154110b10c21079102f0fe50f9c0f530f0a0ec10e770e2d0de40d9b0d520d090cc00c770c2d0be30b9a0b510b080abf0a760a2d09e4099b0952090908c00877082e07e5079c075f072306e706ab0638061505fd05a6054f052c04d6048d045e041503d60366034302ec0296023f0202019e0154013100ff00dc00a0004a00250000) else (0x2fc07f03b01b80b604f01f00efcc17c0b70500274132087bc02000f207603881940717804001e40e805701c005ef008003c81d00be05701c5c010007103601a009e0309701b807c03001780980179e0c9053025811c088043c001c20c105f02ec1320408c016007001900b005001120030010004201c00c0042fc08003f81e80ec06e02f5f010007d03d01d00d803cbe01f40f407403601700791c02e00f003a01a00a00325c06e01f00c005e02600758010006102f01700b00509401a007002901300900112c03600f006002d01500925806c01e00b40540240064b007803001680a804800c9401a007003001480900112801c00c005202601200229806c02e014009a04a0064400a00300088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f007c0340160074780bc03e010007c03400e9701b807c02f015009801d7004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030b802000e206e03601400612e03700f806002f015003b3c1920b0050026412208eac01800b205602a0120031da0cd06282c01400910476803141400910470216000f907b03d01920b8e106082f815a0a90207082e013a09904b02238417009904b0250111700a004e826412c088dc05e028013a09a04a7f030017e0b6057027bf817e0ba05b02b813d0007083781b80d00504041f80f80780380181780a004e826812808c8083f81f00f00700302020fe07e03e01e00c0fe07803bc1d40e60574041fc0fc07c03c01c1fc0c005f82e815c09ee805c02c01520a40446502a813408e046022fc01800b105702b0151e00c005882b8158090ec06e034019a0ca0465f010007d03d01b00b90007e83e81e80ec05e4001fa0fa07a0370179f00e006c83581a8098,0x1466140213ac135512fe12a7125011f911a3114c10f5109e10470ff00f990f420eeb0e940e3d0de60d8f0d380ce10c8a0c330bdc0b850b2e0ad70a800a2909d2097b092408cd0876082007c90773072a06e00697064e060505bc0573052a04e10497044d040403ba0370032702dd0294024b020201b90170012700dd009300490000))) else (if page < 17 then (0xa080ec06002d0100074017c408083cc1c20b804e8266000e106f03401920c104ccb809e03e01800bc054026b802000e204f02680bc05b40060020008203b01b80c2f007f03c81c409203700cf982f81780b70548264115e60d806082d813c09d04cde010007903b01d00920389b811804c016007002000f3b02500a803400e006002e5a04a015006801c00c005cdc0ec06e034019c08c026b881e80dc06c03581280553703b01780b0057023005afa07a02f01700b604a00d44408c02600b0038010007f306783141600a00488233e41e60e10640264128091bf01fc0fa07102780ec03f7003f81f40e205001780b6fc07f03b01c40c204f01f6c030414009904b0223e41c20de06e0340141c408003041780b80505f00fe07d03c8170077c20cd05e027413208cfe07e03e01c0081020f6b079833415a09d03e4001fe0f307802f815dc403f81f40e202f016f0832417a0a90500267cc1e00ae05601040630007c83cc1c00b804c7141e60c105b829812db00c906082a413a099ec066830415a0a904ef982f816e0a904f821fcc17c0b704f826406d760a004e825012208be106682f013a09a048f083041760af0548102000fd07d03b0173fa0f307883341830007c83cc1920c1f907983c41820a9f305e02a4132085f106682b415209dc104e826412c088e605b02b81500a7e605702a014e086e605b02a014e086ea05d02b81580abea05d02b815608ae405602a014a084da05d027013608ada05d027813809bd605b027812e086d605b026012e086d404e026012a084e2033c09f4105d82000fa07403600ec06002d0127983141780ba050027813a085,0x12c81271121a11c3116c111510be106710110fbb0f640f0d0eb60e5f0e080db10d5a0d030cac0c560c000ba90b520afb0ab20a690a1f09d5098c094308f708ad0863081a07d10787073d06f406ab0662061905d00587053e050104c50488044c041003d40398035c032002e402a8026c023001f401b8017c0140010400e100630000) else (if page < 18 then (0x72030017c0b405602a013803c012e106782ec15e09f04ed54026804401a006bf02000fe07d037016c09e03ee7c6edafc0f305f02ec15a0a004f827410dc4079838417009f04e821f6014007802d014804401c00c0045d82b414009d04a022eec15a0a004f827410b7e04001fc0fa06e02f00ec05f7c03f81f40d806102680ef841bc0be04f827413408e8003841b00d0067827c13b55009e01100780135783681ac0d403f81840be054f305e02e015a099042da011007803801b00500180090007f03e41e60e104cdd828013a094046022fb51c0f8185f81fc0e404001fc0fa066032017809e03eec06282f015a0aa042f0307201c80d40660324e817407f02e816c07c03c01d80ca5006502480e0060029008f0207981680ac054be02000fa074026811407800de106f03701b00d004e8267841bc0dc0678324140099ff07083701b00d00505f010007f03e81b00b803bfd07083781b00d00506ae0e282175707140cb9701e60c105782b4075b601e607902c80677603681ac0d4d5e0e006a017c0a804f00fe3605b02b806c02ed5c0cc0265f805600b2fc02a0051ab819c04edb60e00306db06d016b2e030008197017403ac680b601b63405700bb6c83801b406002d65e06002e808003afc07803a81c80bc05802b41540a4e284e80f403e01e00ec06e01a9b02d80ec03e01c00dc0640079d02e80fe06b01f00f0076032005c001e20ec068033c1600afafc0d806282e014009904a002e000c105f02c0140040e105e027413409404671419a085ee06f034019e0ca04b821f880c1020ca00e206701b80c0052024,0x124b11dc1193115410f010d81065100e0f9f0f560f0d0ea90e520dfc0da50d660d000cb70c550c0b0bc20baa0b100ac70a7b0a0a09b30974091008ba0864081b07c4077b0756073106e506a60674061b05dc05b70592056d0548052304fe04d904b4048f046a042b03ec037c031802b4024301ec0186013c00f300d0007a00570000) else (0x1b00c805c02a014009904a02401090007f03e41e80f007303901ac0c805c02d81517004001c40dc06c0248114061b80c104e82641198d01ec0be05c02c812c036e283e41e6041f006002000e206e028013408203e01c00c005bc507e83cc1980c805c007300100071037013c09a04101c00c005a020fd079833418a0a004e8267cc15009802080e7cc15c09802080fc03c01c00c75638b83a81cc071037813fcc1c00980480104043b80cc05e02b014009d04a0240109fc0fa06102680ec06002d0120047cc15c0ac0540104063e60e004f0240082021dc05e028013a0990467141e60be05c02dc15c0a8f305b02a00820398003e41e60e80700323cc1c00ac04f0104058021e060fc07981c40da0660327f83cc19e0be047813fcc1c009e0208084023c5838a0f3e2e17007f03cc100071034013c092030e2e0fe07981c40de04fe106682f013a094048f982b809e0110078013f01e60ac02080f6000e106082f01700b0057827fd01780b805902b4132085e203e4123c403f819c07003001780a802de80e206b01f00ec06002d012006bf81e60f004f020408201ef30700278138041010f9838015c09e02080b8043e60e004f0260082021f307002b81380410170087cc1c006002000435803301800ac03e81b4081780ad05502a412208cbb05782b414809104663405702a006e027c6c5d105702a006e027c680ae05600ec0575f8120010e203cc14809d04ce3406082c407602b005f5638b83cc0fe071037e3406082c405c02ce0617e07f039010007f03e81900bc05702780fbcc17c09801d0078038018f907983a01c20b8b802000fe071036013c0600118003f01c20de06c03501a00cc04eeb032e8714098048d5c1c50260122e008003e81c40dc04d0180047d018a0bc05c02c8132085b802000fe0710358134060011,0x14d5146513cd1369132d12d412a4120d11b6112c10d6109a10370fde0f950f250eb60e6d0e240ddb0d840d480cfe0ca80c4f0c060bbd0b980b180acc0a830a3a09fe099a0944092108bd084e07f807af0759071006ba067e062505dc05930554050804c904a40467041b03cf039002f602a002640200018f0150011e00ba00640000)))) else (if page < 22 then (if page < 20 then (0x17803f81e40d006102be4831418209d04c825a5003701780b4052008fd07983701980bb0564b006002d015007400b6e0a90500274132087f306082dc13e099020de00fe07d03c812406fcfc1fc0fc03f01f3a083c01200700085d204e0240038010cbc0c0048010002174813c09000f0042e902601200180085d204f026003c018ba409e04e007803974813809800e0063c41920ad0548267880f90708304133d041e00ae03800bbf41e60f1070833781808f841820b705800dee20d0056028012208e03400f007003001680a80520109702b80e406e03200f806e03001780b402400e0025c41a00ac050024411c06c03400f007003001680a6fc0fe04001fc0fa06e03201780a803e01b80880257e03f81f40f207203701980c805e02a00f8044012fc06002000fe07d03d01b80bc05c02080f8061800a804001e40ec06802080f8078030014809ae815c07a03700f807603001780b405400e0066002000fe076037017808203e01e00e006180080037010407c03c01c00c005e02a0075b02000fe076037017807c03801b80c802d8008003881b80d805002080f807803801855409701b80ce03e01d80c005e00e0024001c40dc06c02800f806002f013003bd00f807803b01800bc05402600d003a000fe07103381780a003e01800bc01de60d005f02f01760b005002441170007f03881ac0bc05001f00c00570007d03c819c06e0300148092fc08003f81d80dc06b01f00eefc08003f81f40ec06e01f00ee3c05e02d810407601f00b003afc07f03c81c40dc05e01f00de8207d03081340820300168033880e004001c40c0030017807efe08003e81e80d803001680aa000f2071037019407602f016cb80dc03701800bc05201f0077d03c81c40dc05002480c0033e60e906c02f01520a004c8252f808003f81f40e804d01dca00f204901800a4048008f9070830417c0bc04f8102000e106f036019a0c50504b0076030016809002200b9601c40d603b01800b40497c04001f40f206b01d80b6f808003e81d00d603b016de010007f03c81d00d0037dc06c01d80dc05e02d014f101e60dc05c028013a099,0x183917ef17a6175c171316c91680163715ed15ae156f153014f114b21473143413f513b6137a133d12fe12c212aa126e11bc111710720fcd0f280e910dfa0d630cd90c4f0bc50b3b0abb0a3e09c2094508d508650802079e073a06d60672060e05aa054604e3047f041d03ba0363030c02b6025f020801b1015a010300ac00570000) else (if page < 21 then (0x38183a81cc0e403501980c9f008003c81d80e206501e00e006002d0157802000fa07103701a007002d0148023f81f40f207602f016008203e01d80e2000e206e036014007803001680900196e08003f81ac07803b01b80c005e01aae03400ec07003701800bc05a0290075702a00fe07903880f806e02f014803a000fa071037014007c03b01780b401d0007f038819c0bc03701800bc055fc0fa07a038813407802d0148076aa02000e206502800f007002d014f102fc12e04001fc0ce03e01800be000fe07d03a01b80d805e01d80df400f006e03001780b40540290067d03881a007003001680a4018008b704001fc0d604101d80dc06002faa812e03700f805e02d0148038009e60bb056829414009d04d02500758007903881b80a004101f00f0053fc0fa076037013c06002f013007fc019e07f03e81c409e03b01780b6800ec06002d012004401c00b0044001f40f407403881b80a002d008f983801920a802080e404201cbf02000fe07d030813c07602fbe04b010007d03580ec06002de202000fe07a03380c005e02d9701fc09e03e01b80bc0520119701b809e03e01b80bc052011e201fc0e206701800a4048016e203f00fe07d03c81b00b0038c681c405702b00fe07d03880c38810107983841700a004e8267f81f40f205e0248104076037f907983c01700a80308124033f008003c81d80ca030014809aec0fe07903880ec06e02f014ce80fe07d01d80bc05a01f00eff03e81d00e206c02780ec03f2803881240700290120046fc07f03e81c40b604f01f4001f40f406501800b40557c03f81f40e807103580f25c07f03380dc06002f0155f80fe07d037017808203bb801f40e206e0340140061c509b01d808203b01b805afc07f03b01c40b603b00fde00fe07d03c8160070037bc02000fe07903a016006f7c04001fc0fa07403600ee5006702480c005202400cf1028208003e819406002d8003881b80920290130046f807d03d01c40c204df307802b0150041018f083341820ad04e8253cc17c0bb05782b4075e60be05b82bc152036f907983c41c00c104c6c032416e0a004c821fcc1c007f02f815009f760a004f8274118085,0x18c2186917df176216e6166915ec156f14f2147514051396132312b2124211d3116410f4108110110fa10f320ec20e530de30d800d1c0cb80c540bf00b8c0b280ac40a5e09fa0998093508d2086f080b07a9075206fb06a5064e05f705a0054904f2049b044403ed0396033f02e80292024801ff01b6016d012400db009200490000) else (0x9601f409a03c01800b40480119401e40ce03801800bc052024bc02000fa079034015c0717c04001f40f206c02d81075707140a204f008eae0e285c015808003e81c40dc04f0186ae0e285c010007103701b009e0308003d81c40dc06b02800f806002f0074001c40d806802680f006002d01480478a13602f815c08203b01bf102000c10506b032e87141980c8c680b605702a010007f03c817809e016bc04a010007903b019c0600290134001fc0fa07603a017809a04101de3406082fc06c02e8003841bc0dc0648314141ab838a0559b02d80ec03e01b809802d10027813406002d0088038011ac0cba1c5032eb032e87140e2051027eb032e87140a204f008c400a003000e804401c008e060e404001fc0e407103701900bc05002780f805e0110076b032e871400bf40be05d82a813403ad6065d0e28216f808003e81e80f204d02280f32f02e816c0ae02080fef008003e81e40d005801c4d816c07f03c80f807603801b809b8185f82f817807201fc0fa07903901900bc05402080f8044012be02000fa0790360170083c0c1fc0e403f81f40e206402f014009e02f016807c01dac0cba1c5030814409fac0cba1c502ac001c20dc06c0324140091dc03e01e00dc05e02d01500a4019c5060014401f1802c00e004001900a001f0010006802080f807603701780a4011ab838a0b605702a00dc04c01f00c005e029012003b2e02e815c0ac015db82000f206501e00dc0640300148053880c004001e40ca04101800a758071410a065e203cc15a09f045df80e203cc17bc407d02f015e09a045eae0e280178810107083741700a004e8266fc0fe04001fc0fa06e03201780a8037011007c02555009e02f0078013a01cc0c105c02d815c0ad054c001fc0fa074037017809a03e01ddfa2e883b01820aa01600a31a04e81740ae05601fc0fa03e01e00ec0653a05d01fc0fa03e01e00ec06402ac680b605702a004ff40e807103701700a004d02080c37013c07c03701780b4052019008d5409701b807c02f01680a403e004e7e0fc07802040fe041,0x178c172816c4166d161615d7155714e4146713ea13931363132412a4123311c31184112d110810b1104d101b0fcf0f830f2c0e6b0e390df00dbe0d5a0d0e0cb70c460b780b210a6d0a2109ef0998092908f908a20825077e073f06c2065e062c05ef05bd0573054e04ea0445040603a3033302da024d01dc019d012e00bf004c0000))) else (if page < 24 then (if page < 23 then (0x1c407d02f817808f045ff03f41f40f807a038019a0c005e0276740ba01f00f0076032006802ef008003f81e40c205501c00dff81e609503f0070031c405f827ffc1e60ee06782f813f7e04001fc0f406e027810403f9781820bf05b80e806c02ebe82000fa07903881b80d804902280e2000fa07903b01c40dc06802781340710007103701b00a003c01680a4019b80ad0500274128091d604f026012e089ba00dc0608230038018ba00900085d004c0062e8027803d74013801cfe07e03e4180011ba05a70115d22d4808ae9169c13c02200f5d827c1360860427f03f01f008103c01c4083bc0be05d82dc14009f04702135819742e00cc06402000f207103700c3a01900b805802b41520980480212000fa07a03c81c40dc06c01e00c00530007f03e81e40ec06e03400f8076038d8060828013209604a6c02e014009f04c825010fb00b80548280132094048c001820bb05c02c014009fbf40ac048010406202ffe04001fc0fa07903b01ac07602f016c001f40f406501d80c005e02dbf45d10e2038418207f03e81e40e2040017fa03041700b205682a41295502e2068028013c07003001480440180088003881b80a004d01e00c005a02400665c09702e815c0ac03700f806000efd06682f013a099048c001820bc05c00fc0438d016c0ae03f80ff1a02d815008003f81e40e206e02f014007c030b802000f20710370140060029fd066828013a094048db01fc0f2071037017807c03801b80c802dc20dc05e02741340999701b807c03001780a403e0078003f81f40f407902c013c07c03801bf802000fa071037012405a02900ccb00fa06b01780b40536004001840b80580278082b80fe072037019009203701780b40520120070012000fe07d03c81b80bc05c01d80bfc01a00cf06002b014009104402000e206e036014007802d014c001820b004e82640819a0c50608274134099bf40ac05401c4062011c680b605702b015004902280f807603801800bc01da20cd06282f014009d04d5f82f008003f81f40f207203701900bc05401f00e0044012,0x17a5175b16de167a161615cd15aa156114fd14a4142613a9133912f012b412681243121e11f911d411981173114e110f10d3107d101a0f9a0f2a0ead0e300de70d910d3b0ce40c980c1b0bb80b2b0ad50a4809cb0958090f08c5088607ec0788073f06b5066c0608058b051b04d1047a03d60366029b0251020801bc011500bf0000) else (0x18d8ba20ae05401040630006c83581a80c806082f81700b004edd204f0260120041010dd204f027013004101080631b17442500b605401a006002f01265c31a04b01740ae05601b008203c0126f02f814009f04d021f2418a0c104f8274132087aa812c094012407803801800bc05a0290088012800dc05a0290088038018007bf02000fe07a03c813c07c037c003e81e40ec05802080f80780380185d81f40f207602c010407c03b01c00465003701780a40480110047082e014e0a5050026412c090e203e41c20c104e8102e9027813809804800877816e0a004f826811ddc0c105802bc15409f0477101c20dc04e8266000fa07403881ac0760300168033880fe07e03e01c00c10504001c40d006102680f006002d0120033880c105802838814104001e409203001480232f02c415209002000b80210007103701a00a003801800a404c024e283d81700b7059029812d0007f03c81d00dc06802f00f806f6104001fc0fa07903901b80c805e02a00f807002200970307801c3880f105702b4153fc0f307002f814009f04d025a800c003f81e408203b01b80c38a04d002fd03c81c40d8049018006402355025806c01e00ec06002d006001b880f106082832418a0b805802b41520a6e406282b01500a5ed60fe07e0204083c80d4062830413a09a04c82581093605b01fc0ce03e01c00dc06402fba4098048018404201dfd070830417c0b80500102e007d03c81c409e03001680a78803f00fe34070830417c04001b00b8059c80e1064030417c0b00548280110040b802000f2071027812406002f9601f409a03001680a803b0007d03c81c40dc06702b813c09a0388003c81d00e206e02c0140070029008e3405702b00dc04d01d80c005e02d013009001d3a03f81ac07c03c01d80bc035fc0fa07603a01780b804101dcb00d604d01e00c005a024008eb032e974438a0b605401b807c03b01800bc05bac0cba1c503700f807603701800bc05a029ed60fe07e03000dc05e02080f806e030008f1017e0afe203d817c0af054825b880e406a033018a084e203cc17a01c,0x17d11785170716bb166215ef156f152614d0143613d4137012f31276121f11bc1172112610dd1087104a0fda0f830f060ed60e720e190d9c0d450cd50c230bfe0bc10b5e0afa0ad70a750a0209d2097c094009010891082007d4077e071a06f70691061405b0055904dc045f03c5036102ff029b0201017400e700c4007a00300000)) else (if page < 25 then (0x1c407d02f014009f04b0218109b80bb05b82a414009d04c82133c1920ad05002741220880425d005d82dc122084020808403f780bb05b8274134099048e783341400910460220109b00b8050026412808d0455d82dc13a09904882135017c0b7057828013e08e04380db7819e0be05d82dc14009f0426f033c1820bb050027c132084d5e0f006d03581a8070ba009801b808802e00a0026f033c17c0bb050027c132084c904882281139e0cd05802b414009104258004800bc03e01200780131a15f826c12e09402d815c0a804201b809e04501f00e006e030017ff03e41c20cf062830413c09903068033c1600a004882301095f806e01900b8028009a00ad054828012208ee203c419e0af0500246bc13e08f04277039817c0b605782a813e08604256824411a086f2070837c1a809fcf04f823c109920a90450227c419e0cd0548280122084d006682a414009104702333c12208f04257e2aa804ac015541200120087f83c81be0d404fe782bc11e084f206f835019e09f8a0430213b81bc0be05802bc14009f04702130016c08003f81d80dc05e02080f806e03000b6c02801320960447803401800ae054028012208e0445e028013a094047822fbc15c0ac05582378a0f605f02e016e0b20535e00fa0790388160092041b802000f20710370140082029fd0708274134099b802000e206b0278134061820be05c02bc15a0a00204b80dc03e01780a805200ed805001800b405401100700300117004001c40dc06c02800a6e80fe07d038813c07602d00f806b58197438a08003f81f40f206e02780ec06f7e04001fc0f406b02f013c07d40060018408203e01e00e0061c0cd8617e07f03901c00da06b02000fe07d03701900c005e02780fb6107141a97e8ba20ac054009743024411207903881a7880f3078030413a0319701b807c02f0150098023c0c1f80f303e81c40da066,0x1581151d14ba145713f1139b134512ef12a6123611d31170112410cb106810390fe30f8a0eaf0e3f0de90d9d0d540d0a0cdb0c6b0c3c0c000bd10ba20b4c0af60ac70aa20a630a2709f809bc099a092a0893085707e7079e0762070b06b40650061405bd0567051004a1044a03da034d02e9028501aa0185014600fa00b000590000) else (0xeac70336d1abcc6c0fe07903901c00df06a030417c0bc05d828013e09c04c824011c08404001fc0f206e03201800a804f024810407c03a01c00878a0f206f83341820a004e8267cc1c00cd04f826412006002080e8043ac0cba0e406f83501820be04f826012008e02080e8043ac0cba0cd060827c12204101d00872e02e816c0ae05602a0018008cb80ba05b02b81580a801f00e002c00cba0098048010404374013809802080875783800e60640307e83e4138099020808758197438a0cf0580280132091d606282e016c0a004f026410bf209c0480104043c503e81b80d603e01e00ec06e030017803b8017409c048018008203a010f1410007f03e81b80bc03e01e00ec06e01acf066828012208b0440212e902781380900208086e008003881b80ce04f02480c3601920a905002641297481380980480104043ac0d0058028013c09804b8246fc08003f81e40bc04f01b80befc07f03c81c40bc04f01f00df4019e0cd06583141400990488213c41dc0d005f02bc1400910425e010007d03c812407002900cdb024010007f03b01b80bc03e01c00c802c010,0xcd80b060aa20a25097108fe0898081807d9079a075b071206ac0649060d0582051f0494043e03f2038e034502f90296023201ce015e00fb00970000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1629 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8956 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000000000000000000080000000004000000000080000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004001180100002580000019201401182004011001082024500000200000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8957 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8957 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8957 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8957 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8957 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8957 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8957 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8957 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8957 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8957 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8957 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8957 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8957 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8957 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8957 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8957 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8957 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8957 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8957 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8957 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8957 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8957 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8957 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8957 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8957 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 29, refAt (1600+i.val)<8957 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1629) : refAt i<8957 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8957, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1629) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8957, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1629
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d90075c2b3401d705d30075c2b2401d7039d0075c16fc01d705c30075c19e401d709d50075c171401d705c10075c181c01d705b70075c16cc01d70b570075c16bc01d70c3f0075c195c01d708d70075c175c01d705290075c14b401d7052b0075c31a401d70a550075c172401d7016b0075c05dc01d70ad50075c2adc01d703370075c003401d704330075c242401d7020d0075c266401d70c750075c177401d702390075c08fc01d70b5d0075c20ec01d704350075c22cc01d7002f0075c033c01d7036d0075c04cc0ab1000d80bb80036001a00eb83b6803ae030a00eb8041803ae10ee00eb83dd803ae06da00eb81a88210a01d305230074c170c01d306790074c235c01d305c70074c05dc01d305170074c13d401d306d90074c171401d305c10074c14dc01d305350074c0cfc01d307650074c0cb401d3056f0074c083401d302030074c179401d3069d0074c30d401d300e90075c10b401d706070075c105401d7091f0075c1db401d701850075c21dc01d7036d0075c07a401d707b102ee403a6069e00e9827a803a60db200e982e2803a60b8200e9829d803a60a6e00e98242803a603da00e98022803a6137600e981a8803a6018200e9805d803a6158a00e981f4803a6044a0282805ec1044017b034f005ec2274017b05bb005ec16fc017b05c3005ec19e4017b072f005ec2764017b0397005ec0fe4017b06d9005ec1714017b05c1005ec16f4017b060d005ec16cc017b0b57005ec16bc017b0c3f005ec2b24017b0ad7005ec2b34017b06c9005ec0d2c017b0371005ec0d9c017b052f005ec147c017b0523005ec175c017b05d3005ec1e34017b041b005ec1e2c017b03cb005ec121c017b0201005ec02f401d303b10074c32a401d304670074c039401d300e90075c062c01d7087f0075c1bb401d70aaf0075c04d401d709090075c25bc01d70c1f0075c05cc11a100bd81e5802f6083600bd827d802f6017a00eb819f803ae125a00eb801f803ae0a8600eb8120803ae07ca00eb810f830d2017b041b005ec0d3c017b0397005ec0fe4017b06d9005ec1714017b05c1005ec16f4017b060d005ec16cc017b0b57005ec16bc017b0c3f005ec2274017b05bb005ec16fc017b05c3005ec14a4017b00e5005ec03ac017b014d005ec21fc017b05e1005ec0904017b041f005ec04f4017b023d005ec2d74017b08b3005ec00ac017b064b005ec02f40f8d013d827d804f609ea013d859f804f6192e013d81ab804f6083a013d809e82c4a048305290120c14bc048302410188c20fc06230c97029340c3e03d2030f816280c3e0a3e05c680d4c1234035306d900d4c2b4c035305bf00d4c170c0353067900d4c2b5c0353052d00d4c14ac0353036700d4c14a40353052f00d4c05ac035304c300d4c2ee40353090900d4c003c03530bd700d4c23440353017300d4c2e6403530a5100d4c17dc035301a9045240b1606da02c580f480b160cfe05c6815fc0db4057f089d015fc16ec057f05bf015fc170c057f0679015fc235c057f06a1015fc0e04057f06d9015fc2b4c057f0ac9015fc1244057f034b015fc252c057f0371015fc14ac057f0529015fc0d04057f0249015fc092c057f0551015fc0ec4057f023b015fc0c44057f030f015fc0c4c057f0b73015fc1774057f0781015fc171c057f0363015fc0b14057f02bf02efc1da40bbf099902c0408ee0682023b81b6808ee113a023b82dd808ee0b7e023b82e1808ee0cf2023b846b808ee072e023b81fc808ee0db2023b82e2808ee0b82023b82de808ee0c1a023b82d9808ee16ae023b82d7808ee187e023b8350808ee0702023b8569808ee1592023b8566808ee0922023b8364808ee1296023b811d8177e0a3a05df82e48177e128e05df83468177e019a05df82ef81916067206458115819161932064582f0819160cf6064584c681916038e09a482efc0d040bbf04fd02efc1e740bbf07a702efc0cb40bbf021502efc2cbc083905518624815460476055183d481546043e0551861a815460456055183a88154616120551832d8154605ea0551820e81546065a055184a382cba05e702670179c09b4176102ef846b80bbe0a3a02ef828580bbe0a6a02ef829d80bbe120602ef829980bbe0a6202ef829480bbe0a5e02ef81a980bbe0a4e02ef84b680bbe161202ef82e380bbe067202ef824a80bbe034e02ef82b580bbe039a02ef80ea80bbe0aaa02ef864980bbe135e0a7e8155c12540557089f0155c2c9c19310235819f808d60d4202358441808d612ea02358379808d612ca023581b8808d60a9a02358285808d6161202358274808d60ab60235811a81c92046f0cb1011bc173c046f036f011bc0dc4046f02ab011bc1714046f05c1011bc312c046f02370177c194c05df06050177c0e0c05df06590177c16dc05df00570177c2c2405df05b305af408de0b7e02378178808de0bea023782e1808de0b9e023781b7808de06e202378155808de18960237833c808de15ae02378179808de11ae023782e4808de0d46023784ba808de0bba02378347808de0b8e023784ea808de05de023781ad808de196202378071808de01b6023782e2808de0a9a023782ef808de156e023782a8808de046a0237811b819161966064582858191613e60645861b8191600a60645861d819160a3a06458274819160f5a0645832282ff60c9a0bfd850682ff605f60bfd85fe8326e04920bb0861dc0e4c187703cd061dc272c187701d704f8430de0e460c3781ba830de13960c3780eb827c20cb303cf032cc014c07050653829d8194e0a720653828980a2a0bb705cf02edc15440bb7036f02edc0dc40bb702ab02edc32c40bb70cb302edc038c0bb700db02edc037c0bb7033f02edc16fc0bb705c302edc19640bb705c502edc15340bb705df02edc2adc0bb70ad702edc221c0bb705c102edc16f40bb708a702edc17e40bb70ca702edc235c0bb70cb502edc30ec0bb705db0329c17240ca70cb70329c327c0ca70c9b0329c17740ca705130329c30dc0ca705f50329c194c1971) (ReplayFast.packedGroup 3 0x5bf0067c2b24019f05c30067c3104019f06730067c19e4019f0c690067c235c019f0ad50067c05dc019f05c70067c03a4019f00cf0075c25d401d704850075c07b401d700e50075c177401d7018b0075c266401d707bd0075c05a4121100cf82e98033e0a5200cf82968033e0a5600cf82df8033e0b8600cf86348033e02ee00cf836c8033e15aa00cf833c8033e13aa00cf81b88033e0bae00cf85648033e0ce600cf86208033e159a00cf82e28033e0b8200cf82168033e0c0e00cf81ce8033e082a00cf82db8033e123e00cf82d98033e16ae00cf82d78033e187e00cf832b8033e01d600cf82f08033e040600cf83b28033e047200cf811f8033e16ba00cf821a8033e019e013380f5829ba01d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe984df803a6115a00e98558803a602d609ba8067c145c019f05230067c174c019f05d70067c0d3c019f04f50067c0dc4019f06d90067c14b4019f052b0067c14a4019f) (ReplayFast.packedGroup 0 0xe982e9803a602ee00e9824d803a60b7600e98450803a6155200e982db803a60176))))
def a0 : List (Nat × Nat) := [(6,0x1fe0f307802b80e206c027813406002f01680a801c00b), (94,0xe283f41e60f005e82c415c0ac04001e407602e), (103,0xcba1c507983c01800bd05702b013a09104400c005e019), (116,0x65c0e283001740ae05602000fa07102080e006002f), (212,0xcba1c507982000fa079038815009e03b01800b4032011), (282,0x7983801be0cd060827c082021), (283,0x1ac0cba0e106f83341820be04f8104074021), (285,0xe284041fc0f306082b814a09f04e81c409e03b01b80c005c02d), (341,0x18d038a0b605702000fe07d037017807601a), (351,0x7142020f3067830417c0b805882b81520a504f82740e204f01d80dc05c02d), (354,0x76b07983c018a0bc05602040f2071), (375,0x1c0c1e60c5060828013a09904001fc0e206e03201780a004f02480f8076030), (377,0x1c80c506082c415e0a5), (391,0x76b07983c018a0c105602040f2071), (749,0x6b032e83801be0cd06082f813e08e0300104074021), (809,0x1e60c105f02ec13403a), (1563,0x7f03cc16c09004001fc0fa07903701900bc05402480f8044010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2480ffc1b6403ff05c500ffc170403ff05bd00ffc16e403ff05b500ffc014403ff0bf900ffc24cc03ff06c100ffc325403ff02d700ffc1a8403ff033f00ffc14ec03ff053500ffc172c03ff05cd00ffc173c03ff05d100ffc24ec03ff050500ffc145403ff093d00ffc310403ff0c5500ffc07ac03ff05b300ffc182403ff05b700ffc16ec03ff05bf00ffc170c03ff067900ffc235c03ff05dd00ffc2ebc03ff01ed00ffc083c03ff0c6100ffc31d403ff034b00ffc0ca403ff01fb00ffc21d403ff0bcf02c0407b60d2a014c80f5c31e416b9014d836c805360b86014d82f2805360cf2014d846b805360b92014d82ee805360b8e014d85d780536032a014d82618053615c6014d84ca8053606b6014d80df805360ebe014d81ab8286a013306c1004cc14540133033f004cc1b64013305c5004cc1704013305bd004cc16e4013305b5004cc14ec01330535004cc0394013306d7004cc0c1401330303004cc053401330c95004cc1a84013302d7004cc014401330bf9004cc3294013301eb004cc12640133003f004cc0fcc01330689004cc0fc4013303f7004cc24d4013305b3004cc16dc013305bb004cc05dc013305cb004cc1734013305cf004cc1c2401330195004cc14140133093d004cc310401330c55004cc182401330a35004cc056c0133009900f6c183403db09c500f6c2e1c03db024d00f6c09a403db034303b8407ae029a01eb836c807ae0b8a01eb82e0807ae0b7a01eb82dc807ae0b6a01eb8028807ae17f201eb8652807ae0d8201eb8072807ae192a01eb816b807ae0d4201eb828a807ae0dae01eb8181807ae060a01eb819f807ae0a7601eb829a807ae07ae01eb85ad807ae13c201eb81ec807ae07ba01eb80f3807ae0b6601eb801b807ae0b6e01eb82dd807ae02ee01eb82e5807ae0b9a01eb82e7807ae032a01eb8282807ae091e01eb849e807ae188201eb862a807ae078e01eb851a807ae02b601eb804c807ae0c1a01eb84e2807ae170e01eb8126807ae04d201eb81a181dc202ef06d900bbc0dc402ef0ac900bbc328c02ef021300604014600a20177802282782029b051500a6c1b04029b00e500a6c1b5c029b030300a6c0c14029b033f00a6c1b64029b05c500a6c1704029b05bd00a6c16e4029b05b500a6c14ec029b053900a6c14d4029b053100a6c14a4029b052f00a6c0ba4029b078300a6c0c54029b031d00a6c053402ef037100bbc05cc02ef0bfb00bbc13a402ef095b00bbc23bc02ef04d300bbc096c02ef0c3500bbc149c02ef04ff00bbc0ab402ef02d300bbc0b7c02ef01f500bbc143c02ef074903b4405ce0a2a01738105805ce16ce0173836a805ce09da01738383805ce045e01738631831ea029b06c100a6c0394029b02e900a6c1454029b06d700a6c0c0c029b030500a6c0cfc029b06d900a6c1714029b05c100a6c16f4029b05b900a6c16d4029b053300a6c14c4029b05cf00a6c1afc029b080500a6c2fec029b02d700a6c082c029b0b6700a6c1b54029b04fd00a6c13b4029b06f900a6c08bc029b028700a6c2494029b0c4100a6c30d4029b092700a6c1e5c029b0c2d00a6c136c059100e5828a80396126600e584978039612ba00e5859580396018e00e582e680396123600e58279831c2018f09330063c2574018f020b0063c24bc018f033f0063c0dc4018f00c70072c030401cb04d503704031e067e00c784ba8031e06e200c782958031e0a5200c784998031e125e00c784ae8031e041600c780608031e098e00c783988031e099e00c784058031e0efa0c2e8060c14a40183052f0060c3104018306730060c149c018301fb03b2402ee0db200bb82e2802ee0b8200bb8072802ee01ce00bb819f802ee006e00bb81a8802ee018e00bb8060802ee0176014d833b805360b92014d8562805360c0a014d81f480536080a014d84a7805360b6e014d8419805361062014d817a8053617ba014d82d980536186a014d8115832a2027b05bf009ec170c027b0679009ec1b64027b0ad5009ec2b5c027b0177009ec14cc027b0531009ec14bc027b0b9d009ec1efc027b0909009ec053c027b0c1f053f404ce0b7e013382e1804ce0cf20133846b804ce0a32013382e3804ce0db2013382e9804ce15aa01338564804ce156e013381a7804ce02ee0133841e804ce12ea013382eb804ce06e201338339804ce0266013d809a804f602d6013d81d7804f603fe013d80fc804f60f1a0ca2809ac19e4026b08d7009ac171c026b05dd009ac121c026b052d009ac14ac026b0529009ac1ef4026b09bb009ac062c026b01a3009ac06f4026b0351009ac031c026b00e5009ac2be4026b0abd009ac1724026b033f009ac2294026b0359009ac1cec026b05f7009ac1e7c026b0afb009ac230c026b0159009ac0acc0b010133836c804ce1592013381b8804ce0bae01338339804ce1882013382df804ce0b860133833c804ce11ae0133828c804ce0b8e0133838d804ce12ea013382ee804ce090e013382e9804ce15aa0133855b804ce069e013380bb804ce107a0133829c804ce0a5a01338295804ce0a5201338099804d60f7a013584dd804d60316013580d1804d6037a013581a8804d6018e01358072804d615f2013582e4804d6067e01358452804d60e76013583b2804d60bee013583cf804d615f601358363804d602b201358614804d60b0201358565804d60a9a0135827081b9a026709750099c16fc026705c30099c19e4026708d70099c1774026704870099c0d3c026704fb0099c13d4026705d30099c1b640267016b0099c05a4026703af0099c242402670b9d0099c062c026701a30099c039402670c250099c0cfc0267035703ab403ae09ea00eb82e9803ae02ee00eb824d803ae090e00eb836c803ae067600eb828b803ae01d200eb8067803ae15aa00eb8062803ae01ce00eb84dd803ae031600eb80b4803ae173a09088062c1b64018b05c50062c1704018b053b0062c14dc018b03510062c0304018b00bb0062c2b14018b00c50075c25a401d703e90075c08840505) (ReplayFast.packedGroup 3 0x221807a808860d82022186208088612ea02218350808860ba60221836c808860b8a022182e0808860b7a022182dc808860a5a02218295808860a520221833c8088611ae022182e4808860bba022182e380886175e02218351808860d1a0221824380886044202398073808e606a202398064808e601860239831b808e60d12023981f3808e6141202398139808e604d202398304808e618d202398305808e602ba02398091808e61646023980b582732044304c30110c121c044308d70110c1724044305330110c14c40443052f0110c0684044301bb0110c073c0443086d0110c064404430a7f0110c235404430a290110c0d44044306370110c2f0c0443026506424083e017e020f83348083e039e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x23982a6808e603f60239816f808e60d2a023983af808e6156a02398161808e60f320239818681da2007f0b5b001fc00fc16b9022181a58088606e2022181b78088601e6) (ReplayFast.packedGroup 0 0x23984ba808e60d42023982e9808e60d820239816b808e60d3202398110808e60b02))))
def a1 : List (Nat × Nat) := [(31,0x5d004f0270082021), (40,0xba409e04e0104042019), (76,0x7f03f41e60bb0568278082021), (93,0x76b0a003cc19e0c005e02b8158084040013c08203c01c00c005e028), (96,0xf3067833018a0a004c8244118084), (98,0xf305d02e015c04101f80bc038018), (99,0x38a0f3070033c1980bc0568278082021), (114,0xfd079838019e0bb0568278082021), (117,0x1c507983c01800bd05702b013a09104402000fa079038810406002f), (153,0x32e87141e60f006002f41760ae0560270122080038810405e018), (154,0x35783f01f00f3078034019e0c5060022410007103701b00a805002080f006002f), (158,0xcba1c50b803cc100079038813c06002f), (166,0x68707f03f01f00f307083701a00cc0500104076037), (185,0x1c80dc067833018a0bb056828013a091), (187,0x65d0e283cc19e0cc0568280132091), (245,0x2e802ec16e09e0488210082021), (246,0x68707f03f01f00f307083401980a004e0104076037), (255,0x1c407f03f01e60ad04f0270082021), (263,0x18008003f81f40dc05e02080ec070030), (272,0xd5e1c507f03f01e60d0058828013c091042012408203c), (284,0xd5e1c507f03f01e60e1058828013c09c04c8244108041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d9003dc06f400f701bf00ff400d60d420035836c800d60b8a003582e0800d60b7a003582dc800d616c20035859a80e02005705cf0015c172c005700cd0015c2014005705cd0015c0904005705bf0015c170c005706790015c0cfc005706d90015c1714005705c10015c0d9c0057052f0015c181c005703eb0015c0f44005702390015c16dc0057002b001ac00f4006b0041001ac1ba4006b003b001ac24ec006b0a9f001ac24ac006b03b7001ac10e4006b02d7001ac120c006b0085001ac07e4006b0281001ac3104006b007b001ac09fc006b0277001ac09bc006b0bc3001ac22b4006b089d001ac247c006b01df001ac05d4006b099d001ac29d4006b08d1001ac24e4006b00350536401ee0b9a007b8282801ee1276007b821c801ee0db2007b82e2801ee0b82007b8303801ee0b6e007b854f801ee0a5e007b8203801ee02ae007b83b2801ee0652007b80fd801ee0b02007b8109801ee1022007b803d80b960666064c8109c1744042705cf0109c172c0427027b0109c09a404270bc30109c28d41139007b8203801ee1276007b821c801ee02be007b81ce801ee13aa007b836c801ee0b8a007b82e0801ee0c0e007b82db801ee0b66007b85ab801ee0b5e007b861f801ee0b96007b8241801ee0b9e007b8456801ee0592007b8234801ee04e6007b84c9801ee113a007b848f801ee14e6007b803d8084e13ee071e80abc101c02af093b00abc10e402af06d900abc171402af05c100abc181c02af05b700abc2a7c02af05cf00abc172c02af00cd00abc14bc02af032d00abc084c02af08ad00abc204402af064d00abc0ccc02af02c900abc09cc02af089d00abc247c02af0ab300abc298c02af0157034040b260db202c982e280b260b8202c9830380b260b6e02c9845680b26080e02c982e580b26127602c9821c80b26090602c980ca80b26153e02c982e780b26019a02c9823680b260b9a02c9846b80b26178602c9836880b260da602c9855380b260d5602c985a280b260b8e02c9836b80b2606c202c984e681f02050305cd0140c1414050305d10140c172c0503053b0140c14e4050305350140c1324050301f70140c237c050304eb0140c15f4050307ab0140c13fc050302810164c13440593028f0164c1d940593025f0345407e60b9a01f98282807e60db201f982e2807e60b8201f98303807e60b6e01f9854f807e60a7601f9829a807e603f202c9820380b2604ca02c980fb80b2609d602c983b080b2609a204fe8132c16dc04cb0a9f0132c201404cb05d10132c173c04cb05cb0132c14ac04cb05310132c310404cb0c590132c1ee404cb07670132c0cb404cb01f10132c30d404cb0c4d0132c157404cb09b10132c139404cb08ad0132c0b2404cb0b870132c0d8c04cb089d0132c247c1565008582e6802160a0a0085836c802160b8a008582e0802160c0e008582db80216153e008582e8802160a760085829a802160696008583668021618a60085844e8021603f20085820380216010a0265845680996127a026586208099618b2026583b38099603e20c4c80fcc208403f301f90132c31040ecd024182dd809061146024182db809060d42024182d98090616b6024185ae80906007a0b60811ec1b64047b05c5011ec1704047b05bd011ec16e4047b05b5011ec1af4047b03ef011ec015413cd0239836c808e60b8a023982e0808e607d6023981e8808e6007a09e880ffc077c04790095836080256067e0095836c802560b8a009582e0802560b7a009582dc802560b6a009581b3802560a5e0095864a80256126600958028802560d42009585fc80256007e009582d9802560b6e009582dd802560b7e009582e1802560cf20095846b802560b920095811c802560b96009582e7802560e120095849d8025608fa009582ee8025603c6009580ca80256012a01ff80ff809060b8e0241830580906010e024185de8090601da024180d0809060376024180e780906142a02418525809060e32024184d480906097208d0804ac16cc012b05b7004ac16ec012b05bf004ac170c012b0679004ac235c012b093b004ac1774012b05d1004ac173c012b05cb004ac1724012b06a1004ac1b04012b033f004ac1b64012b05c5004ac1704012b05bd004ac16e4012b0099004ac1464012b060b004ac1b5c012b0361004ac021c012b023f05de4021e012a008780438090617860241862981832047f01cf011fc0684047f018b011fc03bc047f00ed011fc172c047f05b7011fc16ec047f05bf011fc170c047f0679011fc235c047f093b011fc1774047f0195011fc078c047f05cf011fc123c047f047d011fc1c24047f05cd011fc1b64047f05c5011fc1704047f05bd011fc0d9c047f052f011fc08f4047f0bc3011fc314c047f060d011fc299c047f0a5f011fc01bc047f08d1011fc11ac0fb5023d81b3808f60a5e023d83fd808f60d56023d83e0808f61356023d80a782342047305b3011cc16dc047305bb011cc16fc047305c3011cc19e4047308d7011cc1724047306c1011cc0b5c047306a1011cc1b64047305c5011cc1704047305bd011cc16e40473052d011cc14ac04730529011cc0dc40473094b011cc174c04730975011cc2b2404730ca3011cc31040473034b011cc177404730487011cc08e4047b01e3011ec0874047b0355011ec275c047b02e5011ec321c047b0909011ec31a4047b0159011ec2524047b018b011ec060c047b023d011fc31d4047f0c43011fc1e24047f0329011fc1824047f0305011fc30240fa9023d81a5808f60b66023d82db808f60d42023d836c808f60b8a023d82e0808f60b7a023d82dc808f60426023d815d808f60c16023d8372808f6092e023d8302808f6017e00e6810ec1b64043b0ca3010ec2b24043b06a1010ec174c043b0371010ec0b5c043b0533010ec14ac043b052f010ec05dc043b00c1010ec2ba4043b021d011ec1d04047b02df011ec132c047b0c2f011ec22fc047b080b011ec0b0c047b0505011ec1da4047b0757011ec13ec047b06d7011ec0c2c0e79) (ReplayFast.packedGroup 4 0x172c1c6c05cb06d90172c2b5405cb05bf0172c170c05cb0ab70172c1a3405cb06790172c2b5c05cb06a30172c2b2405cb0acd0172c235c05cb05c50172c170405cb05bd0172c16e405cb05b50172c0d9c05cb052f0172c1a8405cb05130172c2f7c05cb05790172c0d4405cb02930172c0a4405cb023d0172c1a4c05cb05dd0172c077c05cb02e50181c0bd4060709430181c00f406070acf01f240bd603be02f582df80bd60b8602f5836c80bd6156e02f5834680bd60cf202f5856b80bd60d4602f5839180bd6070202f584d280bd603aa013c8172c1a8c05cb06d90172c171405cb05c10172c16f405cb05b90172c16d405cb03670172c14bc05cb09e10172c27ac05cb03cb0172c1aa4159d023d836c808f60b8a023d82e0808f60b7a023d82dc808f60b6a023d811e80b9613c202e584f580b96009603d48015c0904005705bf0015c170c005706790015c0cfc005706d90015c1714005705c10015c16f4005705b90015c16d4005705d10015c00ac05cb06a10172c2ed405cb0bdf0172c1b3405cb01570172c08f405cb09e10172c27ac05cb004b01ea4055e15d6015781b68055e176a015785e18055e0b9a015782808055e0cda015782e78055e0b96015780668055e11ae015785d38055e13b6015782e38055e0bba015780ca8055e09060157803d8055e02ce015786008055e0d56015780a782d1200f704c3003dc286400f7))
def a2 : List (Nat × Nat) := [(21,0xe203cc19e09e04e01fc080021), (26,0x7101e60e106082b80fe07d03c81c4080010), (61,0x70307982000fe07d03c81d80e206c01f00ec070030), (66,0x7101e60d0067830014009e04c8244080031), (67,0xe066362fc871019e0a0048810406202d), (74,0x1fc0f304f0270082021), (171,0xe061c407983841820a004c81fc080030), (252,0xe203cc1a00cf06002c0140099048810007c03c), (255,0xe0617e0bc05c01e607f03c81d80e206c01f00ec070030), (265,0x70331a07101620ad04881fc0f2029), (270,0x32e87141fa0f3070833c1980a004f0270132091), (284,0x3cc18009e04e0240080021), (286,0x1e60e004f0270120021), (287,0x2fc87102820f3067828012207f036010406002d), (288,0xcb80f304f0270080021), (306,0x6340e203cc1a00cf058028013209104200f8078029), (320,0xe203cc1c20d005e02c414009e04e0264122085), (356,0x7030e203cc1e00e106803001580a8050024411c07f02000f0060014), (370,0x32e87141e60c105d827813807f038813c060021), (378,0x65d0e283cc16c0ae04801fc0f207102780f8060010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd8285807f6174e01fd81b0807f605be01fd843d807f607ae01fd8594807f6058601fd8131807f604fa01fd8185807f60ed201fd8408807f6065201fd80fa807f60c9a01fd840c807f6044e01fd85e4807f603fa025381ba8094e0d76025381bc8094e187a025381bf8094e06fa025383918094e150602538040827ea03fb06d900fec2b3403fb05c500fec170403fb05bd00fec16e403fb0ad300fec250c03fb01fd0129c00f404a70b5b0129c0f1c04a703cb0129c0f3404a70c090129c291c04a7008105f2407f6078601fd81f0807f607c601fd8008807f6093a08f08019c0254006706c10019c0904006705bf0019c170c006706790019c235c006705c90019c00ac006705d50019c1b6400670ac90019c0cfc006705c50019c1704006705bd0019c16e4006705b50019c14cc0067052d0019c14bc00670bc30019c0b940067080d0019c0e5c006706a10019c2f7c0067023d0019c142c0067003300fec171c03fb051f00fec1b5c03fb031d00fec1a3c03fb0ba700fec0f5c03fb073d00fec096403fb025300fec2ba403fb026300fec0b4c03fb02df00fec21ec03fb07a300fec0b0403fb02c700fec281403fb078f061a400ce006601fd8120807f60b7e01fd82e1807f60cf201fd846b807f60db201fd82e2807f60b8201fd82de807f60b7201fd82da807f60d4201fd85ef807f6047a01fd8349807f60bba01fd8285807f60baa01fd819f807f603fa03f981fc81076007a041d81c981076079e041d80698042207f304c301fcc077c07f306d901fcc175407f30ad501fcc16fc07f305c301fcc19e407f30ad701fcc1a8c07f3039501fcc0fa407f301a701fcc042407f30a5101fcc0d4407f300d101fcc0f8c07f30c1d01f2407f6006601fd8120807f60b7e01fd82e1807f60cf201fd846b807f60db201fd82e2807f60b8201fd82de807f60b7201fd82da807f60d4201fd85ef807f6047a01fd8349807f60bba01fd80ef807f60a1601fd82ea807f615ae01fd8351807f6067e01fd8047807f6012e01fd80fe80fe6007a03f9834480fe607d203f981f280fe607c603f982d980fe6182603f9860e80fe6052e060e80fec175403fb05bf00fec170c03fb067900fec1b6403fb0ad700fec1a8c03fb05c500fec170403fb05bd00fec2d6c03fb03cf00fec0f2c03fb03c900fec16cc03fb0c1300fec307403fb02970307400ce0482003382df800ce0b860033833c800ce11ae0033836c800ce0b8a003382e0800ce0b7a003382dc800ce0b6a00338350800ce17be0033811e800ce0d26003382ee800ce03be00338285800ce0baa0033855b800ce0d1a0033856b800ce0d460033819f800ce06ea003381bb800ce0706003381bc800ce092600338069800ce006601fd8084807f6069601fd80fe80fe607ae03f982e380fe6098603f980d380fe60ad603f9851880fe6039a03f984a880fe6015a03f980c880fe608de0b4481ebc147c07af031d015140f5609860a9080fec0d7c03fb015900fec056c03fb058100fec0df403fb02df00fec07f407ab0c9101eac13f40f21010980ef804260db20109856a804260b7e010982e180426156e01098346804260cf20109856b804260d46010984ea804260a66010981b3804260a6201098297804260ca2010980ac80426029e010984848042614fe0109808480f5602c203d5860f80f56035a03d584d78218a072f02e501cbc1b04072f009501cbc0904072f05bf01cbc170c072f067901cbc235c072f05c901cbc00ac072f06d901cbc1754072f0bc301cbc2b54072f0ab701cbc1a34072f0ad701cbc1a8c072f0ac901cbc2b34072f09d501cbc0cfc072f05c501cbc1704072f036701cbc181c072f089901cbc0e74072f03eb01cbc0f44072f023901cbc16dc072f00d301cbc00f4072f004101cbc00ec072f05b301cbc24ac072f03b701cbc2d5c072f0ca301cbc16bc072f034b01cbc30fc072f064b01cbc0e5c07ab043901eac194407ab030301eac056c07ab089d01eac09bc080d039782e480e5e11b60397828880e5e121e039781b680e5e062a039781af80e5e0b8e0397851180e5e03aa056a8172c1b0405cb00950172c090405cb05bf0172c170c05cb06790172c235c05cb05c90172c00ac05cb06d90172c175405cb0bc30172c2b5405cb0ab70172c1a3405cb0ad70172c1a8c05cb03710172c2b2405cb0acd0172c275405cb033f0172c171405cb05c10172c14bc05cb071b0172c1b3405cb02e501cbc181c072f039d01cbc0fac072f03d101cbc08e4072f05b701cbc00f4072f004101cbc00ec072f0c4101cbc19cc072f05b301cbc24ac072f03b701cbc2d5c072f0ca301cbc16bc072f0c3f01cbc192c072f031101cbc1774072f08db01cbc1444072f090f01cbc0db4072f031501cbc0d7c072f05c701cbc288c072f01d501cbc2a5c072f042701cbc0c4c072f04fb01cbc15e4072f035101cbc0a74072f08d501cbc26cc08350313817080c4e0a220313842c80c4e03f607568188c1b6406230acd0188c2b24062305d50188c0fac0623039d0188c16fc062305c30188c19e4062309d50188c1714062305c10188c181c062305b70188c16cc06230b570188c16bc06230c3f0188c192c0623071b0188c235c062303110189c0d44062700d70189c0364062705790189c109c0627089d0189c0d3c062705190189c14540627026f0189c171c062704150189c101c06270ba50189c05ac0627048b0189c1b4c1399031180ef80c460db2031182e280c460b820311830380c460baa0311856a80c460b7e031182e180c46156e0311834680c460cf20311856b80c460d460311829d80c460a6e0311818180c46113a0311813780c4604d20311820380c46164a0311820a80c4609160311836980c4608d20311839480c460a0a0311814e80c461796031181a180a12060701df0181c1b6406070ad50181c16fc060705c30181c2adc0607068d0181c19e406070ad70181c1a8c060705330181c14c40607052f0181c04f4060709b30181c061c06070a7f0181c26bc0f75) (ReplayFast.packedGroup 3 0x61804180186162a006184688018600c20197852b8065e032e022780c88089e084e022782ee8089e0a0a02278170818d203fb002b00fec090403fb033f00fec07f4044f03eb0113c0f44044f02390113c0104044f003b0113c00f4044f092b0113c0edc044f09d7010e407f6005601fd81b8807f60a5e01fd836c807f6048201fd8564807f60a5201fd8382807f606ca01fd82ea807f60b7e01fd82e1807f60cf201fd856b807f60d4601fd8566807f60b8a01fd82e0807f60b7a01fd82dc807f60b6a01fd84ea807f616aa01fd82d8807f6067e01fd829d807f60a7201fd829b807f60a6a01fd8298807f60d4201fd818d807f6104e01fd828f807f617be01fd811e807f60f0a01fd8389807f615d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b8566800ee13aa003b819f800ee0b8a003b82e0800ee06ce003b8297800ee0c0e003b81ce800ee07d6003b81e8800ee0472003b82db800ee0082003b801d80186007a006182d9801861256006181db8018616ae00618651801860b5e006181a58018604e60061813f8018604f60061861f8018608360061820380186082a0061806c801861506) (ReplayFast.packedGroup 1 0x3b8120800ee0b7e003b82e1800ee0cf2003b846b800ee03fa003b82e3800ee0056003b82ea800ee0db2003b856b800ee0d46))))
def a3 : List (Nat × Nat) := [(25,0x1fc0f30780278138021), (29,0xf3078833c18009e04e01fc080021), (132,0x197438a0f303f81e40e204f01f00ec060012), (254,0xfd07983c419e09e04e01fc080021), (385,0x197438a0f303f81e40e204f01f00c005e00e), (392,0x197438a0f307083401800bb058828013c09c04c824411c07f03c81c4080030), (393,0x3e41e60e10500264128091), (490,0x8003f81f40f206e02f013407c03b), (491,0x3f41c20c105c02c0140040)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c10010c14b40043052b0010c14a4004304150010c0edc004305210010c13a4004300950010c101c0043002100b2c026c02cb05f700b2c2c8c02cb08a500b2c075402cb085700b2c28b402cb089900b2c0d4402cb00d900b2c282c08350095829d802560a6a009582878025609de04fe801dc16fc007705c3001dc1b6400770ac9001dc2adc00770371001dc1b040077052d001dc14ac00770529001dc14bc0077003b004ac1054012b03b7004ac025402cb08a500b2c17dc02cb002100b2c277402cb081f02934008609d200218290800860db2002182e2800860b820021820380086091600218010805960dc2016582828059602ca01fd81a8807f601a601fd84ac807f61416089880b2c064c02cb01db00b2c130c02cb06d900b2c2b5c02cb05bf00b2c170c02cb067900b2c175402cb06a300b2c2adc02cb06dd00b2c171402cb05c100b2c14bc02cb091300b2c070c02cb01d700b2c21b402cb07f900b2c242402cb07c900b2c0f5402cb033900b2c296c1131002181ce800860db2002182e2800860b82002183038008603b60021856b800860b7e002182e1800860cf2002182ea800860d460021855b800860dba002184ea80086084e0021806b80086152e00218609800860042016580e180596113201658573805960f920165819c81582012b01db004ac130c012b06d9004ac2b5c012b05bf004ac170c012b0679004ac1754012b06a3004ac2adc012b06dd004ac2b24012b0acd004ac14cc012b0531004ac14bc012b009500b2c143c02cb050500b2c101c02cb042700b2c035c02cb0bc700b2c057c02cb015300b2c242402cb0a7f00b2c05940e39009581ce8025613aa0095836c802560b8a009582e0802560c0e009582db802560b66009585ab802560b5e0095861f8025609d2009582908025606620095829d802560a6a00958296802560a620095827f8025606820095827780256080e0095804a807f6083601fd861c807f6061201fd8113807f604d601fc8113c1484044f02550113c093c044f024d0113c18c4111101fd837d807f60ede01fd85f1807f609ba01fd81238205a012b048b004ac076c012b06a3004ac14cc012b0531004ac14bc012b00d9004ac022c012b08f9004ac0714012b01c9004ac2bf4012b0c1b004ac2c6c012b0a7f004ac01d40dd9003b8191800ea007b052b001ec14a4007b070b001ec14b4007b089b001ec229c007b04a302fb400ee03b6003b836c800ee15ae003b82df800ee0b86003b833c800ee0baa003b8351800ee156e003b836e800ee13aa003b81b8800ee0b8a003b82e0800ee0b7a003b82dc800ee0066003b81d7800ee0722003b85af800ee04f2003b82bb800ee032e003b82d9800ee0c12003b8445800ee0a02003b82db800ee06a2003b81d9800ee152e003b8609800ee0392003b8302800ee148a003b814980ec20067051d0019c14ec006705350019c14bc006704e90019c142c00670b0b0019c13fc006701970019c09f41761002b8360800ae067e002b836c800ae0b8a002b82e0800ae0b7a002b82dc800ae0b6a002b804a800ae0482002b82df800ae0b86002b833c800ae11ae002b82e4800ae005600338019800ee03fa003b82e3800ee0076003d8350800f617be003d811e800f60a16003d8349800f60646003d82ee800f6032e003d8030800f6044e003d81f1800f6007a03c88113c0904044f05bf0113c170c044f06790113c235c044f06d90113c1714044f05c10113c16f4044f05b90113c16d4044f06a10113c2f7c044f023d0113c1a4c044f05dd0113c0c8c044f05d50113c2adc044f068d0113c2b5c044f06a30113c2b34044f09d50113c2d54044f03670113c089c04a7027d0129c09c404a709430129c094c04b3003d012cc0e4c04b305f3012cc0f1c04b303cb012cc30fc00810253836c8094e0b8a025382e08094e0b7a025382dc8094e0b6a025381b38094e0d12025381ca8094e16a6025381f08094e07ca025382d98094e0b5e025382db8094e187e025380cd8094e06a2025380688094e0fde060480cdc122c033701db00cdc2974033701c900cdc066c1601022781208089e0b7e022782e18089e0cf20227846b8089e0db2022782e28089e0b82022782de8089e0b72022782da8089e0d42022785ef8089e047a022783498089e0bba022780ed8089e0986022782858089e0baa0227855b8089e0d1a0227856b8089e0d46022785668089e13aa0227819f8089e06ce022782978089e1116022781518089e06a2022782898089e044e025383448094e072a025385a98094e07d2025382d98094e0b5e025386098094e0ad60253861f8094e0c1e025380e48094e03b2025384718094e052e025384c38094e0c1a025384688094e011209b88113c0d44044f01db0113c130c044f06a10113c16fc044f05c30113c1b64044f0ab70113c1a34044f06790113c2b5c044f06a30113c2b24044f0acd0113c1714044f05c10113c16f4044f05b90113c16d4044f09d50113c2d54044f03670113c14bc044f06a90113c00f4044f0b5b0113c0e4c044f03cf0113c17cc044f05b30113c1974044f0c130113c30fc044f01c90113c0764044f060f0113c261c044f02970113c2344044f060d0113c02241371006180cb801860b7e006182e1801860cf20061846b801860b92006182e38018603b6006183508018606e200618297801860d820061836c80186159200618294801860e0a006181b2801860baa0061855b801860d1a0061856b801860d46006185668018613aa006181bb8018606f2006181bf8018600c2022781c08089e0d76022784478089e11160227836d8089e06a20227814b8089e06aa0227861b82422032f027900cbc146c054500618350801860db2006182e2801860b82006182de801860b72006182da8018616aa006182d88018606ea0061861e8018603b6006181b3801860082006181be8018604fa00618151801860a26006181c1801860cba006180e6828ca008300d90020c076c0083048b0020c2a0c008301c90020c066c1601) (ReplayFast.packedGroup 3 0x5c300fec19e403fb06a300fec2b2403fb05c500fec170403fb05bd00fec304c03fb0a3100fec183c03fb069d00fec27d403fb0b0900fec212403fb04e1061a4059609d20165828e805960a760165829a805960a160165827f805960682016580ed8059609860165836c8059615ae016582df805960b860165833c805960d4601658569805961592016581b880596141a0165804a805960bca016585748059602d20165816f8059613fa01658518805960e6e0165826b8059606520165861a8059611de01658202805960136016580ad8059609160165860b80596030607d48010c076c004306d90010c2b5c004305bf0010c170c004306790010c1754004306a30010c2b4c00430ab70010c17140043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37100fec14ec03fb053500fec14bc03fb03af00fec22b403fb041100fec13a403fb050b00fec07f4048f04ff0123c104c048f082b05d84089e0d46022781b38089e0a5e0227806c82b3a03fb037100fec13a403fb051d00fec14ec03fb053500fec142c03fb04ff00fec14bc03fb0bb100fec076c03fb04c300fec1b6403fb0ad700fec16fc03fb) (ReplayFast.packedGroup 0 0x3fb051d00fec175403fb))))
def a4 : List (Nat × Nat) := [(16,0x65d0e283f81e60c005002740fe07d03c81c408002c00f806002200e), (21,0xfe0798278138021), (25,0x10007983c418a0c10500274132040), (29,0xcba1c507f03cc1e20e1050027813a07f03e81e408002c00f806002200e), (30,0x6af07983800c0054), (32,0x2aa01fc0fa07903901b80c805e02a00bc05a029011007c024004), (48,0x197438a10007f03f01e60f106082e014009e04e01e4080010), (74,0x1e60bc05682a4132094), (178,0x32e87141e60e106082b414009d04c81fc0fa079038813c03e011), (203,0x4001e20c105c02b4140040), (205,0x55403f81f40f207203701900bc05401f00bc05a029011004801c004), (254,0x65d0e283cc1c20c1056028013a07f03e81e40e204001700b003e018), (275,0x70307982000fe07103201780a004f017807c02200e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6890123c16cc048f08d70123c2adc048f0ad70123c2b34048f03710123c0cfc048f05d50123c0fac048f0ad30123c1a8c048f068d0123c238c048f02470127c093c04ab04e9012ac142c04ab0095012ac095404af0033012bc2c2c04af0b29012bc2f0c04af067d012bc0d2c04af0267012bc177404af03030306409560d120255836c809560b8a025582e0809560b7a025582dc809560a420255827480956012a025583048095607d602558285809560b7e025582e180956156e025582ea809560d1a0255856b809560cf2025583518095615a6025581ca8095611ae025584ea80956159202558198809560a56025581b3809560a52025581b68095604aa025781918095e063e0257832a8095e007a025782ee8095e06a2025782458095e178a0257809d8095e0a9a025783be825fa0277050b009dc13a40277036b009dc1b640277052d009dc14a4027705e5009dc1dcc0277013b012bc25e404af07df012bc081404af035706394095606da02558344809560db2025582e2809560b82025582de809560b72025582908095609d20255804a809560c12025582df809560b860255855b809560d1a0255856b809560cf2025583518095615a6025581ca809560b6a025584ea8095616a6025582d780956187e0255846b8095606e2025581b7809560662025583608095617860255804d8095604a6025582f28095615d2025580b480956120a025580de8095604aa025781f78095e18b60257816f8095e0bba0257839b8095e0916025781948093204ab050b012ac13a404ab036b012ac14b404ab0529012ac0d7404ab08e9012ac1dcc04ab0795012ac0fa404ab0979012ac0b8c04ab08ef06394094e0a42025382748094e012a025382858094e0b7e025382e18094e0db2025385648094e156e025381aa8094e0a9a025381088094e141a025384848094e12fe025384bc8094e007a025380ae8094e06ae025381ac8094e0f7e025380c781f7a049f002b0127c16fc049f06d90127c2adc049f003b0127c1a24049f05c50127c1704049f05bd0127c16e4049f05b50127c170c049f06790127c2754049f0b530127c0f8c049f03eb0127c1754049f0ad30127c2b5c049f06a30127c1a34049f02470127c235c049f0ac90127c0cc4049f06c10127c0cfc049f07010127c0164049f00070127c0fbc049f024f0129c0d5404a7054d0129c0b9c04a70a0d0129c0b3c04a709090129c13e404a70253012ac0c8c04ab0321012ac2f0c04ab05dd012ac15cc04ab0999012ac0d2c04ab009b012ac2d2407c1025382948094e0aee0253837f8094e032e025382ba8243a049f06d90127c2b34049f03950127c1714049f05c10127c16f4049f05b90127c16d4049f05bf0127c170c049f06790127c2754049f0b530127c16bc049f0c3f0127c1754049f08e30127c2adc049f068d0127c2b5c049f06a30127c2b4c049f03eb0127c1a24049f05b30127c0f8c049f08d70127c0dbc049f05e50127c2ba4049f024f0129c15dc04a706df0129c182404a701db0129c123404a7024d0129c2f0c04a701970129c09e404a705010129c222c04a7060f0129c0d4404a70c130129c272c04a703e90129c072404a702930129c29140c19024f81b58093e0baa024f83518093e07d6024f81ca8093e0db2024f82e28093e0b82024f82de8093e0b72024f82da8093e13aa024f85a98093e0b5e024f861f8093e0d12024f82d98093e07c6024f846b8093e06e2024f81b78093e06ce024f82978093e06da024f81918093e0642024f85e18093e0d66024f82ee8093e091a024f81268093e07c2024f85478093e0a12024f813a8093e0f5e024f85d98093e06a2024f81308093e159e060c8126c130c049b01690126c026c049b015b0126c305c049b01830126c06f4049b0b310126c1f54049b047704644091e0a42024782e18091e0cf20247846b8091e067e0247836c8091e0b8e024784228091e0bca024780b28091e007a024781238093600b207008123c1484048f06790123c235c048f05c70123c0594048f003d0123c1b64048f05c50123c1704048f05bd0123c16e4048f053b0123c14d4048f052d0123c14ac048f05290123c13a4048f050b0123c0254048f04ff0123c1824048f03410123c07f4048f036d0123c0c6c048f067b0123c2f0c048f048b0123c026c048f015b0123c2c8c048f01830123c063c048f01a30123c1f54048f09ff0123c0ca4048f05f70123c1d5c048f08a50123c0d5c048f013903ef407f609d201fd8290807f60a7601fd829a807f60a1601fd827f807f60a7201fd83c2807f604ae0b0a80b2c14e402cb053500b2c0ba402cb031d03c1400ee0b7e003b82e1800ee0cf2003b846b800ee0db2003b8564800ee156e003b8015800ee0d82003b819f800ee0a72003b829a800ee0a62003b8297800ee0092003b8009800ee0086003b8025800ee0baa003b801e800ee0042003b82e3800ee0a46003b8174800ee0dae003b83c1800ee060e003b818e800ee062a003b820a800ee076e003b8182800ee09d2003b84ad800ee15d2003b804a800ee040a003b8169800ee05be003b8462800ee0e92003b861a800ee0586003b80fa81da2004305bf0010c170c004306790010c235c004305310010c14bc0043036b0010c0084007705dd001dc2d6400770693001dc143400770321001dc0ebc0077090f001dc15dc00770197001dc1b7c0e8d0021836c8008615ae002182df800860b860021833c800860baa002183518008615a60021855b800860dba002184ea800860b8a002182e0800860b7a002180ed800860076002185e1800860042016581138059603fa016580b28091e0722024785af8091e0762024782d98091e048e024d81d6809360136024d85918093603aa024d842b80936152e024d81da809360c1e024d85b78282a048f0b5f0123c16cc048f05b70123c076c048f06d90123c2b5c048f05bf0123c170c048f06790123c1754048f06a30123c1714048f05c10123c1ebc048f082b0123c0a5c048f06050123c304c0765) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9750086c1774021b01e30086c13a4021b05210086c1a24021b05b30086c1b64021b0ac90086c2adc021b0ad70086c0dbc021b05330086c14b4021b052b0086c14c4021b05290086c14bc021b02550086c171c021b049b0086c095c021b03590086c0b9c021b05e50086c2ba4021b02df0086c0b4c021b090b0086c0d6c021b02590086c2224021b03390086c0984021b01910086c064c021b0a7f0086c17dc021b01a50086c2294021b0ac70086c043410bd0261846b8098612ea026182ee809860986026180f18098609d202618344809860b660261836c809860b8a026182e0809860b7a026185718098607d20261847780986186a026180fa80986140a02618617809860e6e0261830780986066a026182e980986018602618351830c204b308d7012cc25d404b305dd012cc078c04b304e9012cc1b6404b305c5012cc170404b305bd012cc081404b30c35012cc31cc04b301f5012cc281404b3050b012cc30bc04b3060f012cc174c04b30335012cc065404b300c3012cc1a8c1861025782908095e12b6025781088095e15d20257816f8095e05a6076a812ac14e404ab0535012ac0ba40f05024f80f18093e090e024f81b38093e0a5e024f824d8093e0986024f838c8093e1452024f80c882342048f003b0123c0e54048f06d90123c1714048f05c10123c16f4048f05b90123c16d4048f05bf0123c170c048f06790123c2754048f0b530123c16bc048f0c3f0123c00ac048f03e30123c1484048f) (ReplayFast.packedGroup 0 0x21b05bf0086c170c021b06790086c235c021b))))
def a5 : List (Nat × Nat) := [(16,0x32e87141fc0f3070828013c09d03f81f408002c00f806002200e), (29,0xcba1c507f03cc13c07f016008403e011), (134,0x197438a100079838419e0ad050027813a09903f810406001e), (157,0x1a1c2c00f307003301820ad050027413208003e81840bc050), (178,0x1fa0f3070830417809d), (254,0x8003f41e60c10568274132040), (291,0xcba1c507f03cc13c07f02000b0042011), (294,0xaa808003e81e40e206e028013c09a04501c00a4022008), (295,0x1c0c2f817807981fc0fa07903881a00c8041), (297,0x65d0e283cc19a0c1056828013a09904802000e206e02f0140060029), (298,0x2000fd079838417809d), (300,0x7032fc87141e60d806482b414009d04c823410807f0320178082030), (304,0x38187141e60d806482b414009e04e826410807f03e81d80c805e026810406001e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6090088c1834022303ef0088c28d402230be102ee403ce0b9a00f38280803ce067e00f385e8803ce0cda00f382e5803ce0b9e00f38066803ce002600f38021803ce009600f381d7803ce077200f3813a803ce183a00f385f0803ce075a00f381d8803ce14e203bc805ac0cc4016b06d9005ac1714016b05c1005ac16f4016b05b9005ac16d4016b0bfb005ac0edc016b004301f54028e005600a380178028e007600a382df8028e0b8600a3819d8028e170200a382e88028e0b9e00a382e68028e0b9600a3819f8028e0db200a382e28028e0b8200a382748028e123600a382828028e130200a381ac8028e014600b5805a803ce009200f38025803ce0c0e00f3820a803ce00da00f382db803ce012a00f38477803ce09e600f3851e803ce05d200f38358803ce115600f3861a803ce087600f38245803ce109600f38111803ce037e00f38392803ce06ae0a1c805ac00ac016b002f005ac028c016b033f005ac1734016b0505005ac2604016b0359005ac00ec016b05bf005ac170c016b0679005ac235c016b05cb005ac173c016b00cd005ac1744016b03e3005ac0fac016b0015005ac11f4016b048f005ac0264016b0baf005ac2d64016b00e7005ac06ec015900a3848d8028e09d200a3801d8028e0b7e00a382e18028e0cf200a382e88028e0b9a00a3819f8028e110600a383368028e176a00a386028028e02ae00a383fe8028e00da00a380258028e07c600a384778028e09e60c348036c14ac00db05290036c1c2c00db052d0036c00f400db04a1044d400ee0676003b85c0800ee0ba2003b82e6800ee067e003b829d800ee0a6a003b82dd800ee0b6e003b82d9800ee115a003b85ae800ee0092003b8021800ee1146003b85af800ee0cda003b8285800ee09d2003b83fe800ee127a003b8477830d2005f002b0017c0cfc005f053b0017c14d4005f036f0017c0dc4005f003b0017c16ec005f05b70017c16cc005f08ad0017c2d74005f05210017c0124005f00130017c010c005f004b0017c1754005f08a30017c2d7c005f014b0017c142c005f04e90017c240c005f04ff0017c0254005f06a50017c0d04005f005f0017c0ff4005f0b570017c16bc005f002f0036c1c6c00db0a5b0036c23bc00db08b90036c0ce400db0c350036c107c00db017d0036c036400db008b0036c02d400db03350036c088c00db07c90036c227c00db006d0051c01fc014700a30079c11fc18b900b5820f802d606e200b581b7802d613fa00b5840e802d60b0200b5826c802d60d8a00b58079802d6107200b5801e82aaa005f039f0017c16ec005f05b70017c16cc005f03fd0017c2d5c005f05af0017c30fc005f0b5f0017c1484005f04e90017c0254005f08a30017c142c005f03710017c14d4005f053b0017c240c005f0b5d0017c1754005f014b0017c0cc4005f052d0017c14a4005f052f0017c2284005f00d30017c04ac005f03590017c02d4005f01110017c2c24005f079d0017c2eb4005f043f0017c0814005f03350017c2eec005f05e10017c00bc0f910111819c804460c6201118265804460f920111819a8044613fa011183a782072016b050b005ac1754016b0181005ac04440169012b85af804ae0676012b85b1804ae0b06012b8102818c20223052d0088c14a40223052b0088c22d4022305f90088c235c022305d50088c0dc40223036b0088c25b4022301fd0088c0c6c0223043f0088c0db40223067b0088c2f0c0223070d0088c0484022306ab0088c026c164500b580e1802d6036200b58296802d60a5200b58295802d6116a00b582fc802d611ae00b58225802d6015a00b5842b802d6178600b5818f8065a00bf05bb002fc16dc00bf05b3002fc2d7c00bf04e9002fc148400bf053b002fc14d400bf08a3002fc142c00bf04ff002fc0d0400bf0371002fc240c00bf0b5d002fc175400bf014b002fc0cec00bf06c1002fc14a400bf052f002fc316c00bf0165002fc283400bf0527002fc0b7c00bf09fd002fc1cdc00bf086f002fc0cd400bf0329002fc07d400bf0729002fc30d400bf08ef002fc081400bf08a1002fc2d8c00bf0889002fc034c00bf0359002fc0ce400bf07c9002fc00e400bf006d002fc02d400bf01b1002fc02b400bf08d7002fc19e400bf005f0088c0d2c0223008b0088c2b840a8100ad82ee802b6109605c6802fc1ca400bf036f002fc14ec00bf0537002fc2a6c00bf0af7002fc22bc00bf07cf002fc044400bf00ad002fc1bc400bf03a5002fc115400bf05af002fc122c00bf0c3f002fc1f4c00bf0589002fc0d0c00bf005f0095c2b84184d00ad80d3802b6092a00ad8056804ae08ea07e48086c235c021b06a30086c1774021b05c70086c076c0ad5003b8198800ee0056003b8360800ee067e003b836c800ee0b8a003b82e0800ee0b7a003b82dc800ee0b6a003b801d8043607c6010d829080436048e010d84a680436002a010d85fd80436021a012b810882122021b010d0095c16fc025705c30095c19e4025708d70095c25d4025705dd0095c1b6402570ac90095c2adc02570ad70095c179402570ae90095c0b7c025702d30095c095c025702590095c0d6c0257068d0095c231c025708bf0095c174c025703590095c171c025703230095c130c02570bc30095c1aac0257012b05434096605be02598290809660d12025982d98096611ae0259812c8098604c2026b84ad809ae05da05c6812bc0b4c04af02df012bc19e404af08d7012bc25d404af05dd012bc078c04af04e9012bc148404af0689012bc16cc04af0371012bc0dbc04af06d9012bc171404af05c1012bc16f404af0533012bc14b404af052b012bc14c404af0529012bc14bc04af0195012bc064404af0193012bc183c04af0a7f012bc17dc04af0505012bc281404af08a5012bc1d5c04af0c35012bc06ac04af02b1012bc30ac04af08ef012bc081404af03e9012bc222404af095b012bc02fc04af06f9012bc0d6404af02ed012bc0be404af02cd012bc171c04af02cb012bc0d8c04af0373012bc1a34138d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17f056c400ee0d12003b82d9800ee0b6e003b82dd800ee0b7e003b82e1800ee0cf2003b828e800ee02ca003b81fa800ee0a5a003b8295800ee0a52003b82e7800ee176a003b8575800ee180a003b85f0800ee019a003b8634800ee06da003b81f9800ee02d6003b80ca801ea005f03310017c00ac005f033f0017c1b64005f05c50017c1704005f05bd0017c16e4005f05b50017c14b4005f052b0017c14a4005f002f001dc172c007705cd001dc173c007705d1001dc00ec014705bf0051c170c014706790051c235c014700a30079c2fec01e700b50079c19b401e70bb50079c2f4401e705010079c31a401e700f30088c1a24022303e30088c278c022305b30088c09d402230c1d0088c01640223) (ReplayFast.packedGroup 2 0xf38007803ce15b200f38478803ce038200f381f0803ce191600f3841580f92014701db0051c1754014705bf0051c170c014706790051c1b6401470ad70051c1a8c01470ad30051c14b40147052b0051c14a4014706cd0051c31a4014709990051c05ac014709090051c1ad40147))))
def a6 : List (Nat × Nat) := [(23,0x3f81e609e03f80b0042011), (29,0x1c407983841820a004f02740fe04001c00dc05a01e), (47,0x32e07141fc0f307082b414009e04e81fc0c0040014806002200e), (54,0x35783cc1c0060), (81,0x197438a0f307802ec13c07f03e81e408002d00c804401c008), (86,0x1dac2f80fc07c01fc0b803b), (90,0x1e60c004f0260042011), (121,0x1e60e106082ec13c08003f81e40d805e028013c09a04001e00dc06002d00f004401c008), (134,0x1c0c2fc0fc07c03cc0fe06402f013c07c03b), (149,0x5d006e03681820ba056827813a018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1d00bfc081c02ff02b700bfc18c402ff0c3500bfc20ac02ff01f300bfc1e5c02ff088503bd403ce06ae00f38294803ce181600f381b6803ce09d200f3828e803ce0a7600f3829a803ce0a1600f3827f803ce068200f38296803ce0a5600f3845a803ce0a5e00f382fc803ce00da00f3845d803ce0d4600f38079805fe181a017f80e3805fe03aa017f80eb805fe02fe0247804b8091e17860247818f8091e0892024782418287202ff049f00bfc0db402ff034700bfc2bfc02ff0af500bfc22bc02ff0bc300bfc153402ff031f02ad403ce0a5a00f38294803ce0a5600f3845a803ce0bf200f38036803ce117600f38351803ce11ae00f381b8803ce06da00f382e3803ce0cf600f384b6803ce063600f380ca803ce087e00f38223803ce0f9a00f380b6803ce012e00f380ea82bca014700d70051c0db4014704e90051c14740147053b0051c14d40147050b0051c13fc014703410051c0d1c0147052d0051c14a40147052b0051c22d40147052f0051c173c01470bb50051c2f4401470c050051c26040147087d0051c1244014703590051c17e4014704470051c2684014708d70051c107c0147026d0051c20440147040b0051c1344014704cd0051c11fc0147065b0051c1dec014707370051c0ce4014703350051c290c014700a30079c171c01e7067b0079c0bac01e7015b0079c10fc01e7016d05774028e06da00a381b38028e0a5e00a381b58028e034e00a380b58028e0f2a00a3849b8028e0f0e00a381718028e11a200a380d98028e119a0580801dc00bc00770331001dc00ac007706c1001dc0cfc007706d9001dc1714007705c1001dc16f4007705b9001dc16d40077052d001dc14ac00770529001dc2fec007700b5001dc14740077003b0051c004c014700430051c012c01470b5f0051c0ee4014705b30051c0594014705b70051c0efc014705bb0051c16fc014705c30051c19e4014700a30079c035c01e7015f0079c03cc02ff05cf00bfc2ed402ff0aeb00bfc2f8402ff0c6900bfc0db402ff03bd00bfc05ac02ff019500bfc120c00f5015f85af8057e0b66015f82db8057e0b76015f82df8057e0b86015f833c8057e0122015f804b8057e0112015f81d68057e1786015f81d88057e0a12015f81918055a01e705d50079c2d7c01e705b30079c16dc01e705bb0079c16fc01e705c30079c19e401e706d90079c2b5c01e706a30079c052c01e70ad30079c1ca401e70ab70079c2b3401e700d70079c127c01e703ab0079c0e4401e703470079c171401e705c10079c16f401e705b90079c14cc01e705310079c14bc01e700f300afc0ec402bf017f00afc055c02bf050d00afc142402bf03bd00afc0eb402bf0c0900afc076c02bf04c300afc2f1c02bf09ad00afc2a5c02bf015f0123c29fc048f01c70123c2e3c1211017f8296805fe0a56017f8294805fe06da017f8191805fe152e017f8634805fe03aa017f80b581ef202af02a300abc098c054900f382d9803ce0b6e00f382dd803ce0b7e00f382e1803ce0cf200f38351803ce029600f3806b803ce11ae00f381a3803ce0db200f382e2803ce0b8200f382de803ce0b7200f381b3803ce0a5e00f381a4803ce139e00f3855d803ce039200f38040803ce178600f3854b803ce03b600f382ee803ce0a1a00f38487803ce104600f381af803ce18120bf68051c2d7c014705b30051c16dc014705bb0051c16fc014705c30051c19e4014703bf0051c127c014703910051c1b64014705c50051c1704014705bd0051c16e4014705b50051c0eac01470b550051c17c401470c3f0051c14bc014705cb0051c183c014705d50051c2b3401470ad70051c140401470ad30051c052c014706a30051c18ec014703510051c0a44014702970051c1814014703b10051c069c0147006f0051c022401470abb0051c1eec014709c30051c2f0c014701c90051c0204014700830051c02dc0147000f0051c043401470a8b0051c2424014708230051c11bc01470bef01d6400ee016a003b828e800ee0662003b836c800ee0b8a003b82e0800ee0b7a003b82dc800ee0b6a003b85fd800ee067e003b8344800ee07be003b81ca800ee16a6003b84f1800ee0b66003b82d7800ee00b2003b82db800ee187e003b81f7800ee0b76003b80b2800ee0b7e003b81fa800ee0b86003b824f800ee0cf2003b801d8028e0b9600a383078028e0baa00a385668028e15ae00a382808028e11c600a383518028e0c7600a381a88028e052200a3814b8028e07d200a383068028e034e00a380378028e011200a383dd8028e138600a3805b8028e065a00a380078028e0aaa00a382f28028e067200a3817381b5200770689001dc16cc007705b7001dc16ec007705bf001dc170c00770679001dc235c007700b5001dc1474007706d9001dc1714007705c1001dc16f4007705b9001dc16d4007709e3001dc0164007703ef001dc0594007703f5001dc0e54007703df001dc2d4c007705af001dc30fc00770007001dc0cc400770bfb001dc0cfc0077052d001dc14ac00770367001dc14a400770481001dc00ec014705d50051c2b3401470ad70051c2b4c014708e30051c1a8c014700a30079c177401e7050d0079c0c8401e708250079c2ca401e702a30079c0a9401e705810079c0d2c01e702630079c183401e70b110079c273c01e703e10079c061c01e708230079c215418d100a383448028e0b6600a382db8028e0b7600a382df8028e0b8600a3836c8028e0b8a00a382e08028e0b7a00a382dc8028e0b6a00a384f18028e090200a3801d8028e0baa00a3855b8028e0d1a00a3833c8028e15ae00a383518028e159a00a381ca8028e07be00a385a98028e0b5e00a3861f8028e11c600a385698028e159200a381b88028e0a3a00a380b28028e07ea00a3824f8028e068e00a382948028e0a5e00a381b48028e03b600a386098028e07d200a38051803ce0e0a00f38191803ce022200f381f6803ce0db600f380b8803ce01e6015781a58055e01120157844780f920223054d0088c0b9c0dfd) (ReplayFast.packedGroup 3 0x73700bfc149c02ff01f300bfc212402ff0207061a403ce064600f38285803ce0a3a00f3829a803ce0a7600f38481803ce09d200f38360803ce0a6600f38296803ce0a6200f38294803ce0a5e00f38180803ce05be00f3817d803ce05fa00f38293803ce12b600f3858e803ce040e00f3815b803ce0c6200f3861a803ce105600f380f9803ce0f2e00f3844281dea014704e90051c14740147053b0051c14d40147050b0051c13fc014703470051c1b04014705330051c14b4014705310051c14a40147052f0051c035c014700a30079c0dc401e705d50079c1ca401e709030079c2ec401e7014b0079c21bc01e700f300bfc0c8c02ff030100bfc0b7c02ff02fb00bfc0bf402ff052700bfc256c02ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17f8274805fe09fe017f819b805fe0676017f8297805fe106e017f84cb805fe0e6e017f8293805fe0ae2017f8124805fe12da017f8584805fe040e017f8224805fe054e017f8225805fe045e017f85b1805fe15c2017f8450805fe06b20b0e8079c142c01e7051d0079c14d401e7053b0079c240c01e705290079c14bc01e700f300bfc20dc02ff) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17f829a805fe0a76017f82e5805fe06e2017f8481805fe0852017f84fa805fe186a017f82ea805fe0a5a017f8294805fe0a56017f845a805fe0bf2017f845d805fe0d46) (ReplayFast.packedGroup 0 0x17f8036805fe0b86017f82df805fe0b76017f82db805fe0b66017f8285805fe0a3a))))))
def a7 : List (Nat × Nat) := [(29,0x3f81e609e04c01fc042011), (81,0x4041fc0f3060828013c09d04c81fc0c004001b80b403e011), (121,0x8083f81e60e106283041520a004f0274132040), (136,0x38a10007c03841a80d0066828013a098), (171,0x4001820bc05c02bc140040), (175,0x3cc1c20c105e028013004001880b4030011), (191,0x1e60e006c03041520a004e826410007f0300178080036)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19500d9c0d5c17cd017f81b5805fe03c6017f8243805fe0d12017f82d9805fe0b6e017f82dd805fe0b7e017f82e1805fe0cf2017f846b805fe0db2017f848d805fe0ba6017f856b805fe156e017f8346805fe0d46017f8107805fe07d2017f828b805fe0dc2017f81f3805fe01860b8880acc13a402b3012500acc0b9c02b303ed00acc1b1402b3058100acc0b7c1921012581b58049603c601258243804960d12012582d9804960b6e012582dd804960b7e012582e1804960cf20125846b804960db2012585ec804960ba60125856b80496156e01258564804960d1a0125835180496041e012581f48049618fa012581f38049601860b88801cc00ac0073003b001cc13a40073002f001cc0d1c007306c1001cc0cfc007306d9001cc14ec00730535001cc14b400730529001cc14bc0073051d001cc142c007304ff001cc00e4024b00490092c2534024b00150092c220c024b00db0092c038c024b00df0092c1a24024b06930092c0594024b036f0092c0dc4024b05b30092c0fcc024b03f50092c240c024b0bb10092c16dc024b04c30092c16ec024b05bf0092c2b5c024b05c30092c19e4024b00a30092c1604024b05270092c0b3c024b02e70092c2124024b0b090092c03e4024b02070092c0aec024b0bc30092c18c4024b027d0092c31f4024b03e70092c0c8c020b07a10082c0d6c020b075b0082c1c3c020b035f0082c0d8c178d00f98355803e602d600f980ac803e616da00f984bd803e60346024e8051c0b7c106d00398015800e6007600398274800e60a3a0039829d800e60a6a00398285800e609fe00398017800e6068e00398198800e6067e00398296800e60a5600398294800e60a5e00398051800e6109a00398585800e61652003980ab800e606e2003982ea800e6069600398481800e6176200398019800e6049200398125800e60cfe003983bd800e60e6e00398377800e6066a0039801c803e60efa00f982a6803e60ee60962801cc0d1c0073051d001cc142c0073084d001cc0dc40073067f001cc13a40073053b001cc14d4007304ff001cc14bc00730bb1001cc240c0073094b001cc0dbc00730341001cc1b040073052d001cc14a4007302df001cc160400730527001cc0494007300f7001cc0b3c007302e7001cc212400730b09001cc250c007307a1001cc0cb400730207001cc0ce40073035b001cc18c400730c7d001cc03e4007307c9001cc00e4020b01810082c0664020b07cf0082c041402ff015500bfc251c02ff094900bfc288c02ff01df022a4055608a2015582278055613e2042a807cc0f9401f303f1007cc0fd401f3017d007cc077401f3016b007cc127c14ed00a380158028e007600a382748028e0a3a00a3829d8028e0a6a00a382858028e09fe00a380178028e068e00a3819f8028e0a5e00a38051803e6147a00f981b8803e601e60bb08051c028c01f30689007cc16cc01f305b7007cc16ec01f305bf007cc170c01f30679007cc0db401f3002b007cc00ec01f304e9007cc147401f3053b007cc14d401f3050b007cc13fc01f3002f007cc0d1c01f3033f007cc1b6401f3052f007cc01b401f30017007cc03e402ab073700aac21bc02ab0b4300aac133402ab04d700aac204402ab0c3500aac20dc02ab099700aac092402ab057100aac2f4402ab02a700aac0fcc02ab037100aac175402ab0ad700aac2adc02ab0ae900aac0a4402ab029700aac25b402ab0a0300aac1a8c02ab020700aac0fa402ab03e500aac0fd402ab095b00aac0d64161d00f98344803e60b6600f982db803e60b7600f982df803e60b8600f98036803e60cf200f981b6803e609d200f9828e803e60a7600f9829a803e60a1600f9827f803e6068200f981a3803e60db200f98297803e606ae00f9807c8055602aa017f81b8805fe0baa017f856b805fe156e017f82a6805fe1762017f84b6805fe1406017f8351805fe0ab6017f81fa805fe1046017f824f805fe07e2017f804b805fe02d6017f8486805fe14ee017f80c7805fe065a017f83ef805fe06b2095a80aac13a402ab051d00aac14ec02ab053500aac142c02ab04ff00aac0d0402ab05cb00aac173402ab05cf00aac174402ab066d00aac2ed402ab098100aac1ab402ab03f100aac0d6402ab021500aac0fd402ab0bd500aac05ac02ab08d900aac069c02ab02e300aac1e1c02ab087100aac160402ab01b300aac0f8402ab047f0517403e60d1200f982d9803e60b6e00f982dd803e60b7e00f982e1803e600da00f9833c803e611ae00f981b6803e609d200f9828e803e60a7600f9829a803e60a1600f9827f803e6068200f981f6803e6001e00f9807c8055606e2015582e780556176a015586028055612c2015582488055607e20155833d80556165e015585e98055602aa06aa807cc0fb401f30689007cc16cc01f305b7007cc16ec01f305bf007cc170c01f3006d007cc0db401f3050b007cc147401f304e9007cc0d1c01f30331007cc14ec01f30535007cc14b401f30529007cc14bc01f30903007cc258c01f30525007cc2e0c01f30359007cc1dcc01f300f900bfc175402ff031b00bfc1a3402ff03f100bfc1f7c02ff009700bfc05b402ff018f035a4028e06da00a380158028e007600a382748028e0a3a00a3829d8028e0a6a00a382858028e09fe00a380178028e068e00a381988028e067e00a382968028e0a5200a382958028e116a00a382978028e002600a380258028e0146017f82e5805fe06e2017f82ea805fe1206017f85d8805fe0296017f8079805fe0bf2017f8036805fe0852017f82e1805fe1176017f857b805fe13ea017f82df805fe186a017f82dd805fe02fe022781178089e12c6022783b98089e0636022782238089e044e0247820f8091e15c20a088117c01b4045f05c30117c16fc045f04e90117c1474045f053b0117c14d4045f050b0117c13fc045f03470117c14bc045f03710117c2ec4045f054d0117c25b4045f0b090117c156c045f044b0117c0ce4045f022f0123c208c048f08a10123c3054088d) (ReplayFast.packedGroup 3 0x483003d404960a4601258174804960dae012580ac8049617b2012584ad804960d0a0125815d80dc2002b0039000ac00ec002b002f000ac0d1c002b002b000ac0cfc002b0049000ac2534002b00150092c049402ff052300bfc0ba402ff06d700bfc056402ff0bd900bfc256c02ff068500bfc0aec06e1012585ac8049607ea0125809280fca02b3052300acc0c6404a9012580f18049609d2012581a3804960986012580bf804960682012580d980496024a015980ac8089e05ce022781b88089e07da022782e58089e0b9e022782e88089e02e202278401821d2036704f700d9c121c0367052f00d9c18fc0367081100d9c0dc4036704cd00d9c172c036705cf00d9c17440367070900d9c1d5c0367))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfb854f803ee0a2e00fb82ea803ee15ae00fb855b803ee113200fb8569803ee0d1a00fb8351803ee01a600fb8086803ee07aa00fb80e8803ee03ae00fb80ec803ee121200fb84c4803ee109600fb8468803ee032200fb80a8803ee01f6012f83bb804be023a012f8097806ce0956065e80bfc076c02ff05cb00bfc173c02ff0ba300bfc065402ff) (ReplayFast.packedGroup 1 0xfb821d803ee087200fb80ed803ee114600fb82df803ee0b8600fb833c803ee0db200fb82e2803ee0b8200fb8303803ee0b6e00fb81ce803ee067600fb81b3803ee0a5e))))
def a8 : List (Nat × Nat) := [(10,0x3f81e609e03f8104042011), (28,0x3f81e60c104f01fc042011), (81,0x1c20c906082a413a099), (124,0xe060f304001fc0fa079038819009204502080e006002d), (125,0xfc07c03cc1800bd04e81fc0c0040016807c02200e), (130,0x4001e20ec07083701a00b0054828010007f03c81d007c037), (146,0x3f41e60e1056028013a099), (170,0x17807e03e01e60f005b01fc0e0049), (172,0xfd07983c41c209d), (191,0xe061c407981fc0fa07903881b006001f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c1001cc201400730ad7001cc1a8c00730ac9001cc2adc00730acd001cc0dc40073092b001cc2ae40073036d001cc0de400730143001cc13a40073051d001cc142c0073064d001cc0cec00730533001cc14c40073052f001cc0da400730795001cc25b400730385001cc25c4007309fd001cc00e40077037d001dc13bc00770c91001dc0dfc00770963001dc0d5c0077016d001dc0d64007707df001dc074c0077018f001dc1ad4007707c3001dc0d2c007706cd001dc053c007702a7001dc0e0c00770a7f001dc0d44007701ad0608400e6066a00398350800e616c2003982d9800e60b6e003982dd800e60b7e003982e1800e60cf200398397800e613da00398351800e60db2003982e2800e60b82003982de800e60b72003982da800e606f200398354800e6028600398285800e606ea003981bd800e616aa003982d8800e6187a0039828e800e606ce00398297800e60916003980ad800e60072003b8591800ee0f86003b81a5800ee011a003b8366800ee02c2003b8153800ee0702003b81c1800ee11a2003b81a8800ee052e003b80c8800ee0e46003b8236826f20073048b001cc13a40073051d001cc142c0073064d001cc0d040073052d001cc14ac00730529001cc060c0073018d001cc063c007301a3001cc27fc007305f7001cc229400730139001cc041c007307df001cc047400730357001cc1cdc00730329001cc135c007307dd001cc117c0b11001580158005609d20015828e800560a160015832680056066e00158009800560d42001585b0800560b66001582db800560b76001582df800560b860015833c8005611ae001583978005606f2001581c78005606760015819f800560db2001582e2800560b82001582de800560b72001582da8005606ba001583498005602ca0015800a800e60fd6003982ee800e6071a003981b8800e60baa00398566800e615ae0039855b800e615920039809b800e603b600398351800e60d5200398017800e6064600398079800e613da0039831f800e606fa0039856a800e6141a00398245800e602b6003981c2800e616d60039829e800e602d2003980c9800e60f6e0039860b800e603460ac28017c1754005f03710017c142c005f06a10017c2d84005f05b30017c16dc005f05bb0017c16fc005f05c30017c19e4005f072f0017c1474005f033f0017c2c2c005f00330017c2ca4005f01570017c0d2c005f09ed0017c0c0c0701001380158004e06760013819f8004e0a5a001382948004e0a560013845a8004e11ee001382998004e0a6200138009800be0b92002f81fb800be08b2002f846b800be0092002f8021800be0096002f833c800be087a002f81e0800be16ee002f8226800be0b86002f828e800be0a16002f8349800be02ca002f82df800be0c9a002f822b800be13de002f82dd800be0682002f82db800be002a002f81b8800be1296002f82ea800be15ee002f8017800e6161600398019800e61652003980ab800e6069600398229800e6113a003984b3800e603d20039801c800ee141a003b8424800ee115a003b8196800ee093e003b80b5829da0073052d001cc14a40073052b001cc22d4007308f7001cc147400730165001cc27bc00730693001cc115c007301e9001cc1724007308d7001cc19e400730015001cc2a6c007308bd001cc0dc4007303a7001cc100c007305c3001cc16fc007305bb001cc16dc007305b3001cc2d5c007305af001cc30fc0073050b001cc14bc00730445001cc149c00730905001cc0b7c007300a3001cc061c0073088d001cc22ac00730b1b0376400be0b92002f846b800be0cf2002f821e800be002a002f82ea800be15ee002f84a5800be06e2002f81b7800be074e002f8201800be0b86002f82df800be0b76002f82db800be0b66002f85ab800be0b5e002f861f800be0a5a002f8294800be0a56002f845a800be11ee002f828e800be02ca002f84f7800be0d26002f822b800be0986002f8285800be0c9a002f822c800be0a66002f8298800be06da002f8191800be01e6002f8229800be0c7e002f8455800be12ce002f8506800be0916002f85cb800be088a002f81ab800be049a002f819481cda002b050b000ac21f415d5001381988004e00560013819f8004e0db2001380178004e068e0013801d8004e00720013800a8004e1146001381f58004e0b7e00138009803ee009600fb82e1803ee086a00fb833c803ee11ae00fb8092803ee087600fb85ac803ee093e00fb821c803ee03b600fb8261803ee01f6012f8097805460b96015182e78054617460151848d805460d7e015180ca8054609060151823680546034e015181a08054606b20151817380546015a015184948054603b201518316805461482015182a280546094a06dc8097c0d1c025f01250097c10ec025f03eb0097c1b64025f05c50097c1704025f053b0097c14e4025f06cb0097c04bc02a3089900a8c05440367035100d9c035c0367028d00d9c0a2c0367042700d9c139c036707fd061a405461146015182df805460b860151833c805460db20151856b805460baa0151835180546156e01518346805460d96015181a380546024a0151821d805460986015180ed80546093e01518274805460a5a01518295805460a52015182978054602a201b381aa806ce02e201b3838e806ce12c601b38452806ce06b201b382fb806ce0cca01b380ec8244a02a308a300a8c16fc02a305c300a8c19e402a306d900a8c2b5c02a305d500a8c1a8c02a30ab700a8c1a3402a306cb00a8c0dc402a3012500a8c10ec02a3052f00a8c10cc02a3090900a8c0b9c02a3015100d9c06540367042700d9c1b8403670c7d05d8405460986015180ed805460f9a015180eb8054613e20151843680546084e015182458054618fa04068097c228c025f05bf0097c170c025f06790097c1b64025f0ad70097c1754025f06a30097c2adc025f068d0097c076c025f03eb0097c14b4025f071b0097c034c025f03d50097c10cc025f02e70097c2124025f0b1d0097c081c0c61) (ReplayFast.packedGroup 3 0x3b818b800ee0076004385848010e067200438021801260c7e004981be8012604a600498108801260696004983668012612b6004983188012605720049827381d12008706a10021c2d84008705b30021c16dc008705bb0021c16fc008705c30021c19e40087038f0021c1b64008705c50021c17040087052f0021c13bc0087037f0021c2aec008703810021c2f34008702a70021c0a4c00870c1501c1400ee0db2003b8564800ee0a16003b8274800ee0a3a003b8350800ee0a5a003b8294800ee0ee6003b8574800ee12f2003b84b1800ee05c6003b8102831ca007306a1001cc2d84007305b3001cc16dc007305bb001cc16fc007305c3001cc19e40073072f001cc27b40073038f001cc1b640073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39833c800e6071e0039836c800e60d8200398402800e615ae00398351800e60b8a003982e0800e60b7a003982dc800e60b6a00398564800e606f200398566800e60d52003981b8800e612560039855c800e606da003980a1800e609d20039828e800e60a1600398326800e611ae00398397800e60a5a003984f6800e60072003b82ee800ee0cf6) (ReplayFast.packedGroup 0 0xe60d42003985b0800e60b66003982db800e60b76003982df800e60b86))))
def a9 : List (Nat × Nat) := [(9,0xfe0798278042011), (10,0x7f03cc1c20c104f0264080021), (23,0xe284001e60c104e82640fe079020008402000e), (28,0x10107f03cc1e00e0060828013c09d04c813c080010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b30017c16dc005f05bb0017c16fc005f05c30017c19e4005f08d70017c1cbc005f03750017c0e3c005f05330017c14c4005f052f0017c1754005f0acd0017c2b5c005f0ab70017c2b24005f068d0017c1aa4005f06a30017c00ec005f002f0021c0db4008703230021c0c84008709ed0021c177400870ad50021c1234008704c30021c0124008700430025c0df40097004b0041c1ca401070a970041c2f1c01070b1f0041c07640107014f0041c11c401070a29053f4012e0d42004b81c78012e0092004b85b08012e0b66004b82db8012e0b76004b82df8012e0b86004b833c8012e0d46004b81bc8012e0db2004b82978012e0e46004b831d8012e052e004b81488012e0702004b81c18012e1576004b85488012e1462004b81bf8012e0bca004b81b0820d2009303790024c0d44009300d70024c18ec0e45004380ad8010e0d42004385b08010e0b66004382db8010e0b76004382df8010e0b860043833c8010e0db20043856b8010e0d46004382e28010e0b82004382de8010e0b72004382da8010e1592004381bc8010e159a004383548010e156e004383468010e178e004383918010e0c760043814b8010e07020043804680c0a007706a1001dc2d84007705b3001dc16dc007705bb001dc16fc007705c3001dc19e40077038f001dc1b6400770ad7001dc1a8c00770ab7001dc1a34007708d7001dc0dec00770533001dc14c40077052f001dc0d340077050d001dc142400770501001dc17740077037d001dc1c8c007701db001dc0654007704c3001dc035c00770c37001dc320400770bc7001dc242400770471001dc054c007706af001dc069414fd002f8350800be16c2002f82d9800be0b6e002f82dd800be0b7e002f82e1800be0cf2002f82ea800be071e002f836c800be15ae002f8351800be0b8a002f82e0800be0b7a002f82dc800be0b6a002f8564800be159a002f8354800be156e002f8346800be11ae002f81ba800be06f6002f85aa800be0b62002f861e800be067e002f81b3800be0a5e002f8594800be0546002f80ab800be0696002f81c0800be005e003b81be800ee0076004380cb8010e06fe004386048010e14ba004380cd8010e0102004380418010e0dbe0043858a8010e0b020043850b8234200770b61001dc16cc007705b7001dc16ec007705bf001dc170c00770679001dc235c0077072f001dc27b40077067d001dc0c0c0bb9002f836c800be0b8a002f82e0800be0b7a002f82dc800be0b6a002f8350800be16c2002f82d9800be0b6e002f82dd800be1592002f82ea800be159a002f8354800be156e002f81c7800be0b7e002f82e1800be0d1a002f856b800be0cf2002f8397800be0a5e002f82bb800be04fa002f81bf800be13da002f856a82aea002b0013000ac1a84002b0b61000ac16cc002b05b7000ac16ec002b05bf000ac170c002b0679000ac235c002b0379000ac0e3c002b002b000ac1474002b033f000ac1b64002b05c5000ac1704002b05bd000ac16e4002b05b5000ac13a4002b050b000ac1934002b00150017c00e4005f084d0017c2c2c005f03710017c1754005f0acd0017c2b24005f00330017c1aa4005f002f001dc1774007706df001dc25540077024b033e400e6125600398274800e60a3a00398285800e60c9a00398350800e616c2003982d9800e60b6e003982dd800e60b7e003982e1800e60cf200398397800e606ea0039836c800e60b8a003982e0800e60b7a003982dc800e60b6a003981bd800e616aa003982d8800e6187a003981bc800e6071e00398297800e606da0039801c800ee0baa003b82e5800ee0b9e003b85da800ee17a2003b84f6800ee0076004380ba8010e0d56004381c08010e179a004381338010e06fa004381bf8010e10220043823f8010e0922004382668010e14d20043839b8010e0252004380968010e0bca004382c08010e0d5a0043817182f520077050b001dc260400770359001dc1a8400770b61001dc16cc007705b7001dc16ec007705bf001dc170c00770679001dc1cbc00770bb5001dc27b400770ba3001dc3014007705d1001dc173c007705cb001dc0db400770143001dc13a4007708d7001dc1b640077003b0021c171c0087067b0021c1ab4008709a50021c0e14008701d30021c0754008701290021c2c8c00870b4b0021c1f7c0087037d0021c0d5c1921003b81ac800ee09d2003b828e800ee0a16003b8326800ee0682003b82d9800ee0b6e003b82dd800ee0b7e003b82e1800ee0cf2003b836c800ee0b8a003b82e0800ee0b7a003b82dc800ee0a5a003b8294800ee06d6003b832e800ee0ee6003b80e2800ee03b2003b810a800ee1182003b832d800ee06c2003b80b5800ee1802003b8143800ee11020a8e801cc0db4007306a1001cc0de40073038f001cc24ac00730143001cc13a40073051d001cc142c0073064d001cc2d84007305b3001cc16dc007305bb001cc16fc007305c3001cc19e4007306c1001cc1b640073052d001cc14a400730805001cc2ae400730ad7001cc2b24007306a3001cc00e400770655001dc0c6c0077031f001dc0d440077038d001dc00ec008704ef0021c010c0093077304b14010e0d42004385b08010e0b66004382db8010e0b76004382df8010e0b860043833c8010e11ae004382ee8010e06a2004381c78010e0db20043856b8010e0d46004382e28010e0b82004382de8010e0b72004382da8010e1592004385668010e0d520043855b8010e06e2004380a18010e09d2004381bd8010e06aa004385848010e0a9a004384848010e0672004382ad8010e186e004385a18010e052e004381488010e066a004381c08010e0706004383e48010e03860a4c801dc1a8400770b61001dc16cc007705b7001dc16ec007705bf001dc170c00770679001dc235c007705dd001dc1b6400770ac9001dc2adc00770ad7001dc0dc4007704e9001dc14740077050b001dc193400770375001dc0dec00770367001dc18fc0077037d001dc122c00770bc5001dc04ec0077054d001dc156c12fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15801580056067e0015836c800560b8a001582e0800560b7a001582dc800560b6a00158350800560a3a001585b080056123a001581c78005606f6001581bc800560b66001585aa800560b6e001582dd800560b7e001582e1800560cf2001583978005611ae0015800a800be0be2002f8023800be1256002f80b2800be071a002f80178010e176a004385e88010e180a004385f08010e13da004382ee8010e006a004380bf8010e04ce004380b580dfa005f06a10017c004c005f002b0017c1474005f03790017c2474005f06d90017c1714005f05c10017c16f4005f05b90017c16d4005f037b0017c2d54005f00150017c17c4005f00470017c24ac005f01650017c0e34005f00250017c2d84005f) (ReplayFast.packedGroup 2 0x10e034e004382368010e0db2004382e28010e0b82004383038010e1352004383278010e03b2004384918010e132a004382818010e0c7a00438622810ca005f01db0017c0dac005f03650017c1b34005f007b0017c059c005f0c010017c1aac005f014f05a2400560026))))
def a10 : List (Nat × Nat) := [(10,0x1fc0f30608278080021), (23,0x70307982ec13c07f03e81e40ec07102000f8076038), (28,0x4041fc0f3070030414009e04e8264080010), (29,0x38a0fe079830417207d027807c02c010), (33,0x1e60f106783001780b7057028013a09104001fc0fa07603a01b808003e01d80e006e016), (36,0x7982e013c09804801fc07e010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52f0012c22b4004b08110012c1244004b06e10012c0edc004b00250046c011c011b04890046c24ac011b06d30046c1efc011b01810046c0754011b09d10046c1f24011b00ab03e5401fe1882007f8339801fe18b2007f8343815ba009700150025c0fac0097043d0025c1b64009705c50025c1704009706c10025c00ac009700130025c00bc009700430025c2264009700d30025c101c009708a30025c16fc009705c30025c19e4009705d50025c2b5c009706a30025c2adc0097068d0025c2b34009706cb0025c0dc40097039d0025c0fec009706070025c16dc009705b30025c2d5c009705af0025c30fc009709e90025c0cfc009703670025c0d24009707930025c2564009704f90025c1414009705070025c0edc009704390025c011c0097092b0025c251400970ae90025c1a0c0097034b0025c042400970bc30025c05640097027b0025c10ec0097004104564010e080e004384518010e0b7e004382e18010e0cf2004382ea8010e0db20043856b8010e0d46004385668010e073a004381fd8010e0b8a004382e08010e0c0e004382db8010e0b66004385ab8010e0b5e0043861f8010e07d6004383658010e0c960043855b8010e0d1a004381b88010e13d20043819f8010e0a66004382988010e0a5e004386388010e076e004380128010e008e004384958010e0086004b81058012e10b6004b81a58012e04f6004b81348012e086e004b83688012e0836004b856a8012e0da6004b806c8012e1366004b83df8012e14fe004b80ea8012e15e20c108021c101c008706cb0021c31c4008703b70021c1224008707290021c228c008705bf0021c170c008706790021c1754008706d90021c2b5c008706a30021c310400870acd0021c0e74008703fb0021c1714008705c10021c181c008705b70021c16cc00870b570021c16bc00870c3f0021c0fac0087064b0021c2adc0087068d0021c0dc4008706730021c235c008703670021c14a40087052f0021c22b4008700430025c10ec0097004b003fc023400ff041b003fc036400ff0a83003fc010400ff007f007dc177401f707c9007dc1ce401f702dd007dc0ce401f7082d0293403ce0cf200f38351803ce0d1a00f38296803ce0a5600f38294803ce0a5e00f3847c803ce122600f38452817da011b03090046c0a741909004b836c8012e0b8a004b82e08012e0c0e004b82db8012e115a004b824f8012e080e004b84518012e0b7e004b82e18012e0cf2004b82ea8012e15ae004b83518012e086e004b83668012e0da2004b856a8012e0da6004b80b58012e139a0c168021c31c400870c410021c14ac008702e90021c1b5c008701590021c27e400870b210021c083400870c750021c1ed4008704f90021c2d940087056303c6400be002a002f8451800be0b7e002f82e1800be0cf2002f846b800be0db2002f82e2800be0b82002f8303800be0b6e002f82d9800be07d6002f8009800be13d2002f821e800be0056002f819d800be0d82002f819f800be0a56002f8294800be0b9a002f82e7800be0ba2002f85c0800be1746002f849d800be005e004382e38010e0096004380418010e086a004380238010e16be004382748010e18e2004382828010e0412004380fb8010e11be004383ab8010e115a004383be8010e09220043816a8010e03f2004383b28010e042e0043820d8010e0086078c8041c101c0107093b0041c10e4010705d10041c173c010705cb0041c228c010705bf0041c170c010706790041c1b64010705c50041c1704010706070041c0b5c010701590041c10dc010706cd0041c28d40107041b0041c085c010700830046c084c011b020b03b14020e02b2008381748020e0ba2008382e78020e1146008382df8020e0b860083833c8020e0db2008382e28020e0b82008383038020e0b6e008384568020e13f2008382488020e16420083819980b22009706d90025c1714009705c10025c27a40097033f0025c140c0097063d0025c31c400970c410025c0edc009700470025c24ac009702d70025c0ba400970c550025c27e40097020d06214010e06920043800a8010e1146004382df8010e0b860043833c8010e11ae004383608010e0056004380098010e087a004380178010e0b8e004382e58010e0db2004382e28010e0b82004384f48010e12760043821c8010e032a0043819d8010e1702004382e88010e0b9e004382e68010e073a004381fd8010e0c0e004382db8010e0b66004385ab8010e0b5e0043861f8010e07d60043819f8010e0a720043829a8010e02b20043816c8010e086a004385be8010e008e004380f08010e0866004385af8010e1236004386388010e0a0a004380428010e0682004381928010e09e20043846f8010e0e3e004382038010e1246004384568010e146e0043834082e52005f05cb0017c1b64005f05c50017c1704005f09e90017c24ec005f04390017c0654005f04830017c0fac005f0ba30017c0cec005f0b810017c1744005f05cf0017c1734005f039d0017c0fec005f06070017c16dc005f05b30017c2d5c005f05af0017c30fc005f08a30017c16fc005f05c30017c19e4005f033f0017c1254005f01a70017c00bc00870bc30021c314c0087041b0021c010c009702d90025c2d7c009701f90025c021400970c710025c31dc0097027f0025c09ec009703250025c0ce4009709230025c247c0097071f04da4010e0db2004382e28010e0b82004384f48010e067e004386298010e08360043849d8010e0872004382618010e03b6004382e78010e034e004381b58010e0b96004380ca8010e0906004385d18010e0676004385c08010e0b9a004384518010e0b7e004382e18010e0cf2004380128010e008e004384958010e0086004b83408012e00960083850c8020e1482008380ec8020e02620083836e815120097093b0025c10e4009704c30025c076c009705cf0025c1254009705cb0025c120c0097046d0025c0cec00970b810025c05bc009704b70025c12c4009704330025c2614009709450025c0ccc0c5d) (ReplayFast.packedGroup 3 0x43839e8010e186a004383198010e1576004381568010e0b8e004381668010e0dae06468012c0cfc004b06c10012c00ac004b00130012c1b64004b05c50012c1704004b00150012c27a4004b002f0012c0dc4004b06cb0012c01fc004b034b0012c228c004b05bf0012c170c004b06790012c1754004b043d0012c2b5c004b06a30012c3104004b0acd0012c0e74004b03fb0012c181c004b05b70012c16cc004b0b570012c16bc004b0c3f0012c0fac004b064b0012c2adc004b068d0012c19cc004b00430012c2264004b004b0012c106c004b02730012c10dc004b06d10012c2b54004b02690012c034c004b04070012c1b64004b05c50012c1704004b06070012c16dc004b09e90012c0cfc004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4382d98010e16ae004382d78010e187e004381f58010e0c960043855b8010e087a004382df8010e0b86004383468010e0ce60043856b8010e0cf20043846b8010e0a66004382968010e0a62004382978010e04ee004381008010e04fe004381378010e115a004383b28010e086e004383cb8010e0836004382b78010e041a004381018010e15aa) (ReplayFast.packedGroup 1 0x10e0d82004381b88010e0d960043803f8010e1882004384518010e0db2004385668010e0baa004381ce8010e07f6004382e28010e0b82004383038010e0b6e))))
def a11 : List (Nat × Nat) := [(18,0x7f03cc1780b70540278080021), (23,0x3880fe0798278080021), (33,0x7141fc0f306002f01520a004f0274122040), (63,0x79833c18a0b00500274122084), (65,0x1c407e83cc1c20cf06002a014009e04e82440fe040), (121,0x1abc2fc0fe07982000fe07d032015009e03e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b845e8012e15ba004b845d8012e0b7e004b82dd8012e0b6e004b82d98012e115a004b85ae8012e092e004b80228012e006e004b80268012e0296004b85af8012e009600ab80f3802ae010200ab82fc802ae11ae00ab8046802ae0f3600ab833f8171a011b052d0046c14a4011b052b0046c22d4011b05f90046c22ec011b0c0b0046c14bc011b0c0d0046c075415e900818274802060b86008182df802060b76008182db80206115a00818339802060a520081829780206128a00818457802060a4e008180b6802060242008180fd8020605be0081858680206192208aa8025c0d9c009703ff0025c113c009703a10025c111c009704870025c078c009701250025c039c009704510025c0684009701cf05804011e1296004782968011e0a56004782948011e128e004782298011e18d2004780bd8011e02f20047845d81b8a004b002b0012c0cec004b06c10012c0cfc004b052d0012c14ac004b05290012c2e04004b03710012c252c004b05d30012c010c004b034b0012c0094008f09470023c114c008f0c690023c05ec008f01790023c22ec0dc50043842d8010e0412007e8012c00ac004b033b0012c2e04004b03710012c148c004b05170012c0d3c004b00150012c1b04004b033f0012c1b64004b00250021c2b2400870019003f4009600560025819d800961702002582e980096002a002584ba8009606e200258291800960a2e0025836080096067e002582dd800961142002582db800960b66002584568009616ba0025837b80096008a0025801b80096009a002585af80096005e002580a5800960086002580128011e0ce60047816b8011e00da08bc8021c2284008706d90021c0cbc008702170021c310400870b2d0021c22f400870aa30021c07240087010d033c400be0ba6002f84ba800be0a5a002f8294800be0a56002f845a800be11ee002f82e4800be08a6002f84f7800be08ae002f846b800be02d6002f8243800be0cf2002f8579800be031606688012c0cec004b0b810012c25d4004b06f70012c174c004b05230012c052c004b00250017c113c005f04510017c121c041d0025819d800961702002582e98009609f60025827a80096004a002f8091800be0242002f82c0800be120e002f80fd800be00da002f816f81d5a004b033b0012c2e04004b09750012c1bdc004b05230012c0d3c004b00250017c171c005f04550017c235c005f04870017c2964005f06790017c25cc005f040d0017c22bc005f020d06214009602d6002585128009603aa07bc800cc174c00330975000cc0dc4003306c1000cc1b640033052d000cc14ac00330529000cc16fc00330ab7000cc2b24003305c3000cc19cc00330679000cc31a400330221000cc235c00330ad5000cc2424003305c9000cc2ebc003305c7000cc177400330169000cc1a3400330487000cc26ec0033020f000cc032407d1001580098005600560015836080056067e0015836c800560b8a001582e080056002a0019821e800661146001983038006613d2001981f5800660b7e001982db800660b860019833c80066005e001981b8800660baa001983658006615ae001983518006600fe001981a58006600320025827a800960a2e00258290800960a460025844c80096115a0025821d80096004a0043821b8010e15aa0043842b8010e02d6004380ee8010e03aa07bc8012c0fac004b043d0012c1b64004b05c50012c1704004b08990012c034c004b034b0012c228c004b05bf0012c170c004b06790012c1754004b0ad70012c1a8c004b02730012c09fc004b041b0012c1e4c004b04070012c2564004b0b8b021340066067e0019836080066005600198009800660db2001982e2800660b820019800a8006613d2001980178006606e2001983658006600fe001981a5800661146001982df800660b860019833c800660baa0019821e8006615ae00198351800660c0e001982db8006607d60019802180066080e0019801280066084e0019806b8006600320047813d8011e04e6004784568011e0836004783d28011e17160047833b8226200330015000cc0cfc0033002b000cc004c003306d9000cc1714003305c1000cc27a40033002f000cc010c00330407000cc009400330427000cc11fc003303eb000cc10f4003300d7000cc1b0400330371000cc1b2c0033007f000cc0d2c003308a3000cc16fc003305c3000cc19e4003305d5000cc2b5c003306a3000cc310400330acd000cc0e74003303fb000cc181c003305b7000cc16cc00330b57000cc16bc00330c3f000cc192c00330673000cc10dc00330047000cc082c00330269000cc1d940033041b000cc2a2400330329000cc266c00330081000cc02a4003307d3000cc1de400330473000cc05740033009f000cc1604003300190025c07ec16bd004780178011e0db2004782ea8011e002a004784518011e086e0047856a8011e07d60047821e8011e067e004780158011e0026004782e28011e0b82004784f48011e0086004780128011e084e0047806b8011e0d82004781b88011e0d960047803f8011e0696004782df8011e0b860047833c8011e15ae004783518011e156e004783468011e11ae004783038011e0a5e004784088011e008e004b84958012e0096008d81b68023603ba008d812a8171a009706d90025c1754009708a30025c10dc00970ad50025c10f4009704270025c035c009705bf0025c170c009706790025c2b5c009706a30025c2adc0097068d0025c235c009705c50025c1704009706070025c14c40097052f0025c2c94009705dd0025c012c011b09450046c1534011b04f90046c1d1c121d004b836c8012e0b8a004b82e08012e0c0e004b82db8012e115a004b821b8012e1146004b82df8012e0b86004b833c8012e087a004b83518012e0d1a004b81ce8012e07f6004b82998012e0a5e004b82198012e0e7a004b833a8012e0dae004b80ea8012e152e043a8023c16dc008f05b30023c011c009701e50025c2d7c00970b250025c13a4009705dd0025c14440c99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x580806bc25d401af0679006bc235c01af05dd006bc14a401af052d006bc14ac01af0c69006bc079c01af05d3006bc0dbc01af0799006bc171c01af0111006bc1a7401af0abd006bc129c01e500d3800a8034e12ea00d3833c8034e11ae00d382ee8034e0a5200d382968034e0a5600d386348034e03ce00d382e98034e06e200d382978034e00da00d383cd8034e009a00d380a08034e10a600d3833f8034e07ea00d380c882352015704e90055c079c015706790055c235c015709450055c0494015705c70055c1a7401570abd0055c129c01e5004b82e98012e008e004b800a8012e12ea004b81b88012e004a004b80158012e0d82004b819f8012e0a5a004b82948012e0a56004b845a8012e0b86) (ReplayFast.packedGroup 2 0xab800a802ae12ea00ab8025802ae0cf200ab846b802ae0bba00ab8243802ae0a5200ab8296802ae0a5600ab8634802ae03ce00ab82e9802ae008e00ab81b7802ae004a00ab8015802ae0d8200ab819f802ae01ce00ab80c5802ae037600ab80e7802ae01a600ab816b802ae015600d7806b803660dae00d981b0803660d0a00d984bd803660a9a))))
def a12 : List (Nat × Nat) := [(10,0xfe0798278080021), (12,0x32e87141fc0fc07983c01800ba058828013c0910370104078030), (18,0xfe07983c01800bd0560278122021), (23,0x38a0fe07e03cc1e00c004001f80dc04101f00ec06002d), (33,0x3cc19e0c5058028013a091), (35,0x38a0fe07983c00de04f), (37,0x35707141fc0f3078030015809e04881fc060021), (64,0x1ab81e60f0070833c18a0c005e02b014009d04c824410808003881b809e03c), (70,0x35707141fc0f307002b010007f03e81c40dc06002f013c07c030), (85,0x38a0fe07983c01800ac04f02440fe06401f00f0060021)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd781f28035e07d200d781f38035e02b60aac8069c0ef401a703ad0069c0ec401a703b50069c0ecc01a7015b05564030e07e200c3802280eea003306c1000cc0b5c00330371000cc200400330c41000cc1d94003305d3000cc011c00330043000cc25d40033052d000cc14a40033052b000cc22d4003308f7000cc14bc00330799000cc032400330527000cc030400330353000cc0acc0033096b000cc1d740033035b000cc0064018704530061c113c018704510061c11040187042f0061c2a0407a9001981a5800660ba6001980238006612ea0019800c8030e08ae00c382188030e169e00c38107811520033034b000cc174c00330047000cc07bc003300190061c235c018706790061c170c018709070061c16fc01870c070061c199c018708a10061c062c0cd1001981a5800660ba600198023800660b92001982e38006609360019810780066003208a0804cc1b04013302d7004cc005401330025004cc0cfc0133002b004cc020401330371004cc010c01330269004cc1a4401330277004cc0d2c013305d3004cc011c01330975004cc082c01330521004cc1b640133052d004cc14ac01330529004cc0264018707990061c0324018706b30061c030c01a707310069c22f401a70ac90069c234c01a707b30069c160401a706790069c31a401a705bb0069c0d1401a7032f0069c14f401a708d70069c048c01a7089d0069c1eec01a704430069c102401a70baf0069c061c184500c382948030e0a5e00c386208030e018605268064c2124022100c3816b8030e041600c383b28030e18c600c381598030e0e4200c3816081d720103002b0040c082c010300150040c1b040103033f0040c1b64010305c50040c1704010305bd0040c16e40103052d0040c14ac010305290040c172c010305cd0040c173c010305d10040c24ec010300990040c012c0103092f0040c0b5c0103004d0040c3104010301eb0040c316401030c550040c16cc010306090040c09a4010305b70040c1834010305bb0040c16fc010305c30040c19e401030c690040c235c010305c90040c28d40bb9004d8105801360a42004d82768013609e6004d84a2801360f3a004d835980136050e07428025c1744009705cd0025c14840097053b0025c14d400970c710025c141412790025800a8009600560025836080096067e0025829b800960a5600258298800960a5e002580128012e0696004b841e8012e141e004b80218012e06e2004b82e68012e0ba2004b849d8012e170e004b85c28012e0dfa004b83618012e18e2004b83a58012e05aa0c8c8012c0094009700150025c00ac009706c10025c0cfc009705390025c14d40097004b0026c172c009b05cf0026c1c24009b093b0026c11f4009b00810026c0134018706890061c0f8c018709350061c0fc4018705b30061c19a40187023f0061c0d840187016b0061c05b4018703f50061c0fb4018706d705be401360102004d8025801361276004d82e7801360b96004d801580136002a004d805f80136004a004d819f80136008a004d80268030e018600c9822780326088e00c981dd80326177a00c98092803260d7e00c980dd8032608a200c981ac8212a018705cb0061c11f40187093b0061c1c24018705cf0061c079c018706690061c06ec018700c30064c0ef4019304490064c13a4019301250064c1afc019309450064c1154019303590064c1a74118100c383848030e0b9e00c382e58030e08fa00c380f38030e0cd200c380e78030e037600c380d08030e031600c380ca8030e0ff600c380558030e018600c980ff803260d5600c981b080326135200c982e3803260dae00c983cd819ba018705cf0061c14b4018705290061c14ac018708b50061c19e4018705f90061c170c018705bf0061c16ec018705b70061c16cc01870b5f0061c0494018706bf0061c0d64015900ab8297802ae0a5a00ab8294802ae0a5600ab845a802ae08fa00ab80f3802ae0cd200ab80d0802ae032a00ab83fd802ae0bd200ab80e7802ae143e00ab8299802ae0a6200ab822c802ae11ae00ab848b802ae138200ab84d5802ae029200ab82f1802ae119600ab82f5802ae098a072c8040c00540103004b0040c172c0103047d0040c24ec010307090040c173c010300250040c00ac0103033b0040c0cfc0103052d0040c14a40103052b0040c22d4010308f70040c1724010303f70040c114c010304170040c115c010308d70040c01140103004d0040c07bc010305f90040c2ddc010303c10040c19a4010306bf0040c2514010301250040c06ec010303590040c1114010309ef0040c05b41579004b80158012e002a004b805f8012e004a004b83608012e067e004b82968012e0a52004b82958012e116a004b81b88012e12ea004b82e98012e008e004b8025802060b92008181fb8020608a60081822b8020611ae0081802280206009a008180f7802060cf2008182fc8020607820081845e80202009705d30025c0054009709750025c0dc40097036f0025c00ac009700bf0025c14b40097052b0025c14a40097004b0055c02ac018706790061c31a40187070d0061c12d4018704b30061c03d4018708d70061c079c018707f50061c1604018705dd0061c062c0187054d0061c121c018700e70061c032407d900bf819f802fe0db200bf82e2802fe0b8200bf82de802fe0b7200bf824b802fe128200bf8305802fe07c600bf84a9802fe024a00bf802282d7a015700150055c25d40157004b0055c19e4015708d70055c1774015704870055c14a40157052d0055c14ac01570c690055c079c015705d30055c011c0157033f0055c1b040157002b0055c0dc4015700430055c0094015700130055c1b640157053b0055c14e40157052f0055c02ac017f0351005fc0324017f00c3005fc02fc01a706370069c1a2401a703e30069c0f9c01a703e90069c0a3401a702170069c09bc01a705b30069c0d1401a703e10069c2ec401a705b70069c056c01a706e10069c16ec01a7092f0069c2b5401a702d70069c27441845) (ReplayFast.packedGroup 3 0x258544821e200330015000cc00ac003306c1000cc0cfc00330533000cc14ac00330531000cc009400330521000cc082c00330081000cc0dc400330043000cc09a400330797000cc00640133092f004cc191c013300c7004cc1984013302d1004cc153401330887004cc0ad401330c75004cc3104013301f1004cc157405990019800a80066004a0019819f800660d8200198015800660102001981b880066008600198134800660d220019813b8006612ea00198105800660a420019816b80066013200198400800660f2600198620800660eca0019819480066003200d7812a8035e05da00d781b68035e0cc200d785b38035e09f200d784ac8035e018600d780698035e008a00d781f98035e07c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2582978009606e2002584ba800960ba6002580218009606960025813d8009604e60025813f80096017e0025834880096176200258326800960dc2002581a6800960f4a0025833b80096100200258060800961656002584a2800960a9a00258423800961262002582c08009601ce002581108009601de002582e1800960b7e002582dd800961552) (ReplayFast.packedGroup 0 0x96005600258274800960d820025800c8009605b20025800a80096067e))))
def a13 : List (Nat × Nat) := [(12,0x3f81e60f00600278122021), (18,0x38a0fe079830017809e04c8244118021), (37,0x3880f30568274132091), (38,0x3f01e60f007082ec15a0a004e824410a03b), (85,0x76a07983000fe079038810407c03c01d80dc06001f), (95,0x3cc15809e04e810407a021), (97,0x3cc1e009e04c01c0082021), (100,0x7142000f807083501a00cd05e028013a08c), (105,0x1f00f306002e816c0ae054026010007102080f8030008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b30073c16dc01cf05bb0073c2b2401cf04e90073c1ca401cf05050073c158c01cf03350073c088c01cf07c90073c30d401cf03390073c1e7401cf0b1d0073c308401cf02050073c081c01cf03590073c0e3401cf037f0073c0e1401cf0171055e4036616c200d982d9803660b6e00d982dd803660b7e00d982e1803660a7600d9829c803660a5a00d98295803660a5200d980ca80366032600d98391803660bee00d9828280366114a00d982b180366066a00d9811180366134e00d9861a80366070600d98128803660a2e00d9814e80a3201af038f006bc2d8401af05b3006bc16dc01af05bb006bc16fc01af05c3006bc19e401af06a3006bc03cc01af07cd006bc0e3401af0195006bc148c01af06d7006bc095401af02ed006bc049401af0723006bc1b8401af025b04ad402660b76009982df802660b860099833c802660d46009980f180266090e009980a5802660db2009982e2802660b8200998299802660a5a00998295802660a6200998294802660a5e00998399802661382009980e7802660322009980c98026616e20099853f802660bee009980d582292010f038f0043c25d4010f038b0043c078c010f04870043c2d84010f05b30043c16dc010f05bb0043c1b64010f0ab70043c2b5c010f05d30043c16fc010f05c30043c19e4010f05c50043c1704010f03810043c0204010f03030043c2f0c010f01590043c0e34010f049b0043c03cc010f01cf03994020609d20081836c802060b8a008182e0802060b7a008182dc802061676008185ff802060a4200948012c2d84004b05b30012c16dc004b05bb0012c16fc004b05c30012c19e4004b08d70012c0e3c004b05cb0012c1734004b05cf0012c246c004b06bf0012c11f4004b046d0012c1414004b048f0012c0d04004b03590012c2a64004b02e90012c236c004b038d0012c2ebc004b038b0012c02b4004b04c30012c0654004b01bf0012c18b4004b0b910012c286c004b04a5036e40066002a00198015800660d820019819f800660db2001982e2800660b82001982de800660b72001981b3800660a5e0019800c80096004a008184978020602b200818022802060b66008182db802060b76008182df802060b860081833c8020611ae008182e480206175e008182e38020601020087824d8021e0b96008782e68021e0b9e008783848021e1276008786298021e0bba008783068021e032a00878043802660c16009985e0802660c12009984908026617fe0099855280266138a0099852f8026602a608d08043c172c010f05b70043c16ec010f05bf0043c170c010f06790043c235c010f05c90043c24ec010f05dd0043c0654010f05cf0043c069c010f06d90043c1714010f05c10043c16f4010f03670043c14bc010f0087004cc2ce401330a49004cc2cdc11a1008180158020600320081800a80206004a008184978020602b200818022802060b66008182db802060b76008182df802060b860081833c8020611ae008182e380206175e008182e4802060d820081819f802060db2008181b88020612ea008182e98020600860081831c8020606960081813d8020604e60081805f802060d220081856b80206156e0081807380206039e00f28022c2d74008b004505af400960d820025800c8009605b20025800a8009600560025819f800960db20025829c800960a62002582978009609d20025801280206065a00818104802060416008181018020618820081805f80206186a008180f8802060ece008181a58020604e60081813f802060d2200818408802061236008181b8802060ba6008182b780206055a00818040802660c9a0099837080266069a009983d28026610360099833b802660fe20099819a80266045200998656802660ed2009982df8026615ae0099855b80266061a00998185802660b8600998414802660cf20099846b802660b92009985d7802660b8e0099807380266039e00f28040c0d4c010300150040c25d4010306910040c00ac010300bf0040c0cb4010304e90040c0cec0103033f0040c1b64010304f50040c145c010305230040c31cc0103077b0040c0b7c010303350040c088c010309530040c211c01030a4f0040c32b4010300e70040c16fc010309090040c170c010306790040c01b4010308d70040c268c0b8d002583608009600320025816c80096002a002580158009606760025819f800960a760025829b800960a660025829580096004a0081827a80206069e008185c0802060a2e00818290802060a46008181b78020606e2008182e9802060086008181a58020604e60081813f802060d220081840a802060f26008184ac8020612ae0081865080206188200818060802060eca008182a680206190e008180f8802060b020081861a80206101600818110802060f1e008182e1802060466008182df802060f12008182dd802061142008181b0802060b6e0081844e8020612ee0081858280206115a0081845580206023609828012c00ac004b04e90012c1b04004b00190012c0b64004b00150012c0cfc004b06610012c198c004b03390012c0094010305cb0040c1734010305cf0040c1744010308050040c1c240103093b0040c012c01030c530040c246c0103047d0040c14140103048f0040c20bc01030c710040c0d04010304f10040c19240103095f0040c1d94010307570040c0cbc010303570040c020401330159004cc2124013302df004cc0bdc013306f9004cc159c01330363004cc026401af0679006bc235c01af05c9006bc177401af05c7006bc065417d1009982e180266115e009982df802660b76009982db80266113a0099849180266172a08ac8040c00540103095f0040c123c0103047d0040c00ac010305390040c14d4010309530040c24c40103006f0040c020401330b7d004cc026401af00e7006bc303c01af06f502264026601da00998077802660e5600998388810220103048f0040c11f4010308470040c039c010300ef0040c03c4010307110040c15540103040f0040c069c0819) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x975000fc174c003f0acd000fc2b5c003f0ab7000fc2b24003f038b000fc1aa4003f014b000fc078c003f0087000fc1a8c003f00d7000fc070c003f01cb000fc0764003f00d9000fc03bc003f00e7000fc1c8c003f00ed000fc0cd4003f001f0078c162401e300f1007dc160401f702df007dc07d4185d00f181bd803c6071e00f18294803c60a5e00f181a9803c6186e00f18293803c612da038c8077c25d401df038b0077c078c01df04870077c0dbc01df0b610077c16cc01df05b70077c16ec01df06d90077c145c01df05230077c0e0c01df038d0077c0f5401df0b450077c29e401df01030484403b60f9200ed8510803b6067200ed82b080e0a01cf09750073c0e2c01cf06d90073c2d8401cf) (ReplayFast.packedGroup 2 0x330015000cc004c0033002b000cc0cfc003306d9000cc1714003305c1000cc16f4003305b9000cc16d400330019000fc2d84003f038f000fc0dec003f0375000fc0de4003f0bfb000fc2574003f05b3000fc2d54003f0037000fc16dc003f05b1000fc16ec003f0c3d000fc16fc003f05c3000fc19e4003f0025000fc0dc4003f))))
def a14 : List (Nat × Nat) := [(12,0xfe079830013c021), (34,0x5d004f0260082021), (64,0x5d107982b813a099048010406202f), (76,0x63507983000fe079032015009e04101f00f006001f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1582dd800560b7e001582e1800560cf20015836c8005611060015856b8005607020015834080056159a001581ba800560b8a001582e0800560b7a001582dc800560b6a001581bd8005616aa001582d880056187a001584ba8005607160015806f8005601c60015806d8005601c2001581b3800560a620015829780056002a006981c6801a600ea00698468801a6010e006981c1801a601b2006984f9801a60a1600698391801a601ae006980348029600e200a5803780296158200a583768029606fe00a580528039e015200e780ce8039e15ca00e784dc8039e06fa00e7822e8039e152600e781af8219201b3051f006cc1b6401b305c5006cc170401b305bd006cc16e401b305b5006cc323c01b3016504b24035e0e4600d780348035e144e00d7805482b02010f051f0043c220c010f033f0043c1b64010f05c50043c1704010f05bd0043c16e4010f05b50043c14ec010f05390043c1c6c010f02950043c15ec010f028b0043c0a34010f0c8f0043c1bcc010f02310043c142c010f068f0043c0c74010f06d70043c15fc16790075800a801d6071a0075828f801d616c2007582d9801d60b6e007582dd801d60b7e007582e1801d60cf20075836c801d611060075856b801d60d0200758564801d6156e00758566801d601c60075806d801d6067e007582e2801d60b82007582de801d60b72007582da801d60a5a00758295801d60a5200758015801d6006e007583e6801d61356007581ad801d60d1a00758470801d60706007582fa801d6070e00758635801d602ca0c8e801bc2d84006f05b3001bc16dc006f05bb001bc16fc006f05c3001bc19e4006f06d9001bc220c006f0ad7001bc1a04006f0ac9001bc2b34006f0375001bc1714006f05c1001bc16f4006f05b9001bc16d4006f037b001bc2d54006f05b1001bc30f4006f00db001bc0374006f00e1001bc0cfc006f01c9001bc0734006f07bb001bc1524006f0657001bc116c006f05f5001bc1bb4006f0461001bc2e4c006f0383001bc0a54006f057b001bc323c006f06f3001bc0bc418c9002b81ba800ae0db2002b82e2800ae0b82002b82de800ae0b72002b82da800ae06f6002b85aa800ae0b62002b861e800ae0a76002b829c800ae068a002b803a800ae00e6002b82f0800ae0706002b8265800ae16a20288800fc0bc4003f02d3045f4005616c2001582d9800560b6e001582dd800560b7e001582e1800560cf20015836c8005611060015856b800560d02001584ba800560716001581b78005601be001580718005601b60015806e8005601c200158299800560a62001582978005609860015800c800560f9a0015800a8007e03ae001f80ec8007e14fe001f84368007e034a001f85638242200330b61000cc16cc003305b7000cc16ec003305bf000cc170c003306d9000cc220c00330ac9000cc2adc00330975000cc0e2c00330375000cc037c003300e3000cc036c003300dd000cc0cf40033033f000cc1714003305c1000cc16f4003305b9000cc16d40033052d000cc14ac00330529000cc0d6c0033068d000cc2384003305f5000cc0064003f09a9000fc0e0c003f0295000fc3194003f057b06474006609860019836c80066156e001981b78006606ce001980eb8006603b200198436800660fee001984848006611fe0019825682b1a002b0883000ac25d4002b038b000ac130c002b0b61000ac16cc002b05b7000ac16ec002b05bf000ac170c002b0679000ac1b64002b0ad7000ac1a04002b0ac9000ac2b34002b0375000ac1714002b05c1000ac16f4002b05b9000ac16d4002b037b000ac2d54002b05b1000ac30f4002b053b000ac14e4002b07cd000ac0724002b01d7000ac1c64002b086d000ac12ec002b0909000ac1fcc002b0549000ac2b8c002b05e1000ac0d14002b0383000ac08c4002b051301444004e0db2001382e28004e0b82001382de8004e0b72001382da8004e0d82001380158004e00260015800a800660032001f83508007e0a3a001f84418007e01c2001f806e8007e01b6001f80718007e01be001f85b08007e071e001f81bd8007e06ea001f81bc8007e17f6001f84ae8007e12ea001f82d98007e16aa001f80b28007e0716001f82db8007e0b62001f81c68007e0b76001f82df8007e159a001f856b8007e156e001f82e18007e0dba001f833c8007e003e003781c0800de18be00378340800de006e008780c88021e0f9a008780e48021e03ae008783f08021e09760718801bc1a04006f04c3001bc14cc006f0367001bc14c4006f052f001bc29fc006f09c9001bc0694006f01c9001bc0764006f07bb001bc13040fcd001f83508007e16c2001f82d98007e0b6e001f82dd8007e0b7e001f82e18007e0cf2001f836c8007e1106001f856b8007e0a3a001f80b28007e071a001f82748007e0a76001f829a8007e0a16001f827f8007e12ea001f81c58007e06e2001f84818007e0a66001f82988007e0a5e001f861c8007e05e6001f800f800de032a003780c8800de0e460037853f800de052e003780d2800de0aae00378504800de0712003781be800de0d560037860082d1a004b03670012c14bc004b01990012c06c4004b01c3055f4007e0a5e001f82748007e0a3a001f829d8007e0a6a001f82858007e09fe001f84418007e06e2001f81798007e0d42001f85b08007e0b66001f82db8007e0b76001f82df8007e0b86001f81bc8007e0db2001f855b8007e0dba001f84ba8007e0716001f80b28007e071a001f82618007e1206001f82968007e0a52001f800f8009606a600258436800960a4e002580eb80096141a00258424800961612002583e6800960c7e00258103800960c62002581b180096186a002581228157a003f06a1000fc220c003f0975000fc0e2c003f051d000fc0594003f038d000fc130c003f0b61000fc16cc003f05b7000fc16ec003f04e9000fc14ec003f0535000fc142c003f04ff000fc0dc4003f0903000fc1b64003f052f000fc1604003f0909000fc028c003f0ae3000fc1a9c1021) (ReplayFast.packedGroup 3 0x908800ac2d84002b05b3000ac16dc002b05bb000ac16fc002b05c3000ac19e4002b06d9000ac220c002b0ac9000ac2adc002b0ad7000ac2b34002b0975000ac0e2c002b0375000ac0dec002b00db000ac0374002b00e1000ac1714002b05c1000ac16f4002b05b9000ac16d4002b053b000ac14dc002b0533000ac14b4002b052b000ac0d9c002b0531000ac14a4002b052f000ac0e04002b0681000ac0054005701950015c0644005701930015c1c8c00570a7f0015c17dc005702990015c1404005708310015c2294005702850015c323c005700d90015c06ac005703430015c14740057038d0015c00ac006f00370034c152400d309c90034c06d400d304a902b24005616c2001582d9800560b6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b82dd800ae1592002b8628800ae0b7e002b82e1800ae0cf2002b855b800ae15ae002b84ba800ae0716002b806f800ae01c6002b806d800ae067e002b8294800ae0a5e002b82a7800ae1412002b8637800ae06fa002b861a800ae0456002b83a8800ae06b6002b8178800ae1966002b82fa800ae0d46002b8079800ae07aa002b80eb800ae1906) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b82e2800ae0b82002b82de800ae0b72002b82da800ae13ca002b84b2800ae191e002b8009800ae071e002b800a800ae0536002b8441800ae16c2002b82d9800ae0b6e) (ReplayFast.packedGroup 0 0xae01b2002b81c6800ae0db2))))))
def a15 : List (Nat × Nat) := [(9,0x7f03cc13c021), (10,0xf306082b813e09003f8104042010), (12,0x79830413e09003f81f40ec06e02f8104042010), (15,0x3f41c20d8067832414009f), (18,0x70308f83cc0fe07d03c81900bc05402080f8044012), (21,0xfe079830416e0980480104042010), (67,0x7e83cc1820bb04f8240082021), (108,0x3f41e60c104c0240082021)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cf0043c118c11b9002b8285800ae0a76002b829a800ae0a52002b8297800ae0a3a002b8274800ae1206002b827f800ae0056008782938021e141a008784248021e0c7e008781038021e186a0087810f8021e03e6081c803ac142c00eb053b003ac14d400eb0529003ac14bc00eb03dd003ac113400eb0b77003ac147400eb04ff003ac240c00eb002b003ac149c00eb0a0d003ac212400eb063f003ac081c00eb0c35003ac087c00eb01f3040e40066002a0019802d8006600ae0019802980066002600198296800660a520019829580066116a0019847b8006600ea0019800c8021e07ba008784f78021e089a0087828e8059200eb00d901df4006600b600198029800661106001981b8800660a760019829a800660a5200198297800660a160019800c801d607b600758225801d60a3a00758274801d612060075827f801d6005600758293801d6141a00758424801d60c7e00758103801d6186a0075810f801d603e6081c8015c2fc4005700a30015c30d4005708110015c08ac00570205032d4006613e60019802d8006600a6001984418006612ea0019806f8006601c60019806d8006601ba0019807080066067e0019836c800660b8a001982e0800660b7a001982dc800660b6a0019828f80066010e0019800c800ae0056007582df801d615ae007582e1801d60cf200758036801d613aa0075846b801d602ca00758347801d6063a0075836b801d616aa007582ee801d60726007581e6801d6079e007581e9801d615d2007581b0801d60be6007580ca801d608da0075816f801d6187e0075800f801d60bea00758351801d60212007583e6801d61786007580e3801d6039600758389801d61126007581e4801d611f60bb68015c0dc40057050b0015c14d40057053b0015c147c005709030015c14b4005705290015c14ac005708b50015c14bc005705bb0015c2284005705b70015c227c0057046d0015c16cc00570b5b0015c0594005704e90015c25b40057006d0015c17e4005704490015c149c005708bb0015c065400570bf10015c27f400570c350015c0cd40057022b0015c30ac005709bd0015c196c005703630015c1aac005706810015c138c00570bc30015c22740057027105ed400661106001981b8800660a160019829a800660a760019828f800661206001984f98006612ea0019829c800660a52001982978006606b60019800c800ae0b76002b8450800ae0b6e002b844f800ae0b66002b85ad800ae02ca002b8274800ae12da002b8224800ae09fe002b8293800ae032a002b81a0800ae17e2002b84fe800ae186a002b819a800ae0456002b8615800ae1442002b832d800ae0ea2002b8053800ae040a002b8150800ae0536002b85fa800ae06c20784800cc1b64003305bf000cc2adc003305c3000cc1a340033006d000cc17d40033068f000cc2ba4003302df000f4005611060015800980056067e0015836c800560a5a00158295800560a52001585b080056071e001582d9800560b6e001582dd800560b7e0015855b800560b8600158015800560032001581c680056002a00758346801d611c2007582fa801d6070e00758347801d615d20075816f8007a002b09f3000ac1c8c002b0087000ac0e0c002b046d000ac220c002b0975000ac0e2c002b0195000ac005400eb029b003ac1b6400eb0b61003ac16cc00eb05b7003ac16ec00eb0ac9003ac314400eb00df003ac038c00eb00db003ac0cfc00eb0531003ac01d4014b07510052c1d54014b03350052c087c014b0c810052c30d4014b03630052c139c189d007584f9801d60e4600758043801d6070600758236801d60a3e00758441801d612ea007581c5801d6032a00758285801d6002a0075814d801d616c2007582d9801d60b6e007582dd801d60b7e007582e1801d60cf20075836c801d615ae007581ba801d606e20075806f801d601c60075806d801d601c20075819f801d60a760075829a801d60a5e0075803a802960de600a5811a8029609d200a585748029609fe00a584fe8029605e600a5819a80296055200a5864080296063600a5835580e2200eb051f003ac0d2400eb05bf003ac1b6400eb031d003ac0bc400eb093f003ac17d400eb0109035d400661106001984ba800660716001981c7800660026001980158006613e60019839180066032a0019800a8006605360019836c8006616c2001982d9800660b6e001982dd80066159200198628800660b7e001982e180066156e0019856b8006601c60019806d8006601c20019819f800660b8a001982e0800660b7a001982dc800660b6a0019829d800660a720019803a8006613d60019837980066003200a5803480296070600a58353802960a2600a582b080296051a00a585a88029606fe00a581a280296043e00a583aa8029605e200a5811b802960bea00a581c28029601e600a580e382e6a00330015000cc0a6c003306d9000cc220c00330b61000cc16cc003305b7000cc16ec00330ac9000cc314400330349000cc16fc003305c3000cc19e400330ad7000cc0cfc0033035b000cc0064014b03630052c1aac014b06bb0619401d61106007584ba801d60716007584f9801d60e46007580ca801d60a160075800a801d605360075836c801d616c2007582d9801d60b6e007582dd801d6159200758628801d606e200758071801d6067e0075829d801d60a6a00758297801d60a3a00758274801d6006e0075827f801d600d200758179801d606b60075800c801d606c60c328015c004c0057038f0015c00540057029b0015c1b64005708830015c2d84005705b30015c16dc005705bb0015c2b2400570c510015c0d24005705bf0015c170c005706790015c2b5c005709750015c0e2c005700e30015c0cfc005705c50015c1704005705bd0015c16e4005705b50015c323c005700d90015c0e340057002b003ac1c8c00eb0195003ac00dc00eb0069003ac0d6c00eb0019003ac0d8c00eb06ab003ac1aec1865006980ca801a609860069851d801a615c60908801bc15ec0705) (ReplayFast.packedGroup 3 0x3d90043c2d6c010f03cd0043c16cc010f05b70043c16ec010f05bf0043c2b24010f00870052c2874014b09f10052c0d5c014b05810052c2424014b054d0052c029401af0605006bc0a5401af0653006bc2d4401af021f006bc07d410a100a581b5802960db200a580f6802960d7200a58169817d2010f03710043c00ac010f0b5b0043c16cc010f05b70043c16ec010f05bf0043c170c010f06790043c235c010f06d90043c2b24010f0ab70043c2b5c010f0acd0043c0f34010f03d90043c0654010f03c50043c0dac010f033d0043c075c010f019d0043c067c010f01bf0043c03cc010f05f50043c0bc4010f0c6b0043c0f3c010f01a70043c11b4010f00ad0043c2254010f00af0043c224c010f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87803a8021e010e00d983798036600da00d9827480366117a00d9806b803660a4e00d983be80366161200d985a08036604560c34806bc0dc401af052d006bc14a401af054d006bc2fc401af0773006bc30d401af022b02c140296114200a5814a815ea010f09f30043c220c010f09750043c0dc4010f06d90043c1714010f05c10043c00ac010f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x87802d8021e00ae008780298021e1106008784ba8021e06e20087806f8021e01c60087806d8021e01ba008780098021e067e008782958021e0a52008782978021e0a16) (ReplayFast.packedGroup 0 0x21e0032008781b58021e002a))))))
def a16 : List (Nat × Nat) := [(10,0x3f81e60c10480104042010), (12,0x3f81e60c104801f0082021), (21,0x3cc1c20c5060827c13a099), (27,0x3cc17c09f04e8240074010), (52,0x1ac0cba1c504001fc0fa07902f0104076037), (58,0x1fc0f3062830413e09903f0180038018), (67,0x3f81e60c104c8240082021), (82,0xcb80f3060827c13a03a), (107,0x38a0fc07983801920c104f8274132084)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d50000c176400030acd0000c2b2400030ad30000c3124000302f10000c008c000303550000c1534000302cf0000c242400030001002dc016c014f09df0053c0b9c014f084f0053c1dfc0a7d005b819f8016e0026005b81b88016e0bb2005b836c8016e16be005b82d98016e0b6e005b82dd8016e1592005b81e08016e0046005b82a68016e00b600a780668029e0e5200a783808029e0d1e00a783788029e06aa00a784848029e05e200a782df8029e0b8600a7855b8029e0baa00a783468029e15ae00a7833c8029e0d4600a785698029e159a00a781c88029e0b8a00a782e08029e0b7a00a782dc8029e0b6a00a781d58029e16aa00a782f88029e187e00a784718029e0a5600a782948029e067600a780088029e100e00a7805380376075e00dd806d80376178600dd819180376131e00dd83bf80376104600dd830480376181200dd80028037617da00dd852981bb201b70495006dc05ac01b701dd006dc29dc01b7047b05324029e0a9a00a782ea8029e06e200a785af8029e0b6600a782db8029e0b7600a782df8029e0b8600a7833c8029e11ae00a781c88029e078200a7829d8029e0a6a00a782968029e0a5600a782988029e0a5200a782978029e010e00a786348029e021200a782ee8029e0a1a00a781908029e1666097c802dc0bc400b70b5f002dc16cc00b705b7002dc16ec00b705bf002dc170c00b706d9002dc171400b705c1002dc16f400b705b9002dc14b400b7052b002dc14a400b7005b0053c182c014f00870053c31a4014f008f0053c026c014f03b10053c1824014f029b0053c14241839008782958021e0a52008781918021e131e008780cb8021e0a1a077e802dc0d2c00b70c49002dc2d7c00b705b3002dc16dc00b705bb002dc16fc00b705c3002dc19e400b70097002dc022400b70bc3002dc0ec400b7029b002dc0c241865000181c8800060db2000182e2800060b82000182de800060b72000182da800060756000185aa800060be20001861f8000613ca000184718000616be000182d9800060b6e000182dd800060b7e000182e1800060a760001829b800060a5a00018295800060a5200018297800060766000180778000605320001828080006050a00018141800060752000181a180006066a0001826e800060b12000183ac800060002005b807e8016e10ba005b85688016e0696005b82a08016e1116005b85cf8016e0a36005b81918016e160e0c688011c1764004702f10011c1b6400470b5f0011c16cc004705b70011c16ec00470ac90011c3124004705bf0011c170c00470ab70011c17540047068d0011c2b5c004706790011c1a8c004703710011c235c004707010011c0cfc004705c50011c1704004705bd0011c16e40047053b0011c14dc0047052d0011c14ac004705290011c2ba4004705e50011c006400470023002dc0ecc00b700ef002dc0a6400b70501002dc0a1400b703a9002dc2e9c00b706f1002dc1a5400b701db002dc130c00b7013f002dc2b7c00b70995002dc2c3c00b70323002dc06f400b703b1002dc31a400b70c1d002dc090c00b70b0704824008e16be002382d98008e0b6e002382dd8008e0b7e002382e18008e0cf20023846b8008e0db2002385748008e0032002382f28008e1592002382ec8008e18920023855b8008e0baa002383468008e159a002381b88008e0722002382e28008e0b82002382de8008e0b72002382da8008e0756002385aa8008e0be20023861f8008e067e002383948008e019a0023835c8008e077e0023828f8008e02ca0023818e8008e0dae0023800f8008e0752002381b08008e06ae002381598008e0022002382498008e00ae002380118016e0396005b80af8016e1912005b83058016e0e260bc28011c029c004701950011c120c004700cd0011c1ca400470b5f0011c16cc004705b70011c16ec004705bf0011c170c004706d90011c2adc0047068d0011c2b5c004706790011c1a8c004703910011c1714004705c10011c16f4004705b90011c16d4004703ab0011c2d54004705f10011c30fc0047052d0011c14ac004703670011c14a40047052f0011c042400470bc30011c1c4c004703af0011c014c004707ff0011c151c004708a50011c06b4004705f70011c2344004700ff0011c21840047002305db4015e032a005782418015e08da005780668015e1582005784498015e013a005781a18015e0b120057819a81fc200a7046d0029c071c00a701cb0029c224c176d001982ee80066064206de800ac004c002b033d000ac0cfc002b06d9000ac1714002b05c1000ac16f4002b05b9000ac16d4002b0367000ac220c002b00e1000ac0374002b00db000ac038c002b00df000ac25d4002b0015000cc014c00330057000cc016c003300190043c021c01cf0c8f0073c259401cf0cab0073c0f0401cf03910073c0ef401cf05b30073c130c01cf05b70073c16ec01cf05bf0073c2b5c01cf0ab70073c2b2401cf05c30073c039c01e305e50078c03b401e301a70078c265401e301d90078c06dc01e301b90078c03cc01e305f50078c312401e302f10078c03bc01e300690078c225401e30aed0078c12bc11fd00ef829d803be0a6e00ef81d9803be053200ef8280803be050a00ef8141803be09ba00ef861a803be04560bdc8076c0cf401db03b50076c0a54122100e782df8039e0b8600e7836c8039e110600e7856b8039e12ea00e781de8039e072200e782968039e0a5600e782948039e06aa00e782a68039e05ce00e784848039e0efe00e78073803b6045a00ed81da803b601da00ef816d803be059e00ef8634803be021205f48076c16fc01db05c30076c1b6401db052d0076c14ac01db05290076c1dac01db053f0076c0c8c01db02f10076c31a401db010902fa4039e110600e784ba8039e0a5200e782958039e0a9a00e783bf8039e05ce00e7833c8039e0a3a00e781de8039e06e200e781b78039e0a5a00e785818039e0daa00e783b58039e042200e781918039e075e00e7807c831a201b3022b006cc081c0da9) (ReplayFast.packedGroup 3 0x2eb02f24000616be000182d9800060b6e000182dd800060b7e000182e1800060cf2000183808000607820001800a8000600260001819f800060db2000182e2800060b82000182de800060b7200018296800060a5600018294800060002002382e58008e0b9a002382e88008e16ea002385da8008e15d6002385e88008e019a002382808008e0a26002384c88008e18d2002381b68008e063a002381a58008e077a002383788008e0906002380ca8008e166a0023803d8008e0762002380b58008e183a060a8000c2d7c000305b30000c16dc000305bb0000c0f04000306d90000c1714000305c10000c16f4000305b90000c16d4000309e50000c0054000300130000c0cfc0003052b0000c14a40003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b85af8016e0b66005b82db8016e0b76005b82df8016e0b86005b82958016e176a005b86348016e180a005b82e58016e0a3a005b81dc8016e0cf2005b81e08016e077a005b85ea8016e0906005b80ca8016e14fa005b83558016e0046005b83de8016e03aa005b80d18016e134a005b85bc82382004706d90011c0d840047016d0011c15b40047) (ReplayFast.packedGroup 0 0x5b85758016e06da005b82948016e0a5a))))
def a17 : List (Nat × Nat) := [(0,0xfe079838418209804800ec042018), (10,0x1fc0f30608240082021), (12,0xed60f30708324182078), (17,0x34383f41e60bc04e81c40da02d), (41,0x5540bf82d80ec06c01f00f007603801b80c005a00c), (43,0x55409b033c1920b6047022010807f03c80ec06e004), (45,0x7101fc0f807983801820a004e82600a003e01e00b4054018), (67,0x7983c41c20de066832018a0c10568280130040), (108,0x37019a0bc050027c13a08b), (109,0x1fc0fa07103701780a003b01b80c005a00c), (118,0x3cc18209f04c00e8038018), (119,0x3cc1bc0c1050027c13a098047021006c018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1181128004615ce0011860e8004604ce0011827c80046111600118506800460646001182f280046049a0c688002c146c000b05cf0002c1764000b06d90002c1714000b05c10002c16f4000b053b0002c14e4000b05b70002c16ec000b06050002c16fc000b0ad70002c2b24000b02950002c0a34000b0a0b0002c170c000b0c490002c15ec000b03450002c0f2c000b06790002c01b4000b03dd0002c1a04000b08d70002c0bc4000b09910002c1ebc000b0c6d0002c1d54000b05dd0002c0f1c000b060f0002c0cd4000b005d0002c0654000b00d50002c300c000b00a9056d40006002a0001800980006067e0001836c800060b8a000182e0800060b7a000182dc800060b6a0001829d800060a72000184f2800060782000185af800060722000181d5800060b66000185aa800060b6e000182f8800060b760001861f800060b7e000182e1800060cf200018000800160b9e000581da8001601da000582ea800160bb2000585668001615ae00058564800160a260005814a80016051a0005832980016175200058008800160d460005862480016068a0005819c800160462000581dc800160bc20005817880016132200058636800160eaa000581de8001607660005819a80016032a000580028005e1416001783d78005e0c1a001784908005e0c120017806a8005e148a0017805482b6a000b0b5f0002c16cc000b05b70002c16ec000b06d90002c1754000b0ad30002c2b34000b03910002c1714000b05c10002c16f4000b05b90002c16d4000b03ab0002c2d54000b05f10002c30fc000b08e30002c144c000b05d90002c0ebc000b06770002c1274000b015f0002c20ac000b06090002c3024000b07d70002c01e4000b08670002c2b44000b010b0002c00141211000185af800060b66000182db800060b76000182df800060b860001833c8000607220001836c800060b8a000182e0800060b7a000182dc800060b6a000181d58000616aa000182f880006187e000181e08000613ca0001800a8000600260001819f800060a6600018296800060a5600018298800060a5200018297800060002001781dc8005e002e0053802a8014e13be0053828e8014e00b6005382ea8014e159a0053856b8014e156e005384718014e0d46005383468014e014e005381de8014e03c20053806e8014e077e0053806f8014e075e00538029802ce18d200b38070802ce012e00b38011802ce021200b38486802ce016600e380688038e019a00e380ea8038e030a00e381d88038e076600e383f48038e141200e380c88038e181200e384c5829fa00a70b5f0029c16cc00a705b70029c16ec00a705bf0029c170c00a706d90029c2adc00a705d50029c1a3400a70ad70029c19e400a706a30029c0cfc00a705c50029c170400a705bd0029c14e400a705350029c0c6c00a708270029c1e1400a705e50029c0d8400a7000f0029c014c01c702a30071c0a9401c701570071c2ca401c7034b0071c09f401c702990071c2e340c19005382488014e07220053836c8014e0b8a005382e08014e0b7a005382dc8014e0b6a005381d58014e16aa005382f88014e187e005385af8014e069a005382848014e0a02005383048014e0766005380488014e019a005380ca8014e00a607cc806fc2d7c01bf05b3006fc16dc01bf05bb006fc16fc01bf05c3006fc19e401bf00df0071c2f0c01c7031b03894037e16be00df82d98037e0b6e00df82dd8037e0b7e00df82e18037e0db200df855b8037e0baa00df83468037e159a00df81c88037e0b8a00df82e08037e0b7a00df82dc8037e0b6a00df81d58037e16aa00df82f88037e187e00df84718037e15ae00df80708037e01be00e382848038e0a0200e383048038e076600e3804d8038e019a01088070c16dc01c305bb0070c16fc01c305c30070c19e401c306a30070c1b6401c305c50070c170401c305bd0070c0d9c01c3052f0070c0d4401c3029b0070c2b3c0c1900df82ea8037e0b6e00df82dd8037e0db200df82e28037e0b8200df82de8037e0e4e00df860e8037e069600df83068037e01a20108806ec0f0401bb03b9006ec0ef401bb01e1006ec1b6401bb0b5f006ec16cc01bb05b7006ec16ec01bb0ad7006ec16fc01bb05c3006ec19e401bb05d5006ec1a8c01bb036b006ec304c01bb03b3006ec0a6401bb0501006ec154c01bb065503ca4029e078200a7836c8029e16be00a782d98029e0b6e00a782dd8029e00b600a7856b8029e0b7e00a782e18029e0cf200a782ea8029e0d4600a785648029e156e00a785668029e0a3a00a781dc8029e11ae00a781c88029e0b8a00a782e08029e0b7a00a782dc8029e0b6a00a781d58029e16aa00a782f88029e187e00a782968029e0a5600a782948029e06d200a782868029e140e00a7841d8029e0cf600a786348029e06da00a780d38029e014e00dd83058037601ba00df80ea8037e03b200df85088037e0bca00df82a68037e0ad200df834f8037e06be00df82ba8037e0f8600df81b0820d201bb0b5f006ec16cc01bb05b7006ec16ec01bb05bf006ec170c01bb03c1006ec1a3401bb0679006ec1a8c01bb08eb006ec03cc01bb03b1006ec0d44183900a780d38029e092a00a7804b8029e02d600a785288029e121a00a7823d8029e030a00a780de8029e15fe00a784c68029e0f0e00a782f28029e0bc200a781ac8036200b7051d002dc2d7c00b705b3002dc16dc00b705bb002dc16fc00b705c3002dc19e400b708d7002dc1b6400b705c5002dc170400b705bd002dc16e400b705b5002dc0eac00b70b55002dc17c400b703c1002dc14ec00b70539002dc14b400b7052b002dc14a400b705cb002dc173400b705d1002dc2dd400b70bb5002dc2bac00b70bd1002dc301400b700cd002dc08b400b70c69002dc0db400b70bbf002dc0a3c00b70225002dc0d1400b708f5002dc0ebc00b70491002dc016c014f03690053c19ec014f01a70053c2104014f016b0053c28ac014f03b10053c267c014f06ab0053c097c014f056b0053c0d6c17b9) (ReplayFast.packedGroup 3 0x5581ab801560e0a0055819182392002305b30008c0294002305bf0008c170c002306790008c275400230b570008c16bc002307af0008c00441155005382868014e0642005380cb8014e0aee067c800bc235c002f036d000bc0774002f01db000bc2f0c002f05dd000bc1434032d001182e7800460baa00118052800460b7e001182e1800460db20011855b800460d1a0011856b800460cf2001183518004611ae0011828d8004602ca001182e3800460bb200118178800461592001186248004615a6001181b7800460b8a001182e0800460a5a00118295800460a52001182bd800461322001183aa800460ea200118302800460862001181cd80046066a001181158004603b60011861f80046186a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1185668004615ae0011855b80046159200118569800460b860011833c8004600da0011846b8004602ca001182e4800460b8e00118351800460d1a0011800b8004600a6001182ee80046091a00118261800460022005581a88015605360055814a801560532005580798015612860055820c80156084a005580eb80156159e0055850d801561786) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x582ea8001606e20005800980016067e0005836c8001606ce00058294800160a5e000580278001600b20005800380016000a001182d98004616b600118052800460b7e) (ReplayFast.packedGroup 0 0x160a36000582e7800160bb2))))))
def a18 : List (Nat × Nat) := [(0,0x3f81e60c104c0240042018), (2,0xfe079830415a04001d0084032011), (11,0x381830415a0a004081fc0fa040), (41,0x3e41e60e106082b4140040), (45,0xe203f81e60e0060828013e09d04c0140076018), (112,0xbf20f306082fc13e08003f81c40c805e028013c02200e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31d0004c0d2c001303d90004c171c001301950004c2cd40013007b0004c18340013016b0004c30740c15000580008001600260005800480016002200058027800160122000582df800160b8600058002801b2012305bb0048c0294012305b70048c16cc16b5001180098004600020011800480046002a001185b0800461256001182d980046000a001182db800460b86001182df816ea001306d90004c1714001305c10004c16f4001305b90004c16d4001300590004c2ea4001303830004c0ddc0013029502bd400160db2000582e2800160b82000582de800160b72000582da800160cf2000584ea8001616aa000582d88001611ae000582e480016000a0009800a800260b9e000982ec800260baa000980008002600260009819f800260a760009829c800260022000981a8800260012009185b08024606ea009181c18024606fe0091861e80246006e009182d9802460a2600918146802460ca60091833b8024613d6009182db802461322009181a2802460462009181a48024610560091824e802460b76009182ee8024606fa0091860480246159a0091856b80246159200918351802460bc200918005802460122009380ef8024e012600a1856a802860fae00a180c282c8a01230bc30048c1aec012303230445401e60126007980ad82982001303510004c173c001305d90004c0bc4001306d90004c1714001305c10004c16f4001305b90004c16d4001306790004c275400130b550004c235c001305d50004c0cfc001305330004c14b40013052b0004c14a40013004f0004c001c001300550004c1474001300a50004c05940013005d0004c264400130acd0004c2b5c00130ac90004c2b4c001305c70004c1814001304130004c0e6c001305dd0004c1a8c00130c490004c16dc0013049f0004c076c001307510004c1d54001305b30004c08ac00130b570004c1cd400130c350004c16bc001303270004c1374001302250004c30fc001306ed0004c2c9c00130009003cc1c5c00f30771003cc31a400f3026d003cc05ac00f30b690455400460cf20011846b800460b920011836c800460b8a001182e0800460b7a001182dc800460b6a001184ea8004616aa0011800280046002a001182e7800460baa001180008004600260011819f8004606ce00118008801e6009e00798003801e600aa0079828e801e6014a007980b2801e6159a0079856b801e6156e00798569801e60b8e00798351801e60d1a0079802e801e60c0a00798209801e60736007982db801e60b66007985ab801e60b5e0079861f801e611c60079803c8024605360091814c802460832009182128024601120091854280246139e00918455802460392009180c38024613960091842a8024603b6009185e180246104605dc803cc173c00f306d9003cc029400f30acd003cc175400f3005d003cc0e6c00f30679003cc275400f305c5003cc170400f30605003cc16dc00f305b3003cc2d5c00f305af003cc30fc00f308e3003cc104c00f305d9003cc2b2400f30c49003cc235c00f3051d003cc059400f305c7003cc2b4c00f30ab7003cc2b5c00f302f1003cc172400f30533003cc1d4400f30991003cc1d5400f3022b003cc177400f30735003cc30d400f305e1003cc076c00f304dd003cc002400f300f3003cc070400f307cf003cc0d2c00f30089003cc1b3c0831005d814a815ea00ab05cf002ac176400ab05d5002ac1b6400ab05c5002ac170400ab05bd002ac16e400ab053b002ac14e400ab0b5b002ac0e4c00ab03cf002ac17cc00ab03c9002ac16cc00ab0c3f002ac144c00ab0295002ac0a3400ab0653002ac19dc00ab05b7002ac0d1400ab0231002ac20ac00ab05bb002ac0f1c00ab0c09002ac2b3400ab0ac9002ac2b4c00ab0091002ac238c00ab05e1002ac002400ab0c19002ac1f3c00ab0361002ac01e400ab06d7002ac1a6c0fad001182e7800460bb200118178800460db2001182e2800460b82001182de800460b72001182da800460cf2001184ea8004616aa001182d88004611ae001182ea8004606e20011829d800460a720011829b800460a6a00118299800460a5600118298800460a5e001185b08004606ea001181c18004606fe0011861e800460b660011828980046052a00118146800460ca60011833b800460b6e0011801b800461322001181a2800460672001181188004610560011810d800460b76001184f5800460c86001182ee8004606fa00118604800461762001183aa80046159a0011856b80046156e001185648004608ce0011824e80046091a001182a580046066a001184048004609be00118351800460d1a001182f0800460e7e00118391800460016001182c580046032a00118300800460b1e0011830a800460b26001182cb800460c42001180088015615b60055804e8015600ca0055823a8015614fe005582fe80156021e005582d5801560c260055802a801760b46005d808b801760232005d8312801760c52005d815e8189a00ab0539002ac14dc00ab0535002ac17b400ab0603002ac164400ab0617002ac165400ab0599002ac188c00ab059b002ac167c00ab05a1002ac184400ab05a9002ac17fc00ab0587002ac219c00ab04bf03ec40046032a00118050800460396001183f1800460f9a001184d28004606b2001180ed81ada000b00150002c173c000b05d90002c1754000b00010002c004c000b033f0002c1b64000b05c50002c1704000b05bd0002c16e4000b05b50002c14ec000b05390002c146c000b00050008c2d840023038f0008c0dec002303750008c0e0c002306a70008c16cc00230b550008c0a540023028d0008c0e04002305b70008c16c4002300370008c0d140023017d0008c16ec00230c3d0008c27ac002305bf0008c2b3400230ac90008c2ea4002305c30008c2a5400230c490008c24ac002306790008c0bc4002300530008c1ebc002308d70008c31b4002307550008c17740023037d0008c1c8c002303350008c0174002301950008c0354002307c50008c02a415b5) (ReplayFast.packedGroup 3 0x9384078024e0996009384048024e0a02009385d38024e0b8e009380088024e0126009783058025e0f5e0097860e82562012705290049c14b4012705bf0049c170c0127052b0049c31a4012701dd0049c1ca4012705010049c1b6401270ab70049c19e4012708d70049c1714012705c10049c16f4012700970049c2954012701a90049c1834012705dd0049c282401270321033e400460646001184458004604e20011813e81a5a001305b30004c19e4001308d70004c1b64001305c50004c1704001305bd0004c16e40013052d0004c14ac001305290004c1c6c001305130004c172c001305cd0004c2ed400130aeb0004c2f44001309910004c0334001304810004c140400130c690004c0db40013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d70049c0d9c012705290049c14bc01270acf0049c0db4012701dd0049c077c012706df0049c1bc40127068f0293400260b66000982df800260b860009833c8002611ae0009836c800260b8a000982e0800260b7a000982dc800260a5a00098295800260012009382e88024e0baa009382ec8024e1592009381788024e1892009383a88024e0eaa) (ReplayFast.packedGroup 0 0x49c1a8c0127))))
def a19 : List (Nat × Nat) := [(2,0x3f81e60c104c0240074021), (4,0x32e97441e60e106082f814009f04e02600fe04001d8070032011), (8,0x1c507983c41c20c105f02dc140040), (42,0x2d403cc1c20c1056027c13804001d0070022008), (46,0x1e60c105d827c13a03a), (60,0x3e81e40e203801680a4018008), (72,0xcb80f3060827c07401c), (73,0x7032d383cc1c20c506082100fe07103201780a004f01f00bc02200e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe781a58039e02fa00e7864e8039e0bc600e782f58039e175600e78054826e201c704950071c16ec01c7050d0071c0c8401c700530071c0a8c01c701570071c0d2c01c7089d0071c2a3401c709430071c05f401c700b705964037e0a3a00df80b28037e067e00df82948037e0a5e00df82e38037e01be00e382e68038e06e200e382ea8038e0bb200e3845e8038e014e00e381788038e0bba00e3800c8038e0a4e00e381738038e059e084e806fc147401bf0165006fc171c01bf053b006fc14e401bf0299006fc140401bf0729006fc274c01bf0553006fc264401bf08f3006fc174401bf05dd006fc08b401bf028f006fc037401bf08a9006fc1bac01bf06b9006fc0be401bf08af006fc190401bf00d9061a40376045a00dd81788037611fa00dd86368037617ba00dd847681a2a01ab053b006ac14dc01ab05cb006ac227c01ab05d9006ac22f401ab0299006ac140401ab0285006ac0a0c01ab02f1006ac312401ab04dd006ac239c01ab022b061a402ce0a7600b3829b802ce06a200b38068802ce019a00b3844e802ce0b9600b3844f802ce0bb200b3845e802ce0a0200b38142802ce050600b38178802ce043600b3826e802ce11ce00b38115830d20143004f0050c16ec014305b70050c16cc01430b5b0050c1474014301650050c001c014300130050c0cfc0143052d0050c14ac014305290050c19e4014308d70050c1724014305c70050c0284016705d50059c02cc01ab0351006ac034401ab00cd006ac264401ab089d006ac2e8401ab089f006ac177401ab0a09006ac004401ab048d006ac076c01ab08ab006ac31a401ab0047006ac056c14f500b3819f802ce002600b382dd802ce0b6e00b38027802ce0b6600b385ad802ce0cf200b3846b802ce0b9200b38050802ce0e3600b382ea802ce06e200b381b7802ce0a3a00b380b2802ce0b8e00b3824a802ce016600d582ee80356003200d5828680356064200d584c88035600a600d582c080356054600d580ab80356053200d5807a8035601ee00d581a580356113a00d584a180356113e00d5834080356165a00d5823680356016e0a8c8059c0cfc016700130059c16dc0167004f0059c16cc01670b5b0059c19e4016708d70059c1724016700a10059c17540167051d0059c0594016705c70059c069c0167052d0059c14ac016705290059c130c016701db0059c029c0167089f0059c0a64016705010059c004401670c690059c011c016701270059c2944016708ad0059c1ebc01670c1d04ac4029e03b600a782468029e034e00a783948029e08da00a7858c8029e17d600a780ca8029e004e00a780e580272014305b30050c19e4014309d50050c2d5c014305af0050c1474014301650050c235c014305c70050c14b40143052b0050c14a4014305cb0050c1734014305d10050c2dd401430bb50050c2bac01430c050050c2f84014300cd0050c1204014305010050c31a40143036d0050c1774014308f30050c0654014308f50050c01ec0143016b04564003e0a5a000f82958003e0a52000f82df8003e0b86000f833c8003e00da000f84ea8003e11ae000f82e48003e001e00a185ad8028616ae00a1828e8028602ca00a182d7802860b8e00a180508029e0b9600a785da8029e15d600a786028029e17c200a780668029e090200a786348029e06da00a782ee8029e032a00a7803d8029e02ce00a784a88029e0d5600a780a782d12014305bf0050c170c014306790050c235c0143051d0050c0594014305c70050c069c014306d90050c1714014305c10050c16f40143036f0050c1754014305d90050c2b5c01430ac90050c022401430ad30050c1a8c014302f10050c3124014303510050c0344014300cd0050c239c014307550050c26440143022b0050c177401430c350050c1234014301db0050c08940143060f0050c22c4014303990050c30fc014300a10053c2f0c014f03230053c09c4111500a182618028614a200a18456802860f5e00a1860e80286115600a1827c80286049a00a1850681792001f05bf0007c170c001f06790007c235c001f06d90007c1714001f05c10007c16f4001f05290007c16cc001f000f0050c1474014301650050c171c014300970050c18340143029b0050c2644014305dd0050c1234014300a10053c1764014f0ac90053c0224014f02f10053c086c014f00cd0053c239c014f060f0053c31bc014f022b061a4028603b600a1833c802860db200a182e2802860b8200a182de802860b7200a18296802860a5600a18294802860b9600a185da8028617a200a1860280286019a00a180ca8028618d200a181338028600f600a180b58182a012f05bf004bc170c012f0679004bc235c012f051d004bc0594012f05c7004bc1b64012f05c5004bc1704012f05bd004bc16e4012f052d004bc14ac012f0529004bc0344012f0089004bc2ed4012f0be1004bc31a4012f0b3502ee402260b7e008982e1802260cf20089846b802260a3a008980b2802260b8e0089836c802260a5600898294802260baa008982ec8022615ae0089855b802260d4600898178802260d1a00898043802260a9a008981678022605ce00898427802260efe053e8043c16fc010f05c30043c19e4010f08d70043c1b64010f0ae90043c1794010f00190043c076c07a9000f82df8003e0b86000f833c8003e0db2000f82e28003e0b82000f82de8003e0b72000f82968003e0a56000f82948003e0a5e000f83818003e0012000f81a88003e0cda000f814d8003e0532000f81b88003e0baa000f82ec8003e159a000f856b8003e156e000f85648003e0796000f84a18003e15a6000f83518003e05e2000f83468003e0126000f85e18003e0e0a000f81918003e0eba000f83d08003e001e008783ba8021e0a9a00878043802260efe008983058022610460089804482e32001f03230007c1b64001f05c50007c1704001f05bd0007c16e4001f051f0007c1a3c001f06d70007c1c4c001f05e50007c0d84001f060b0007c003c012f0089004bc01bc1831) (ReplayFast.packedGroup 3 0xe781b88039e08da00e7828e8039e0a5600e782948039e0a5e00e780788039e06da00e780ee8039e01ce00f58227803d60a1200f58382803d6115600f58088803d60eba00f58293803d6055e00f5807a803de067200f7837c803de112a00f78166803de016e00f78184803de148a0420807ac16dc01eb08ab007ac239c01eb0753007ac0a6c01eb0335007ac108401eb0a89007ac291c01eb00a9004f403c6034e00f1824a803c60b9a00f1838d803c608da00f182b5803c6193200f180e6803c6067200f18057803c60ea600f18231803c6101200f182658178201db01450076c051c119500e7824a8039e0b9a00e782ea8039e129600e782368039e0a6600e782988039e02ae00e781518039e0842))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe382408038e08da00e380278038e0b7600e382db8038e0b6600e385ad8038e0a3a00e3819f8038e014e00e380718039a01e305330078c14c401e3017b0078c05e401e305e302f54039e0b9a00e782ea8039e074600e782db8039e0b6600e782008039e16ae00e782d78039e187e00e784718039e034e00e7824a8039e0bb200e786248039e05e2) (ReplayFast.packedGroup 0 0x38e0b9a00e384a58038e0baa00e380788038e0e36))))
def a20 : List (Nat × Nat) := [(7,0xcba0fe079830414009f04c018008003b00e0064022008), (67,0x32e87141e60e106603040fe07d037017807c03b), (68,0x65d0e283cc1c20c1050027c13a09803f810007c03b), (75,0x65d2e883cc1c20c1050027c13a09803f810007602f), (80,0x1abccb80fe079838418204001d8084032011), (83,0x38a07f03e81e409e03e01d80dc042019), (89,0x1ab8c680f3070830413e09d03f810007e03b), (106,0x6ae31a03cc1c20c104f8274080036), (110,0x1e60e106782f81760b7055828013e09d), (111,0x1dacd5c0f3070830413e09d04801fc08003e01d80dc042019), (113,0x3ab19701e60e106082d813e09804201fc0fa05e02000f80760370108064022004), (118,0xe040f303f817c0a804f), (120,0xeac71707981fc0de04f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2782f08009e15ee0027838d8009e11ae002780278009e16b60027828e8009e0a720027829a8009e06ce002782978009e113e002782368009e0902002780668009e00fa002782ee8009e014e002782e38009e004e008b85e18022e0636008b84138022e0f06008b83c28022e0e26008b84578022e06b2008b81b08022e115a008b847d8022e0216008b83e88022e0922008b80898022e022a008b808f8022e1122008b85608022e023a008b825e82342004f01950013c0334004f04810013c11b4004f09a50013c2c7c004f01df0013c072c004f01d70013c0cd4004f00270045c2b04011708730045c1ddc011703430045c16040117015b0045c1fc401170c470205401f6019a007d8236801f60e36007d81b4801f60a1a007d841d801f606da007d833d801f60b0a007d824a801f6034e007d80e6801f61932007d8231802ba006300010018c013c0063033f0018c004c006300150018c0014006300590018c001c0063000f0018c16ec006305b70018c16cc00630b5b0018c14740063052d0018c14a40063052b0018c22d4006308f70018c0594006300a10018c0354006304810018c0274006305cd0018c1754006305d90018c22f4006302f10018c312400630031003ec0e9c00fb0403003ec27bc00fb0b57003ec16bc00fb0c3f003ec037c00fb008b003ec01f4011f03510047c032c011f09910047c1c9c011f06550047c108c011f04570047c023c01370453004dc09b40137009b04554022e074e008b82dd8022e0b6e008b82d98022e0806008b85ab8022e0b5e008b861f8022e0a3a008b80b28022e0a5a008b82948022e0a56008b845a8022e11ee008b84f78022e0b9a008b845e8022e0902008b82868022e0a12008b822b8022e1156008b80478022e0136008b82298022e0646008a804dc2bdc0137036f004dc07a40137009b0071c093401c7099904834022e0a6a008b828e8022e02ca008b82968022e0a52008b82958022e116a008b847b8022e13de008b82868022e08ae008b82618022e0bf6008b82d68022e0b4e008b82d28022e0b76008b82db8022e0a12008b84558022e0b9a008b845e8022e186a008b81938022e074e008b82d98022e0806008b85ab8022e0b5e008b861f8022e1536008b82f08022e11c6008b824a8022e15ee008b838d8022e06e2008b82368022e0a76008b82998022e0a62008b82978022e0e0a008b80888022e0eba008b82938022e115e008b83198022e0566008b81578022e11f6008b80858022e0c56008b82f78022e059a008b82ce8022e0b1a008b81848022e0c3e008b82c78022e0846008b84098022e1246008b840d8022e195e008b830e8022e011600e380388038e0c3200e3813c8186a011f03710047c14cc011f052d0047c14a4011f052f0047c0d8c011f00470047c1c14011f03230047c0444011f075d0047c149c011f06330047c0abc0599007d81d3801f60b76007d82db801f60b66007d8201801f616ae007d82d7801f6187e007d82e6801f61536007d845e801f60bc2007d82ea801f611c6007d828e801f602ca007d8296801f60a52007d8295801f6116a007d847b801f613de007d824a801f615ee007d838d801f601aa007d8236801f6011e007d8151801f602ae007d81a5801f61232007d8211801f600fa00e383888038e0f7600e382078038e04fa0046803ec01f401c700b70071c2dec0f9d008f81d38023e0b76008f82db8023e0b66008f82018023e16ae008f82d78023e187e008f82e68023e1536008f845e8023e0bc2008f861a8023e0a3a008f80b28023e0a5a008f82948023e0a56008f845a8023e11ee008f84f78023e0bb2008f86248023e05e2008f838d8023e0baa008f806a8023e0902008f82368023e0a66008f82988023e06da008f81918023e0642008f82298023e008e008f822b8023e011e00e3819c8038e17e600e383a98038e01c600e7814d8039e09be00e781738039e05fe00e783cb8039e0c6602cc8047c2a6c011f05d50047c0e9c011f05b70047c16cc011f04030047c2d5c011f05af0047c30fc011f08e30047c1254011f0af70047c1c6c011f00e70047c1c9c011f029b0047c108c011f008f007ac01c401eb07bb007ac02dc016100e7824a8039e0e3600e781a58039e123200e784cc8039e016200e784838039e031209048071c147401c705330071c14bc01c70bf30071c1d4c01c706d50071c1e9c01c7029b0071c0a7c01c703350071c137401c704d70071c0cb401c704fd0071c204c01c7074d0071c225c195900df82658037e045600df840481d4a0063033f0018c013c006305bb0018c16dc006305b30018c2d6c006300d50018c0274006300b30018c037c006304590018c235c0061009d828e802760a76009d829c802760532009d8280802760e52009d84e9802760aa6009d8479802760ba2009d811680276051e009d806e802760dd6009d817c802760cd6009d836a8027609c60c348018c16ec0063004f0018c16dc006305b30018c2d6c006300b30018c03540063051d0018c05940063033f0018c14dc006305350018c14a40063052f0018c1734006303710018c1754006305d90018c22f400630add0018c2a6c00630af70018c0bc400630c490018c03b4006300e30018c1bc4006303a50018c16bc00630c3f0018c238c0063001d0018c11540063050d0018c0c84006307b10018c149c006302e70018c0b3c109d001d82e6800761296001d80788007601da001d82408007608da001d8299800760a62001d80ca8007600ee001d82f1800760bd6001d800e800c6035e003183ff800c60396003180e6800c6013a0031862b800c6006200e6800ec1204003b052d000ec179c003b08cb000ec22dc003b00ff000ec007401eb0861004e4039e032a00e782e68039e0e3600e782a38039e0e2a00e780e58039e03a200e782328039e158200e7825e8047200ef05cd003bc1c6c00ef0481003bc11b400ef01ad003bc151c00ef01cb003bc073400ef009d003bc0cd400ef0c57003bc1d4c00ef00770073c0ce40e29) (ReplayFast.packedGroup 3 0x2eb0045c07540117090104574009e00b2002782268009e009e0027819f8009e0026002780038009e001e002782dd8009e0b6e002782d98009e16b60027829a8009e004e008b82e68022e0ba2008b85ba8022e045a008b85df8022e044a008b861a8022e09da008b85008022e09a2054a8013c0164004f006d0013c14ec004f05370013c1754004f05d90013c22f4004f0c490013c30d4004f00270045c0a64011705010045c1ca40117022501414009e00b2002780368009e117a0027861a8009e064e002782968009e0a52002782958009e116a002782fc8009e1176002783518009e073e002782db8009e0b66002781fe8009e16ae002782d78009e187e0027854d8009e11c60027856e8009e1406))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5cb0045c1734011705d10045c2dd401170bb50045c2bac01170c050045c2a8401170c7f0045c2a74011704810045c03340117028f0045c2dfc011704470045c0db4011708ad0045c0cd40117041f0045c247c01170a3f0045c138c01170b4d0045c05d4011709390045c171c0117067b0045c1b540117035b0045c267401170a7f0045c26940117) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4cb0045c13240117052d0045c14a40117052b0045c22d4011705f90045c235c0117006d0045c1474011705b70045c14ec011705390045c14cc011705310045c14bc0117) (ReplayFast.packedGroup 0 0x45c08ac0117))))))
def a21 : List (Nat × Nat) := [(14,0x3ab1c08afc0f306f02d814009f04701fc0f2054028013c07c03b01b806401c004), (19,0x3f81e60e0060826011404001d8084032011), (24,0x7f03cc1c20c104c0240042011), (59,0x2bf037816c0a004f82380fe07603701ac0bc03e01d80dc032004), (62,0x76b0e283e41e60e006082600fe06e02f00ec06e00b), (69,0xc681c407983801820a004f827411607f03000ec032011), (78,0x1e60e106082dc14009f04e8240080037), (111,0xde06b02d814009f04e826011c08b)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x34b0001c1624000704890001c000c003707d3000dc19340037006b000dc0ccc0fd9000f828e8003e0db2000f85b08003e0b66000f82db8003e0b76000f82ea8003e0b7e000f82e18003e00da000f855c8003e156e000f83468003e0cf2000f856b8003e0d46000f85668003e0bb2000f81ba8003e0b8a000f82e08003e0b7a000f82dc8003e0b6a000f81bd8003e16aa000f82d88003e187a000f829d8003e0a6e000f82998003e0a62000f82978003e0692000f80688003e152a000f80078006e0532001b82808006e0e52001b81428006e0aa6001b834b8006e0e4e001b832a8006e0686001b81b68006e04ea001b81a58006e0712001b83058006e1366001b84db8006e02c60a7e8007c0344001f0b610007c16cc001f05b70007c16ec001f05bf0007c170c001f006d0007c1b64001f0ab70007c1a34001f06790007c2b5c001f06a30007c2b24001f0c490007c2b34001f071b0007c235c001f03750007c1714001f05c10007c16f4001f05b90007c16d4001f037b0007c2d54001f05b10007c30f4001f05330007c14c4001f052f0007c1c8c001f046d0007c1204001f000f000dc17840037007d000dc0e2c003701e1000dc322c003701cb000dc0734003701d7000dc2eac00370a1b000dc29fc0037047904484003e0e46000f82408003e08da000f81ba8003e0db2000f82e28003e0b82000f82de8003e0b72000f82da8003e06f6000f85aa8003e0b62000f861e8003e152a000f82958003e0656000f81158003e01be000f83768003e0582000f80338003e0036000f804f8003e0152000f83e28003e068a000f80378003e0f1e000f810280dfa000f00050003c0004000f00150003c004c000f033f0003c14b4000f05290003c14ac000f08b50003c14cc000f05310003c14bc000f004f0003c0164000f00070007c003c004f05bb0013c16dc004f05b30013c2d6c004f00310013c01b4004f044d0013c17e4004f03fd0013c0e7c004f0b570013c16bc004f0c3f0013c009c00e7032b0039c132c00e7022b0039c022c00e705d50039c2a6c00e708bb0039c238c00e706ed0039c1a8c00e7009b0039c227c00e708090039c11b400e704810039c033400e70c670039c2efc00e7029b0039c107c00e700670039c027c00e700a90039c21ac00e707c50039c040400e70073053f4026e0baa009b82968026e0a52009b82958026e116a009b82fc8026e00da009b845d8026e0d46009b856e8026e1406009b82ec8026e0432009b81cf8026e0b6e009b82d98026e07fa009b85ab8026e0b5e009b861f8026e1536009b84718026e15ee009b81158026e0a3a009b829d8026e0a6e009b814c8026e0a02009b83948026e050a009b82a98026e17ba009b83938026e0caa009b81a18026e06da009b81608026e0696009b82238026e011e009b820f8026e122a009b85048026e04ba009b82488026e1156009b83c78026e08d2009b85098026e065a009b85978241a011f06a30047c0d9c011f052f0047c0344159d) (ReplayFast.packedGroup 4 0x37b0001c2d54000705b10001c30f40007033f0001c14cc000705310001c14bc0007006d0001c2ea4000700290001c0ddc0007000f0001c0e0400070003000dc1c8c0037046d000dc1204003700cd000dc006c0063050d0018c14240063038b0018c0df4006301e10018c0654006300270018c1f34006300630018c0194006301cd0018c075c006306ed0018c29fc00630a1b0018c11e41121001b81c08006e0536001b85b08006e0db2001b82e28006e0b82001b82de8006e0b72001b83938006e0696001b860e8006e0036060a8013c0334004f01e10013c0654004f0ac10013c072c0f99001b81c08006e0536001b828e8006e0baa001b85b08006e0b66001b82db8006e0b76001b82df8006e0b86001b836c8006e156e001b83468006e0cf2001b856b8006e0d46001b846b8006e06ea001b82e28006e0b82001b80ab8006e0caa001b83938006e06da001b81c48006e179a001b80848006e0bba001b833d8006e1472001b82b58006e02d6001b84848006e03b208e88001c0a6c0007051d0001c1b6400070b610001c16cc000705b70001c16ec00070ac90001c176400070c490001c2b34000703710001c0dd4000705c50001c1704000705bd0001c16e4000705b50001c0dec00070b550001c16c400070c3d0001c14ec000705370001c14a40007052f0001c1404000707290001c0a14000702830001c282400070c1d0001c1c9c00070c6f0001c0d0c000703350001c0df400070c090001c2ec40007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x723000dc1404003705d5000dc2d84003705b3000dc16dc003705bb000dc16fc003705c3000dc19e4003706d9000dc2b5c003706a3000dc1714003705c1000dc16f4003705b9000dc282400370c1d000dc0df40037060b000dc2c5c00370a6b04844003e0bb2000f81788003e0db2000f85b08003e0b66000f82db8003e0b76000f85648003e1892000f82948003e012e000f80448003e0702000f81a88003e019a000f83a88003e0e46000f86378003e04560c348001c175400070b610001c16cc000705b70001c16ec000705bf0001c170c000706d90001c2adc0007068d0001c19e400070ad70001c1a8c00070acd0001c1c6c000703750001c1714000705c10001c16f4000705b90001c16d40007) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb853f8002e0a12000b85998002e021e000b83058002e001608688014c14b40053052b0014c1d54005307510014c2024005304cb04074006e0926001b82ec8006e0baa001b83918006e0532001b82808006e0022001b85d38006e0712001b81c68006e034e001b800d800a6070200298338800a614aa002983d780dfa00370389000dc07740037) (ReplayFast.packedGroup 1 0x2e0a5e000b80168002e00e2000b80588002e016e000b805c8002e0f8a000b85d58002e1242))))))
def a22 : List (Nat × Nat) := [(1,0x1c5079838018209f04c02400fe04001d8084032010), (3,0x3f81e60c104c0240042011), (5,0x38198d8bf45d107a03cc1d40e606082e816c0b205702500fe06e032013c07c03c01d80e006e032017807401c00b), (7,0x1c507983841820a004f827413009003f8100076010), (13,0x38a0f3070830414009f04801fc08003b01b0074032010), (19,0x16c07f03c81b80c205e01d80e006e026), (20,0x1e60de05f02e816c0a004f827013008e), (71,0x70307982000fe07103201780a004f01d80bc02200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1629 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1629 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1629 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1629 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1629 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1629 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1629 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1629 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1629 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1629 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1629 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1629 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1629 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1629 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1629 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1629 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1629 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1629 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1629 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1629 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1629 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1629 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1629 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1629 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1629 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1629 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1629 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1629 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1629 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1629 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1629 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1629 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1629 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1629 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1629 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1629 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1629 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1629 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1629 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1629 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1629 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1629 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1629 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1629 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1629 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1629 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1629 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1629 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1629 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1629 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1629 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1629 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1629 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1629 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1629 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1629 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1629 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1629 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1629 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1629 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1629 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1629 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1629 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1629 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1629 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1629 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1629 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1629 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1629 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1629 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1629 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1629 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1629 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1629 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1629 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1629 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1629 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1629 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1629 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1629 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1629 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1629 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1629 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1629 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1629 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1629 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1629 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1629 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1629 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1629 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1629 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1629 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1629 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1629 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1629 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1629 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1629 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1629 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1629 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1629 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1629 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1629 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1629 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1629 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1629 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1629 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1629 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1629 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1629 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1629 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1629 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1629 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1629 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1629 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1629 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1629 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1629 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1629 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1629 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1629 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1629 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1629 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1629 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1629 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1629 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1629 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1629 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1629 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1629 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1629 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1629 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1629 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1629 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1629 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1629 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1629 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1629 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1629 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1629 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1629 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1629 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 44, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1629 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9068) : outRef i%2≠0 → outRef i/2<1629 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
  · by_cases he0_35 : i<2240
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
      · by_cases he17_26 : i<1664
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
              · by_cases he24_25 : i<1600
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
        · by_cases he26_30 : i<1920
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · by_cases he33_34 : i<2176
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
    · by_cases he35_53 : i<3392
      · by_cases he35_44 : i<2816
        · by_cases he35_39 : i<2496
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
          · by_cases he39_41 : i<2624
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · by_cases he42_43 : i<2752
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
        · by_cases he44_48 : i<3072
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
      · by_cases he53_62 : i<3968
        · by_cases he53_57 : i<3648
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
              · by_cases he60_61 : i<3904
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
        · by_cases he62_66 : i<4224
          · by_cases he62_64 : i<4096
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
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
  · by_cases he71_106 : i<6784
    · by_cases he71_88 : i<5632
      · by_cases he71_79 : i<5056
        · by_cases he71_75 : i<4800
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
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
        · by_cases he79_83 : i<5312
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases he83_85 : i<5440
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · by_cases he86_87 : i<5568
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
      · by_cases he88_97 : i<6208
        · by_cases he88_92 : i<5888
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · by_cases he95_96 : i<6144
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
        · by_cases he97_101 : i<6464
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
    · by_cases he106_124 : i<7936
      · by_cases he106_115 : i<7360
        · by_cases he106_110 : i<7040
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · by_cases he113_114 : i<7296
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
        · by_cases he115_119 : i<7616
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
      · by_cases he124_133 : i<8512
        · by_cases he124_128 : i<8192
          · by_cases he124_126 : i<8064
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9068 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9068 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9068 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9068 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9068 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9068 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9068 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9068 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9068 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9068 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9068 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9068 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9068 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9068 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9068 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9068 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9068 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9068 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9068 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9068 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9068 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9068 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9068 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9068 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9068 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 29, newAt (1600+i.val)<9068 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1629) : newAt i<9068 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
