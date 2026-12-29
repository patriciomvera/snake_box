import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x39d85993dd4e61877a1b686861860a3619f368816e15d08d214d45342988550153c899226051f2dcc55922aca3f86ce19e867618209fc93d24ec93a09f2181235074305901631d141611d0416015c81ff054c2670f183be052426109803180c2c3050c102580950253086420d0818205 else 0x86303ba0edc3f10fc15a6568545153d144151e5478041145c040545703f944e513220d88161fb87c21e1871a1b986921892f44bd24254bfc2f510e0312d0cf4338c47434cc484d310d54d2105d472e1c5246a1c435fc729436c5ad1648e88164459f3e3859e1610e6e168d0421688589) else (if page < 3 then 0x4b4d66a5cae25d8872212475d1dd59051dc477d6435c4a25c886e1a841b15c557255c43e8554f3e7d4e03a6d4df537a244886a1fe872a1bc869e18d2e6cb9856d15b62eb8b9a56dd5b356d4a8629f15452a1154323bc8f923b94d823d45ba16f553f17005bf56894ce53345bc54f153b else (if page < 4 then 0x6bc1cbd72f1aea7601b116c41cd37349aed74f9d3d6bf5caf69f9d7f69e9cdf652592f64b5a7f69f5a6e69a9a696891a046831a07681593d64dd94a64fd93a64e53ee4fbd3f04fc53f75b2d3fb5b393fe5b3e26c89ae269897e21e885220c87e21e8873a1c086ad744897a21d4b3d668 else 0x50b943050c9d977c69d8f7669f1d7641f6b7655f17767df1f7645f6c7659f187ed1d997c71f6a4a1128a4a15ed27ebded07db518e79b5f656d89b477a89b457bb5b547a41e8f7c55e9679a1a826a19e626885ec76881e3f7b29ec67b0dec27a8d94f78f195278e594d7999e67797de5b))) else (if page < 8 then (if page < 6 then 0x7781ddc8395da976a20ae75860968399d0181a9b6d6db20646dc1b6f8241b726dc60a76dae0628185b6e822a0896991594561558857655d857995d557595d7579209168a1a2780e1a2680d5a2580d203381da065656995980c595880be02e655e02a8115db44f71428508d42c50d1426 else (if page < 7 then 0x2a208fd1a385c60fcc32a08be019807210f806a110807e11284fe111808211385021158505ff87fe5ffe7fe9fff80020fd83fe1387f3a13583b20e983b60eb84b21497dde1297c9df2982de0b384ddefe7bf5f068285efc8281f04827e13084adeb27ac5eb881c9eb07ade0717ada070 else 0x28189fc27cc9bc26bc99e21d087021ac86020f883520447ee1f7c7b814044fe13e84f613b44e213604cf1314494121446110d041d4f8a02650fd7dd5f3d7c65ec57ad5e4d78e5dcd7475ce572c5c817135c016d25a3967959695ff55414e24d9531a4889100423cee43a98db135a0c77)) else (if page < 9 then 0x5d416b65ac16aa5a9569f559555954b151653054be52ed4b752cd4ab525d27449c526a496924e491523c45dd17345bd166456914d451113840c102c409d02340710113fc4fe83ef8f6a3d94f613d74f573d34f413ce0f2d3c48f063bd4d1a3440d08337ccd63328cbc2d00ad32878a13 else (if page < 10 then 0x7911fa3790df9a78f5e3b7071bc86ee1bb76f8d998630d8565bed78b5de0ee236bd70d5180953253c95259916611d8c7601d8563b58e545b29e0a704c3ca763e5929e237920f2398e8f23891b4359d3181bd521f1bd1209445510f35600e41b9c28109680d58ac979d5e5d7805d65755 else 0x6d6993470d594168f4bff68f1bbe793206077acc3230b8c3071b1add533214a7b4ded77b59ed58201e6e79c5e708495e6f8489e45810604080fddf6848e11a8459c3470bdc2e70b582f7bd5d537f7dd597bd1fb17559ef17ec1cf87aa5ceb7e75cf77aa1f6773c5ea47d99c467921fe4)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x8a922a38a8a2a08a7e29e8a7629c8a6e29a8a5d3274f240ed159dcef69658a276860837df9df5779c36677ddb397b81c206969c2b63e918756417bb1d58c655025f8549f9bc770c1c316f39be75f4e09e81bd7c85ee9c045028e526f78be16b51bcb2f2dad86eedbe06f05a3e7055be6 else (if page < 13 then 0x64f9c9f7a6d9cc7c65a5b697c04c14397ea7baa0a2561cbfb46f11c066f42cb306d79979792f65b7d5c03331bcd5705de978b906830e5df47cf5ea12fe1d3a65e20d646a50363dc12963278c9d5b1d60a58e159b21f170a5bc165f54e174b00d94c55e997764f860014e0d5934a657c4 else 0x83e43f45ef01172d75a986995c3707d02cc8abd64d29e88b350796da70a9bd2438482f5d957a15b61acc6f61bd07a688fa411450534e5e3447b84998231dec4c6dfd464952e277b57e14ff0c5d310d7625ead7d4672da955f55eb33e3dbe45f48f52552855e5b79a0260d0e5e2db487e)) else (if page < 15 then 0x6a85c9a622591c6465e5567adebe67f1f997e51f907e4a1027f61fdd7f6a057729564874d1d3569118ea695df4182e5f3a75d9d7a773192663fd8f063a59be63b1dc77cedf3e7cf1f915f7daa96905a426449e268169e7f5f79ab76acdede67b5e315fc57f06b39ad76f55adb65cd9ef else (if page < 16 then 0x1a500ef7bac6aa0554a742e5028c8235c161ae9a0f76f5a33690c39030c55e830bcd2434ec2e70bb0183061532e4cbc35a0da038a57a43520e701990a981ac06a5a310b11a367bcdfcd6479fd07e219007f1defa69159d0673d88875b5d6b75b1f0875c1dc9673a00380160047f65d6e else 0x22151f80a90d8b15512b34c95f347ab9eaa7c016d76ef10446b4d7d66d21b057958cbe63dd9c76cf5b5764618f16be98fc6b49ad66b45e8d48d1bd37a460126f099cd7549ad06b55f627d8589c627589e65bd974627dfac83b9faa7ea60c9061cbd03008bdc0b1454329708c829c85a5))) else (if page < 20 then (if page < 18 then 0x7ba456d0a95d030dd01897719f8b5c08bb456b20c72e5953a3dc8e5758856604a611ab40e14c7596d2317f482ca40092146fd50164140fbd5f2492640116c22c19971583d0796fd0073530d7636f0dacf0955bc66f0123e4341f126a6def6707dc7106dd9bb35dc8a04ad92cc1abc8e3 else (if page < 19 then 0x72882777e1cc5742d9b286c9c6a70635b2478b5b2b28c0daa142cefa172131f0d31e2f7785a53147484d70d9499526887a16adce471a457b750802b4c848ce8ab5e857a782c10b020b01a5453d2f64a5e58415c36f65c4067f407f05681598ac1df846485174c99de515f16d415b9e99 else 0x739d6036ef5bfb79257b914217642d7ca314580d226b6400a47c80890d342b8016c5d122105d342810940e6872760ac37e23a429f0d7d3244725de2143ca5f0d2836d0d04c20144cc0f3029c18065db5e23911de2f5d58a12a118903e434614658ef68d48c415bc19414b5d8e7e25dea)) else (if page < 21 then 0x50514035b8433507248e02ff43480aa5de634990c009b836e3020c09230414c360888822008ea0d710561628c246f15bf21511e271c6532205a455234b92b21ca827822346a80d842e928a1af9551d91a2b095226ce921749e088c71a01dc6cf9b4e22051cf5d804381144420792de8c else (if page < 22 then 0x65954223199bbf6fbdadc659996441780016f7039165796526ccd74c04196ed0d41f8014843376cd9e2c173df862fb8baf5bb843a49643452f0cbc27a21e897a193572fbda341ae52a27a80bf2307cc1d50693593adcdb203dda636c69e320729db37d7528256f605c14a9b6479e5e92 else 0x22b52309a972e1c41201bdacb48580967065c177eadc2670690e6488c5d24c490985bbcc0d3a11a9646c5c0e0d2d88f16dd3d346152606ff56d001d15a4010925e03ecb956a65bf847091b86f751846d756336c71b616cd02f10f0c2b029c43f2712609967193e6)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x6a2053169cc05114910e96ca1c564419ae544055dc3029c676c705545e7535902808a771a13884459a858c89fca656c88c43a1ef36a19a7244208bc1ff1c53603cf16535d1194439c7e000000144511152280c6d444511a70516f844610ed0d011b52e0d10f72212664415c084ab5257 else 0x6cb5a718c8943626f90fd67f91b7445dc4f3a79e9e43a9a761c5449d43e5f8b3ea975a31e23224d047fd1421a745c6579a0aa510226fdc2c57c1b1562fd0616b9dc914449113693c2fb707cc6a4cfdc783a7c999364cfcc36499a20495c718c885bd3a7112271c195a4aacea07170c97) else (if page < 3 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3226caa3228c8a3228c8a3228c8a3228c8a3228c8a322439de8e8c8849a70edc4c7a723222ea50f02e723227138f303b384788c89c4d71e63224b7dc1d3b4da876ca63228c89b2c444199b441e322 else (if page < 4 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322512a3228c8a3228c8a3228c89c318c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322))) else (if page < 8 then (if page < 6 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else (if page < 7 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322)) else (if page < 9 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else (if page < 10 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else (if page < 13 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322)) else (if page < 15 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else (if page < 16 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c880ad8c8a3228c88bc58c8a3228c8a32270ba3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322))) else (if page < 20 then (if page < 18 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else (if page < 19 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c888c68c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322)) else (if page < 21 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else (if page < 22 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x23228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4101880bc053880bc05a0118203101780b7101780b40532f094cbc23b2f08ccbc223780b405600b948467380dc05e027dc05e027003e102080840238408202100ce1010806402304042019008e1020808403b8404201d008c101080740238404201d00cc1010807403308074032011c2041010807e0808403e0118202100f80660808403e01d8f84763e1198e84663a111ec03e01b005db01d80740376c03e01d00df601f00e806fe01d00d802e32111c20590108066c8084032017ae01f00b801f700f805c00f5c06e01900bee01900b801f700f806402ff00c805c00f04062021008e20110078026780bc01e0079e02f007802e780bc02200f9e01f008803ef008803c00f3c02200f005de011007802e680b403a00d9a02d00880366807402200db403a011006da01d006802e6804401a00bb402200d005c9014806401324052011004c900c804401348064022009,0xa7b0a4d0a2009f209c509af09990983096d0940092a08fc08cf08a108730845081707e907bb078d075f0731070406d606a8067a064c06360620060a05f405c70599056b053e051204fc04ce04a004720445041703ea03bd039103630336030802da02ac027e0251022301f601c8019a016c013f011200e400b70089005b002d0000) else (0x29e111a703380dc05e028013c09400ea703380dc05e028013c08c00ecf037813c01f9e05f027803f3c0de051027e7817c0a204fba04d02581175816c09e04bb204902381173813c092047ae04f024811f140ca045002e281940aa045c5026811400b8a055026811714092045002e28194092045c502a812408b4109dd0426f41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f0070030010608204082031c102080c40438204101c80c604082039018c101c80c40438204101e80c6080f4062021c1040810407f8204101f80c6040fe04101fff02080fc05ffc08203f01bcec23f3a05d00f807803b01900a80353708fcd816c07601f00e006e0320134d816c07601f00e006e03200b4081c4082031e20410188047880c4052011e204101880a6080c4052011e203101680478810406202d820310168047101680a40230406202d014f101880bc023c4082031017c101880bc023880bc052011,0xc8e0c780c140bb00b810b520b230af40ac60a980a6a0a3c0a0e09df09b009810952092308f408c508af08990883086d08570841082b081507ff079b073706d3066f060b05dc05ad057e054f052104f204c4049504660437040903db03c50361034b02e702830254022601f801ca019c016e0140011200e500b70089005b002d0000)) else (if page < 3 then (0xfe07d03d80eff81f40f605bfe07d03d81aef2161bc8506f213bfe07702b80dff81dc0ce037fe077033815fc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee2161b88506e2119fe06f02780bff81bc0ce04ffe071037813f881bc0ce04ffa06d02680b7e81c40da04dda06b02680b7c81c40d2049d206702480a7c81a40ce049e20690338126c214fb08506c212fb0847ec211db08466c2111fe05f027807ef815c09e01ffe05f02b813ff817c0b604ffe06102f807f0817c09e01ffe06102f813f0817c0ae04fc205f02d813fe81840ba01dc205d0268077e81840ba04dc205d02d8077081740b604df20590248067c81840b2019c20590248067c81840b2049c205902b806708144092011c20510268047881840a204de205102780470814409e011e2061028813f8814409e049c205102781268813c09a011e205102781370814409e04d,0xa480a1a09ec09be09a80992097c094e092008f208c408960868083a0824080e07f807ca079c076e0740071206e406b60688065a062c05fe05e805d205bc05a60590057a05640536050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 4 then (0x608284132091e10508274133820a104e82668413a099048f0830414209fe1050827c123820a104f82478414209f04ce0828413e099a104f8264123c20a104f82770414209f04ed0827c13a091a104f8274133be0bf04f823f7c17e0a104fdf828413e08fe106c8284133b20a104c82274412208d044d0824411a089df067827c11f9e0af04f823f3c15e091047e7827c12208faf04f824411fda0cd05682368413a091046e682b412208dcd04e824411b5a09d0488236c4152091044d08264122089c90548264113920a9048822724132091044d48264122089810388184083020790308106040fa061020c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20618103f81f40830207f03e8186fe17dbf85e6fe171bf8586fe141bf84eefe137bf84b6fe129bf847efe11dbf8467f81ec0ee06fbe8586fa141fe07b03580eff81ec0d605b,0xa5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be01a80192017c01660150013a0124010e00f800e200cc00b600880072005c002e0000) else (0xc105f82c4083820bf05c81070417e0bd020ff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb04fff82fc1760afbf05d82bc13ffe0bf05d82defc1760b704fdf82ec16e0afff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82def81780bb05902a813403afa05f02f01760b204d00ebe81780bb05902a813403afb05f82ec157f60bf05e82eefc17a0bb055ff83dc17e0b7f605c02dc1640a604b00dbdc17e0b7053fb82fc1720b7f106082c4123e20b10548247c41820b1054e082c4152091f106082c415b820b10568247c41620ad054e082c415a0a9f106082c415f820b105782a7bc17e0af053df82bc14e08fbf05782ac11f7e0af055829fb415a0ab046f682f415a0abbd05682ac11bda0ad0558296fc1760af055f582ec15a0abeb05782b4157760af05682afc41d20b1054f482a414a089e905882a414bd20a90538227a41520a7052d4829c14a089bf05b82bc14fce0b7057829f9c16e0a9053f382bc1520a7,0xc5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a570a2809f909ca099b096c093d090e08df08b00881085207fc07a60750072106f206c30694063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x101070837c143c20df06c8286020e106f8367fc1be0cf04ff0837c19e09fff070837c19ffa0dd0668277f41c20dd066c041f20e106cfc8364192099f90708364193e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066f8834419e091e1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193a20cf0668247c41a20cf066f0834419e0cdee06f034019e0ca063023bb81bc0d0067832818c04eee068033c1940c6047013bb81bc0d0067831811c04eef067823c09fbe0cf047813fbc1be0cf027e7831c11e04fcf065823c09fa20cf047813f7c1a20cf027f883b41a20cded066831411bba0cd0628237b41ba0cd062e8833418a08ddd068833418b9a0cb0628237b419a0cb062ee83341960c5eb0678334197e20e90688327a41920c5044ec832418a089e906c832418ba20c90628227a41a20c9062ec83441920c5c90638314113d20c906383179c19e0c9063c001820be05e02e01600a080030417c0bc05c02c0081010608284083820b10508107041720b1020c041820bf020e082fc142041,0xcb10c810c520c220bf30bc40b950b660b370b070ad80aa90a7a0a4b0a1c09ed09be098f09600931090208d308a408750846081707e80792073c06e6069006610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b014400ed00bd008e005f002f0000) else (if page < 7 then (0x13a01d9900cc9804e440231e00f8d006c48026020f90708306020f90788306020f90788386020fd0708306020fd0788386020fd07c8306020fd07c8386020fd07c83c6020ff0788386020ff07c8306020ff07c8386020ff07c83c6020ff07e8386020ff07e83c7fc1ee0df05fff83ec1be0bfff07d83dc17f0107f837c17f0107f83dc17f0107f83ec17ffa0fb0768377f41f60f506efe83ec1ea0edfd07d83ac177fe0fd07d83ae020f907a8367e41ee0e906cc041f20f706cfc83dc1ea0d9f907b83d41d30107c83dc1ebf20f707382de020f107683a7bc1ce0cf057f883bc19e0afff07883bc19fe20ef073833e020fd07883b7f41da0cd056f883b419a0adfd07883b415bfa0f10768337b41d60cd056fe83b41d60cdf107683ac15be20ed0758337f41e20ed075c041f20f1074fc83a41920a9f10748324153f20f107482a7e41e20e9064f4839c1920a9f9074839c153f20e90738327c41d20e7054f883a41ce0c9,0xb210b0c0af70ae20acd0ab80aa30a8e0a5e0a2e09fe09ce099e096e093e090e08de08ae087e084e081e07ee07bf079007610731070106d106a206730644061505e605b605870557052804f904c9049a046a043b040c03dd03ae037e034f032002f102c2029302640235020601d701a701780149011a00eb00bc008d005e002f0000) else (0x3801380930300073381380930270073301380930260072d813809301b0072b81380930170072b01380930160073f813009303f0063f013009303e0063e013009303c0063c01300930380063301300930260063201300930240062e813009301d0062b81300930170062b013009301600626012602300c7f024c12007e0087e024c12007c0087c024c1200780084982400e6010f004982400e0010e004982400c0010ce049824009c010cc0498240098010c80498240090010ae049824005c010ac049824005801093048008c0213809304800700213009304800600219e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee8177640b3a2051cd026e48126fc07f7a03db901cd880c6bc05f5602ba9014d3809e9404b42021,0x9e209a6096a092e08f208b6087a083e080207c6078a074e071206d6069a065e062f05f305b7057b054c051004d40498045c042003e403a80379033d030102b802a2028c02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))) else (if page < 9 then (0x78024c0e6070fe070024c0fc060fc070024c0f8060f8070024c0f0060e004981cc0c1e00e004981c00c1e00ce04981c009dc00ce049818009df00cc04981e0099c00cc0498180099fc0c804981f8091f80c804981f0091f00c804981e0091900930398123c01900930380123801900930300123301900930260123f817409303f00ebf017409303e00eae812607301d7002e812606001d6702e812604e01d6602e812604c01d6402e812604801d7f02d812607e01b7e02d812607c01b7c02d812607801b7802d812607001b7002d812606001b6702d812604e01b6602d812604c01b6402d812604801b7f02b812607e0177e02b812607c0177c02b812607801757024c0e602ef0057024c0e002ee0057024c0c002ecc057024c09802ec8057024c09002eb6057024c06c02efe056024c0fc02cfc056024c0f802cf8056024c0f002cac04981cc059e00ac04981c0059c00ac04981800599c0ac0498138059980ac0498130059900ac0498120059740ac04980e80596c0ac04980d80595c0ac04980b8059fc09303f008fc0126070011f0024c0c0023ba04980e80476c09301b008eb812602e011d6024c058023f004f024c0e001eae04f024c05c01ef804e024c0f001cf004e024c0e001c,0xe570e280dec0db00d740d450d090ccd0c910c550c190bdd0ba10b650b360afa0abe0a820a460a0a09db099f0963092708eb08af0873083707fb07bf07830747070b06cf06930657062805ec05b00574053804fc04c004840448041903dd03a10365032902ed02b102750239020a01db01ac017d014e011f00f000b40078003c0000) else (if page < 10 then (0x17a0a5f505cdc8296f4173ca0a9052d682a414b660939b049cb824e541274609393045c9821e4c10be40ea065fa07903af7039fb03580afb819c04fdc0d2067ea065022fb02d806ed812c0377c0b601bf605d02ddf02e816fb815c02f5c08e017b205700bf702c815ef81640af740aa045fa03d00efa02d00efd02080f6080f403b0407a02d8203d01df202900cf902080e6080e403304072029e406e0198203901bf5012f501efa015ea039e402be80e7a80cfb01b80ced01480972015002f4032015ac03600bac01a00b8a00d002f40396ff03e012607e03c7e03e012607c03c7f024c0fc073fc078024c0f8070f8078024c0f0070,0x7ad07980783076e075907370715070006eb06d606c106ac06970682066d064c062b061705f605d505b40593057205510530050f04ee04cd04ac048b046a04490428040703e703c603a50384036303430322030102e002c0029f028b027702640250023d022a021601f601d601b70198017801580137011f00e300a70078003c0000) else (0x8003841820be05e02e015e091c8054024c120089aa8093c80540260126089ff067828013e09304750017e0b10400104070020be050027c12608ed805c0280132093f507402c01520a6e28334193e40ef072033c15e0a2b002000c205e02e01400416003081780b80580280082c007903881840bc05802800837817c0a004f826812d520a004c8258128091e28134093fa0f907af5832c157f60eb055f783ac157da0eb055f683ac197ce0c7053fb839c14fde0e7053fb83bc1cfd20e7053fb83a41cfca0c5052fa839418bda0e5062f4839418be40ea0730390145d60e7eb072f38397cc127b6093d7049ea824f901a80cc0640314109fa0bd056de82b413bfa0c105ee082f413b820bd056fe82f41777a0bb04ede82ec15b820bd05dfc82e4133f20b9054dc82a4133f20c105ce082e4133820b9054fc82e416f720b704cdc82dc153820b905bfa02f01700b20520253d414bea0bd,0xaac0a480a0c09f409b8096f091808dc08a00864084107f807a1074a06e6069d06540631060f05ed05cb05a9058705650543052104ff04dd04bb0499047704550433041103d503c003ab03960381036c0357034202f902d702b502930271024f022d020b01e901c701a501830161013f011d00fb00d900b700950073002a00150000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x1ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff7e04001fc0f407602780fa000c105682a41400408e011407802000e806800b4004001c408203e01e00e00400118003841820be05e02c0133dc0bb05802bc14c08ee606b032018e0868083f01f00df067830013f0007e03841bc0da06c03501a00cc8003e41ec0e506282e3fc1e40ef072033c1450007c83d81e40ea06c02a41450006102f01600a003e010007c03400eff07903c41de0e405177033c17c0af0548298123f80ed0738330159ca0c505e02e0127dc0be05802bc14c08efc0700374198093f806402e01320930447382f81700b704980dbf81dc0e0068033c1940c6049813b8a0fc072824c0f95809e04c024c06e02c00bcf02701300930208087f81f00f004982040830007c83d01ce0e106482e3f01da0bc05d82a812603af90708304132093ff07883bc1c8093fc07c03d41c8093dc05e028013a093e405602a014a093e505d82a0126081e2839419bc507283278a0fe066032012607ee283f01980c804981f3a815c0ac055824ff81f80f80498204083500930147f833c15e09f049d0018008002080f8060020dc05e0274126091fd070827c13a093a0030010004101e00e005e020cf05d82dc14009f0498247fc1bc0c104f8264127fe0e1060827c127b00c10500264127bc0a004f824c11d0007c83c41b00d006482e0160093c505602a014a093,0x10511039102110090ff10fd90fc10fa90f910f790f610f490ef20ea80e510de00d890d400d040cad0c3c0bf20ba90b450ac80a7f0a2909ed09b10968092c08e3089a082a07ed0797074e070506ae0658061c05e005a40568052c04f004cd04aa0460041603da0391036f033302dc02a00264020001aa0161012500e900ad003c0000) else (if page < 13 then (0x7203501980c505482441130007c03841b80d40680320140098f107682dc15e0a9dc05e027412608cce05f82dc15fda0eb05802bc14c08eee05f02c015e0aa0477202d015006e02200c805c0140048c018409203800c8050023a00cc050027012208e0450220109e20ec074034019e0af056ff03801be0da06b033bb81bc0cf066831811c04ea003000e204101f00f0070020fe07d03c813c09a03b01bff03e81e80f204f02680f8078037c9058028012208e0465e01d80dc03e01d00c8032c008003081780b80490228083b5840418207c03c7903a81c80b7054829ef808003e81d00d805c01e75638181a80cc064eac70303881bc0c804f9701b807c030017808f341780a004e824fab1c0c1c807f037819009fe40ed073033415a0a2e706382e01600a905275638183900de06402780bf801a00c005802781380910470230041e40f1077839019e0a2f907883b81d80d00587883b01ce0d006782c01534006002000fe04101e00dc041f80e006e83681a809cea06d033019608afe07c03dc1cc0d6c6c5f905b00db1b17e415c02ebf45d105600b32f18d417403aba45a9051008ae8169c144022e046ed07001836d1abc1ac0d402b01536c1b0c1ac056d60687067013ad415fc130018e58717073019b8b1bb41c8064e046d906d016b581a1c19804ced473f07903c00e4070afc08a043021001400600268832e8320091dac1f0078eae0f203971419c040e28338181c502701038a0c0027710075dac1f807c,0x110310ad103c10000fc40f950f4c0f030e940e3d0dcd0d770d2e0cd80c740c1f0bb00b670b120aae0a6f0a2609cf0990094408fa08be0865081c07d3077a06fd06b4066b061505b10568052c04f004be048c045a042803f603c403920346031402e202b0027e024c021a01e8019c0143011100ec00c700a40081005e003b00250000) else (0x4001fa0fa0760372bf03c419a0b0056828011c01200874107e024c0f95f812601d008803400d69c13c09300f5d82b014009d0498242b813c093048023f58824ebf024c03201100500263803b00f807403200ce80703d5e0e004981e40b4059d5e09302e815809a01dfe079030814006e01f00cf10126041d5e09303501980c9e20ea0748324127b80cd05d82b413a093c680ae0498240082031f907802e01260880380120031d041e009303874107c024c0f1fc09303f01a80cc064f906482dc132093048ff038017c0af050027c127f80e005e028013a093f107282dc15e0a9e0064024c0f205900cf802b012604101880bf8a0e504982400212c02680f006002d0150093c41d60bb05802b4149c505b80ded81200360087e83e41e20ee074033c19be40f1077839015e0a28003f81f40dc06c02f016c09a03e8003f41f40f40668314179f20e8070833c1920c604471417603bff07903bc1c80af0516402a013008904302130012608103c81067013009304801040435809c04c024c08202c010f141e00cc064024c0e1fc0c004982040f3fa0f1072034019e0b00498207f01980bc04e824c119c20b705402801320930487c03c01c00c00498206000f107703b01a00a9ae0498240082031016fe83e41760b8052024eec1580a8052824c103c5056024c0ca02ce2819409b4003c81c408203b00f8047a01bb40d40660326602b0126090046f883901a80d106783141092e03700f806e03001780a80536004001840b004f024808003f698130018,0x1177113a10c71095104910170fce0f920f7a0f2e0ee40ecc0e800e340ddf0dbc0d7d0d410cf80cac0c490c170be50b9c0b530afd0ab40a780a2f09e609a90952090908e608b70861081807a8075106fb06d8068f0646060a05c1056b052104e50482043903e3039a0350030702be02750238021501be017f014300ed008900250000))) else (if page < 15 then (0x1c00c00508278130090e0060028413c09c04c6702b813c08f045021ba01700b00548298111d00b805802a4148088f607703a01ce0c60537602c015a0aa0520233e81dc0ec0758328155d80dc068033419408c8003e41ec0f407402e2000f907b03d01b00b8f907b03d01d00d805c4001f20f607403601710007f83e81ec0ee06f7e83e81e80ec06e02f2000fd07d03d01d80bc8003f41f40f406e02f3e01c00d906b0350191c00d906b0350190098bc02000f20760340163801ba0da06a0330139f80dd06d035019809cde05f027c1340960476802c012208e0460223b81600af055029811d0007883b81d80e80584001e20ee07603a01a1e20ee07603a01a00b0fe06f83681ac0ce04f7f03801be0da06b027a000e106f03701b00a0e806c03401920c60446c02e013209604a0223401600a00488238111a00a00488238118088d0058028012208e0466802c01400910460222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8c804c024011208604270030014209e04e0242f814009f04d025811dbc0a004f826812c08eb805802a414c0a40447402e01600a90530293e01e00e90730390191f00e907303901900a8a804c02401120860427803801a20ce0660243801a20ce0660320121f80ed07503901980acec05e02c015a0a40467602f01600ad05502933015809c0468228109980ac0480234114084d805c0264126091fd0708274126091fd070830413a093e1067827c126091ea05d02b015608aec06082b415208c,0x120111b8116f112610dd1094104b10020fb90f700f260edc0e930e490dff0db60d6c0d220cd90c900c460bfd0bb40b6b0b220ad90a8f0a4509fc09b3096a092008d7088e084507fc07b3076a072006d6068c064205f805af0566051d04d4048b044203f903b00367031e02d5028c024301fa01b10168012c00f000b40078003c0000) else (if page < 16 then (0x8c012407002000c80580291c03e818408a02000e8017fc1fa0f107703401600ad8c01840ae03701000640291801b8080032014008801ef808003e81d00b603b00ed800fa061027813408201f9701b807c03001780980170007e83c41dc0e80678337e41e20e106482e01600938e01ec0b603c0100074029f80e0056828013a093046c001da0e106c033418a0a0d006483041520a0048823bfc19e0be04f826812c08e9701b807c030017809801d6004001840bc0580280082c008003081780b805802858010006102e01600a00209401a007003001480980492c03600f006002d01500925803c01800b40540240064b00d803c01800b404800c88014004001100700300111002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01800bc0540260075c010007103701b00d00508f00f804001f00d005801d2e03700f806002f015003a20050018008002200e0044400a0030010004401c00c8c016007002000c80500111801c008003201600a00233c1920b0050026412208e8e017007802000e8050019da0cd06282c01400910474001fa0f407582ec15b0007e83d01e20eb05df883241700ad0548222000fd07d03d01d80bb8003e41ec0f406482e38417009904b02501110007e83d01d80dc05dc001fa0f406e033415bc20be04f826812c08edc05e02741340940466e028013a09a04a02333815c090047822810dfc0c005f82d815c09ec005f82e816c0ae04f7f02fc1740b6057027bf81800bf05d02d815dfc0c005f82e816c09e8003841bc0dc0680282f014009d04d02501190107f03e01e00e00604041fc0fc07c03801810107f03f01e00e00604001fa0f40760370179fc0c005f82e815c09e,0x1474141d13c61370131912c2126b121411bd1166111010b91063100c0fb60f600f090eb20e5b0e040dad0d560cff0ca80c510bfa0ba30b4c0af50a9e0a4709f00999094208eb0894083d07e60790073906e30699064f060605bc0572052904df0495044c040303ba0371032802df0296024d020401ba0171012700dd009300490000) else (0x23c04f02080dc03e01a00cde010007903b01d009203888012406002000880380194103b01b80d0067023009ac007f03e818409e01d008df80fe07d03b017808203bbf01fc0ec071030813c07d00078839419e0c50584001f20f406c0324153f20f107703b01820a98003c41dc0e806802b7f012607c03501980c9f00e00548280132093ac0498240082031017fe033015a09d0498247f01f00f0060024c1030007883b81920a9048f602bc15a0a404e8247d81e20e7067832414d2c03600f006002d011dc02b41520a60488223b01780ad05482441199a0bc05682a81520918003c41dc0cd05682479c1700b00548290111e20cd056824411c088e106682f013a09a048e0827c13209604a02230415a09d0498247f419a09d0498246b414009d0498247b01760af05682a6e812604c02400eb8419a0ad04e824fc41ce0b705682a7f41f20e806c0307e41c20a004c824ff41c209d0498233c419a0ad0548277e41c209904982478419a09d0498247f81f00f706b02dbf81ee0e606b02dad815c0a8053821b9815c0a8053821b9816c0a8053821ae815c0ac055822ba81740ae055822b9816c0ae053821bf81f80fb06d02ebf81f80fb075036bf81f60ea06d02ebf01f60ea06d02ebf01f00f50720353000a004101f00f007003001000440180088003f81e80dc05e02080f80780380180082000f207603a01840bc05802800e00418008003081780b805002080f80600208003e81840bc050010007402800c8f01fc09e03e010007c034011b002000e206102f013404001db002000c205e02781240400199d02e80fe05b01f00ec06401da001fc0c204101e00dc060011,0x12ee1297124011e91192113b10e4108d10430ff90fb00f660f1d0ed40e8b0e420df90daf0d660d1d0cd30c8a0c410bf80bae0b650b1c0ad30a8a0a4e0a1209d6099a095e092208e608aa086e083207f607ba077e0742070606ca068e0652061605da059e0562052604ea04ae047203e8035e02e1026401f40190012c00c800640000)))) else (if page < 20 then (if page < 18 then (0x1e20e8067833415e0adb002000c205e02b81240400118003081780b8050018008002200e0064001f20e106f03701a00998f016c09e03e01d808003e00e88013c0600200088030011fa0e106f03601a00a0fd07c83a01c20d805c6ae0e281971a030015c0ac0360104076038012008357824c0fe05f02a013f7603681ac0d4d5e0e006a017c0a804f00feae0660132fc02b00597e0150028d840d402a6db06d016b2e02e80758d016c036c680ae01768606401236c83801b406002d65e06002e808003afe07e83e81f00f407003701800bc8e00f004001d00d0064019ac019c0ae02700bad813009302080e7e41e80c105682a4127c506402b812606a03300bafc08003f81d80bc04f01b80bfd81700ae053024c06c02ee820fe04981fb8a13a03d00f807803b01b806b8a0ae049815405dabc1c00930307f027812604100f7682b81580ab0456af04981fc0c205f02a6af04981fc0de064017fc83d01780ad054824e4c12004f00f803c00969c1900930245a7078024c0e1c20c90548264127c20c904c824c1237e0b4c0e1049804401a00be106c0304132093c90608280132093fd05d027412604901d7e83241800ba056824c12003a018c001e20ec068033c1600afff06f82b814009f0498242000f1077034019a0c1056c001f20f407382f816e093e2830416e0b2057829812d1803c818408201d00c80238419e0b004c824411c08c97013c07c03001780a804df40f2061024811403a019be02000fa06c02d81340777c04001f40f206c03580ee3804d01e008003a01a00a5e00fe079038812406e019,0x122511dc117810fb10a410400fe90fa00f570f320eb20e660e340ddb0db60d910d6c0d470d220cfd0cd80cb30c8e0c4f0c100ba00b490b0a0ace0a850a2e09ca0974094208de08a1086f083307f707ab075f071606cd069b0669062d05f10598055c052004d70467041003ba0363030c02b5025e020801b1015c010500ae00570000) else (if page < 19 then (0x4001f20f607a03801be0d405c02623803b016808003a019005fe83e41d00e106482e3c013c0980380184082021b802000e2068033818409e0308003e41e40f106782b4144091f907903c41c20cf05682881230006102f015c0a0037010006402940070030010006402c0140088038011e40e606682f015a0a90510247e41ce0b705802a41490007c83c81e20cd057828812374014409c00e63405702a006e027afc09000863406082c405c02cfe07e03e41800a2008f030bf03f81c808003f81f40c805e02b813c07dd0038a11e06401fc0e405e02a00dc04001f00e804801d9a0bc05802b41540a4f2073039019a0bb05802b41480a2ee05d82c015e0ad04f823b800fa071030812407002000e8064023f20f0050024c0e006000c702357824f58197438a04c0246ae0e2813009174014409800c5c010007d03881b809a030008fc83241600a90520267e41c209d04c825a5806c02680f006002d01200478419e0bb057827c13be40f003901c00b405602a00480140060025f810007f03e81b80b604f01f58010007f030815c0a002000cf3e376f602ec1600ad05502a7e41e20e106782bc1531c030813407802000e80500190006102f014009a03c010007402800cf907883b81d80e8070833e000c205e02c014007002000c80580298007f030813c09204101800640238007f030816c0a004d02080f8060020b002000fe06102d816004001dd5e0da06b03500fe06102f8153a01bb40fe06f032013f8419e0af050027c1279a0bb050027c13a094f1075837019e0cd04657e088022810c084027812406002d0100044009100278124060020008801e2005002780c0052020008801fb51c0fe41e40f107503a4145f20e705b82c815e09601b4780bc04f01f008003e016008df810007f039813c07de40f1072033c19a0bb05682a414528034012406002901300478183900e406a0330192c008003f81840ae0490100047e41e20ee06802dc15e0a9,0x164f15de1587153e14e81484142013bd134d12d1126e122511c1118f1150112b10ec10a310090f550f0c0e9c0e460dc90d730d4e0d0f0cdd0cab0c470bfe0bc20b5e0b150a8b0a2709c309ab0962091908b5083807e2076506f50678061405ae0562051904d0048703ed03960332031a02d1027b021701cd015d010600ba00560000) else (0xf106482b4152099d5e09302d01580a9920b80500264127f20e505e02a4127d00c105682a414d01078830412607cba00a204800435783c0126070ba00a204f007ae8028813801cb6049819406dc0c047bc0be04f824c1237808e03e010007903b01c80b405601e00e004402000e806802400a0030013f81f00f207883b81c80d006682c014408003f81e40e806e033817807c038bf04b81fc0cf05702000fe072032013c06e03001780b404c02200900123e0ce04001fc0e406e03201780a8050027813407c022009003b3c18008003f81e80a004f02080f807003001000440192e05701c80dc06401f00dc06002f016804801c004bf03f810007f03e81b80c805e02a00f806e0220094f026010006102f016009204501f00dc03e01a00cdf80fe07d03c81c80dc06603201780a803e011004bf018008003f81f40f406e02f017008203e0186002000fe076037017808203e01e00e006180080037010407c03c01c00c005e02a0075b02000fe076037017807c03801b80c802d0007903c41d00d406783141600a20426002000dc04101f00c005e026010003b0010006102f01700a004101f00f003340078030010007403401400880380196c05e02c00f806e026010007c03200ebf02000fe07d035817809e03ebf01fc0f2071037017807c037f207883b41700ad05482981451c02d813404001d00d00500236004001f40c205e02c008003b2e037010407c02f015004401d1e02f00f807602000f807401d100278124060029010004401d6004001fc0c205802781240410006102c013407801d00a0047f81d80e206102c013c07c020fa07403881840bc04d01e0083f41f20f1068033c18a0b0049c400a002d010004401c008f107703b01d00c90578246f008003e81e40ae03700cde010007f03c81d00d0037e283f01f20f007083341820b0051018009204101f00c0041ce0de068033c19408e0277e027012004101e80431a03fc1f20be05c024c06d2c03601140780300168017380dc06902f014009e04902280c00400110074f024811407003001680a404001d00c80478419a0b0050024411c088f9070837819a0c5058028012208ec004001840bc04f024810407c03c0100066c008003081780b004901000477014007c030017809804001100700222004f02480c005e02000c8046000e106082f01700b0057827ffc1fa0f907b0324171fa0f2076839815a0a2,0x1b581b1c1add1aa11a651a2919ec19ba19881956192418f518dd18a117ae16bc15d6150a145913b4130f126b11c6112f10a5101b0f910f130e960e190d9d0d200cbc0c580bf50b910b2d0ac90a650a01099d093a08d80876081307bc0766070f06b805f905a3055a050104aa0413038a033402c4023a01d6015a00f6009200490000))) else (if page < 21 then (0xe7e0fe07e03c81e0081020f3f07e03c010207f020f5638183981c80660324801b80a003e01b80bc05202000c804401d8008003c81a00b004101f00f00400190046002000c205e027812408203c0178067000fa06102f014009a04101f00e00414104001c40dc04902280c00400110075e02e00f807802000f807403400e0064001e40f107703901a00cd05802a414580080034010407c03c01800a404c024eac7030b803900fa07903881b80a0030ae037014007c03001780b4040011005c001fc0fa07602780ec04001f00e803a000fa06c03081780b605001d8082000fa07403081780b605001d8082000f206102f014009202901000670008203e018008003a019007801e000f207603701a00ce058023009af012407c03b01b808003e01d00cce013c09a04101b807c03a01a00ce001e40e8068030810407c03c00cdc01f00f006e01f00e806803200ebf02000fe07d030813c07602f9701b809e03e01b80bc052011b001fc0fa061028013c09a020fd07203841bc0cf0608264127f00f107683ac1780b8054024f081700b004f01f007c034011f2077839c1700b005582a41493605b0104076037013005afc07f03e81c40b604f01f4a006e03001480900320079601b006002d01200740232802480dc06002f0148092fc07f03e81b80bc04101df1426c07602080ec06e0168e013407602000e80640171c02e010407601f00e80663005802b80dc04001900a4780bc04101b807c03200e9601b008202f01680900195541fc0a204e01f8039fa0cd0500274134091be01f40f40710308137e41e20b005482901115541580a204f00b003d5541e00cc05101c0099e20cf05d82bc14c091b4c0f9064824c082039e505d028811408601d4600b003700f8074033920c506082741320969400dc05e02d0148023341780ad05502a4123fa0cd06082b41540918e017008201d00d0066f007f03e81e4092037e7e0fe07801f80e174813809000e0042e9027812001e0085d204c0240030010f907282c01520a6cd05d82bc15a0a9,0x173c16e31697164b15c1153714ba143d13bf134312c5124811c8114b10ce105e0fee0f7e0f0e0e9e0e2f0dbf0d4f0ce00c7c0c180bb40b510aee0a8c0a2909d2097b092408cd0876081f07c80771071a06c3066c061505c90580053604ed04a10455040c03c00377032d02e4029a0251020801be0174013500f600b70078003c0000) else (if page < 22 then (0x6683041740ae056829012208a8003e41d00d806082c015c0a90500106e802881380980498104043f00e00628304140099049f141820be05b82b8150093f807203341820ad054824c1239a0c105d02b815a0a9048822b8a0e106683201820ae05682a414009f0498244115d04c680c105e02b81520a004f824c12204101f80bf341820a004e824f8a0c105d82a813e093c680c105b02b81500a2050025011006e03401240820260076082e815c0ad052024411808aba00c1051028012808803c81840b3c80d406603141820b00548298148091e060f003901c357071400bc0c1e40f007201c00c9780b004101f007c03a01900b003a000f907a039c18e0b88c016009204100e80640238009002c013c09204101f00c0040019008803be41920c105482901230007c83d01d00bf05c02dc1600a90525f81fc08003f81f40dc06402f015006e02200f804a000f907b039c1c20c905c7e03e41e00c102080c0041c08d86093030817c03fabc1260730325d007e038018209300e00438017c0bc05782b412606001d6701b80bc059028013c092045018008002200e8003881b80a004d02080f80700300168082000e204f026810407c03801800bc05a020f207783901820b805b02b815a0ab054f403981820b805b02b815a0a9ec06082b41540a9c6810007f83e41e40cf06282e015c0a202080fff81f80f907803040820300106c832418a0b0050024411d6104001f40e8061026811407802000e8052000fe07d03a01b80bc04d01f00ee000f907b032418a0b805802a6fe08003881b80c205e0268114060020b002000c205e02a81140416004001840aa0500228083b81a00cf065031818208e020e3405b02b808203f9d02e80fe07d01f00f007603201563405b02b8150027940114070030014809800bee0e705f02c015e08e80030417c0b80568280123d60cd06082c015e0ad0524601980b604f02700b004c020808003200880030417c0b805682a41410007f03e41e80e106b03241700b6fe07e030417c0bb04980ebf8126071037819009f0007f83f01c20da06c035019e0cc064f102680f005a02901000640230007083781b00c90608246000f907a03c01b00c806282e0151a20cd062830415a0a9,0x195718f41876181d17c71770170d16aa1605155e152214d8141713b4134112c41292126d122111b211681111107a10310fb30f0e0eb70e610e150de30d8a0d270c900c060b7c0aff0a9c0a6009c60963090d0882081207ae073006d90682061f05e0056f053004d90490043903e3035803010290023a01f10173011100ba00490000) else (0x1ac0bf05d00e283901a80c506082e81440a004f827412c093042010407402900e65d0e283f41e20e4064830417409304881840b804101f00f00700300100067f41e20e4062830413e09d0498242e812603a00fe4830417409301d00600215f812602f00f803c009820a904c824c1238d0b4c10007f83e41e20ee072034018a09302080e75795f812605400f80740360170024001f20f107703901a00c5058024ff41f20f1072034018a0c105d02c0127fc0fb0778368175fa0f907883901a20c5060824e000fd07883b81c80d006282c01277e02000f107703901c20c5060824c082031bf03c417409304001fc0f8079033017807c03ae0617e0be05e01c807f03e81e40e406402f015008203e011004ba097401c20c1049810407b7005d024c10007903881b80a003a01875638198d01c80a904981fc0f20770326002000fe07903b01b80d005e02080f8041d58e066b032e87142e008003881900a004f01800a7141700a80500264126090c6812808003c41c80cf06283041740a8050024c12204001c00de000f1072033c18a0c1056824f81839010007f03901c40dc06402f014009e03e01800bc02200eed07582d81600af054023810d74093028813c07401180030417c0ad05481031a030415e0a904980dae812606501d4001e20e406783141820a9049eaf06783141820a904982040fe061afc093027807c01e004d6065d0e281840a204fafc09302800dc04001900a004401c00c0050013341820ba054824c10207103080eae812603a002eaf049817c0a804f00fe082f01580a004e824c1210007883b81c80cf06282c0152093eac70307201fc0fa079038817809e03e01e00de020e105f82e815209303f817808003e01d00df8419e0c1057827c1278d017c0af054824c06dfe0ee075838419e0cd06302bc123ac0cba1c502ac001c20dc06c03241400918003c41dc0ec06482c0123ce0c906082a4148091dc03e01e00dc05e02d01500a40198d02000e106082f01700a202780b002200f880140082030014806402200ca002000c204101f00e006001de283000a200ff405e02dc1640ad0548252000fd07d03b01c20cdfd06682f015a0a904882332018209f048823c098041,0x19291827173216c21693163d15f115b5150e149b142a13ad1371130e129d1210117810aa10510fd30f530ec90e220dcc0cfe0c9a0bcc0b690b200ad60a8a0a5b09f70984093808ec085207e207b30767071106a00606056e052504d90469043703e00389034002d1024401e0017c014c00f600ac00560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1467 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8885 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000001000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100010002204000005a048001000000000000000020400020010000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8886 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8886 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8886 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8886 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8886 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8886 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8886 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8886 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8886 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8886 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8886 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8886 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8886 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8886 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8886 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8886 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8886 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8886 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8886 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8886 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8886 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8886 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 59, refAt (1408+i.val)<8886 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1467) : refAt i<8886 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := seedPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := seedPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
        · have h := seedPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8886, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1467) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8886, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1467
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c1003cc13bc00f3052f003cc139c00f304e9003cc286c00f304e5003cc2dbc00f309ef003cc07a400f30aed003cc14b400f30a17003cc252400f30705003cc01e4070f09f301c3c01840c0d01458275805160de2014582ff805160bf601458316805160be2014582f68051613da0145830180516078201458277805160a5e014582738051609d20145850d8051609ca014585b78051613de014580f48051615da0145829680516142e014584a48051603aa0145812f8051611b201458255805161672014583e78051611ae0145846d805160bf2014582fe8051604ce0145822e805161162014581c980516006e01458470805160a1e0145822980516129e0145837580516028a0387830380e1e05060387813f80e1e166e038784f880e1e010a038780d680e1e070e03b9822b80ee616a603b9838380ee60e0a03b9806380ee608b603b984f980ee602c6094681c3c17e4070f05fd01c3c253c070f091301c3c1bc4070f0b1901c3c0f04070f03bf01c3c22cc070f0aa901c3c1f34070f09bf01c3c0ecc070f0aab030740516167201458378805160bfe014582fd805160c5a01458275805160be2014582f68051616de014584f78051613da014580f4805160f9e0145846b8051611b6014582fc805160bfa014580ea8051604ce0145822e8051611620145812f8051611b2014581c980516006e01458470805160a1e01458292805160b56014581ce805160a5e01458301805160782014582738051609d20145850d8051609ca01458576805160a5a014584a78051612260145858c8051611d60145803c805161172014583668051616620145859a805160772014582b4805160336014583e6805160766014580b5805160c1e0145832c805160aba0145818881db200f306f1003cc180c00f308db003cc2c6400f304eb003cc17fc00f305fb003cc18b400f305f1003cc17b400f30b6f003cc27bc00f309ed003cc07a400f301d5003cc099c00f3045d003cc17e400f305fd003cc23ac00f303bf003cc0f0400f303c3003cc097c00f308d9003cc0e4c00f30037003cc238400f30525003cc1c1400f30b21003cc179c164d00378275800de0de2003782ff800de0bf600378316800de0be2003782f6800de13da00378301800de078200378277800de0a5e00378273800de09d20037850d800de09ca003785b7800de13de003780f4800de15da00378296800de142e003784a4800de09da00378278800de0a4a003783c5800de06ea003782d5800de073a0037859c800de165600378207800de0c52003782f5800de11b6003782fc800de0bfa003784a7800de0a6a0037822c800de0c1a003781c3800de16ea00378305800de0c0e0037801b801e600f2014583e78051611ae014583228051603aa014581c98051604ce0145812f8051608ba0145846c80516153a014583f08051600e20145803b80516028a07f183f8823d608ae08f58382823d613e608f58000823d20fe306f103f8c2c640fe3060703f8c17e40fe305fd03f8c23ac0fe3060b03f8c12cc0fe3038703f8c17c40fe305ed03f8c0f040fe304eb03f8c2cc40fe309e103f8c15a40fe303bd03f8c06ac0fe30b4704f841f8609d207e1827381f8609ca07e183f081fc60fe20a4f80118184a0fb3049703ecc01dc0fb3014503ecc28540fb307d90527c159c149f03730527c0e9c149f039b03a04278613e609e1800f829e20fbb037703eec073c0fbb0a7904f94075609de01d58278807560e4e01d580ea8158a0f9f026303e7c247c0f9f05970367401e609d600798378801e60bfe007982fd801e60c5a007982f8801e60bda007985b7801e613de007980f4801e60f9e0079803c81f7611ae07dd813181f760b2e06ce803cc1bc400f305ff003cc17ec00f3062d003cc17c400f305ed003cc13ac00f30081003cc01e40fbb09f303eec211c083500378275800de0de2003782ff800de0bf600378316800de0be2003782f6800de0c06003781e0800de09de00378297800de09ce00378274800de143600378272800de16de003784f7800de03d200378576800de0a5a0037850b800de12920037846d800de0bf2003782fe800de006e07dd83e781f76117207dd803181f7613e607dd842381f76039e07dd847181f760ae607dd803c81f7604c608d683e7c17c40f9f05ed03e7c13ac0f9f070503e7c2c7c0f9f09f303e7c020411ad003781c3800de09d600378378800de0bfe003782fd800de0c5a003782f8800de0bda00378301800de078200378277800de0a5e00378273800de09d20037850d800de09ca003785b7800de13de003780f4800de15da00378296800de142e003784a4800de09da00378278800de0a4a003783c5800de06ea0037859c800de11b6003782fc800de0bfa003784a7800de0a6a0037822c800de0c1a0037801b81f3e13e607cf800081f3e167e07cf803181f3e08ae07cf82c481f3e05ee07cf858f81f3e08ba07cf839281f3e0ac607cf846b81f3e0c9607cf81bb81f3e072607cf812f81f3e0f9e07dd846c81f7600e20a4e801bc13ac006f06f1001bc17fc006f05fb001bc18b4006f05f1001bc17b4006f0603001bc0f04006f04ef001bc14bc006f04e7001bc13a4006f0a1b001bc1394006f0b6f001bc27bc006f01e9001bc2bb4006f052d001bc285c006f0949001bc1494006f05ab001bc0e74006f0b39001bc2cac006f08db001bc17e4006f05fd001bc253c006f0913001bc1164006f040f001bc0dec006f0847001bc073c006f02d7001bc1c14006f08e3001bc15cc006f0577001bc1614006f08b9001bc1b34006f025f001bc098c006f045d001bc0e7c006f003703eec2cc40fbb08d903eec2a740fbb08d703eec1f7413c301ab04f0c069c13c309f104f0c183c13c3023f04d441f760fba09e180cd82786028a09e085bac13ac16eb06f105bac17fc16eb05fb05bac18b416eb05f105bac17b416eb09ed05bac180c16eb03c105bac13bc16eb052f05bac139c16eb04e905bac286c16eb04e505bac2dbc16eb09ef05bac07a416e9) (ReplayFast.packedGroup 4 0x4ef003cc14bc00f304e7003cc13a400f30a1b003cc139400f30b6f003cc27bc00f301e9003cc2bb400f3052d003cc285c00f30949003cc149400f305ab003cc0e7400f30453003cc2ce400f305fd003cc253c00f306eb003cc14d400f30459003cc183400f304f3003cc13b400f303a1003cc019400f30b31003cc1b3400f3007900a2c27cc028b0b2700a2c2dc4028b04f500a2c27c4028b050500a2c1944028b009900a2c06d4028b055d00a2c1b54028b011d00a2c2d44028b016503ed401e60a4a007980f4801e6074200798366801e609d6007982f8801e60bda007981e0801e609de00798297801e609ca00798576801e60a5a0079850b801e61292007982d5801e6073a00798278801e6108e00798471801e600f20145813180516039a0726803cc12dc00f30065003cc12bc00f305f9003cc17f400f3094f003cc1bac00f308d7003cc2bbc00f3007b003cc2dcc00f309f1003cc06d41579006383788018e0bfe006382fd8018e0c5a006382f88018e006e006384708018e09d6006382f68018e13da006383018018e0782006382778018e0a5e006382738018e09d20063850d8018e09ca006385b78018e13de006380f48018e15da006382968018e142e006384a48018e11b6006382fc8018e0bfa006380a28018e00f20063845c8018e00c6038784f980e1e039e0387816b81f9200f30145003cc13ac00f306f1003cc17fc00f305fb003cc18b400f305f1003cc17b400f309ed003cc180c00f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x60b003cc1bc400f308db003cc17e400f30621003cc17fc00f305fb003cc18b400f305f1003cc00dc00f308e1003cc143c00f304eb003cc17b400f309ed003cc0f0400f3) (ReplayFast.packedGroup 0 0xf30603003cc018c00f3))))
def a0 : List (Nat × Nat) := [(27,0x1820ba04980e805201c), (49,0x19e0c105d024c07401c), (60,0x1820ba049818407401c), (234,0xcf05f028013e093), (999,0x19e0c1057828013e093), (1004,0x9783401920c603081780b805001c00dc06002f01680a404c020), (1006,0x5d0067828813e08f037014007c03701780a4040019), (1008,0xafc12e04981b809e03e01800bc04c004), (1264,0x2e8028812006e028013c07c03701780a4040019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x798548801e6064a00798282801e606e20814803bc148c00ef052f003bc180c00ef03c1003bc139c00ef04eb003bc13a400ef0a1b003bc139400ef052d003bc1bc400ef05ff003bc236c00ef0611003bc17ec00ef062d003bc17c400ef05ed003bc115c00ef0073003bc27cc00ef0037003bc016c00ef0b6f003bc27bc00ef01f7003bc2ce400ef05f9003bc17f400ef094f003bc14d400ef0459003bc183400ef03bf003bc13cc00ef04ed003bc15cc00ef0585003bc0e4c00ef025f003bc09f400ef0263003bc0e7c00ef02f7003bc235c00ef06db003bc188400ef0645003bc007c00ef0b3f003bc265400ef0075003bc1c0400ef04f5003bc0c9400ef0323003bc141400ef099f040a401d609da00758275801d60afa0075854e82ba200e704eb0039c1bc400e705ff0039c17ec00e7062d0039c17c400e705ed0039c2dbc00e709ef0039c07dc00e708db0039c139c00e704e90039c286c00e706030039c0f0400e704e50039c14bc00e707050039c182c00e700770039c08d400e70073003ac184400eb052d003ac157c00eb01c7003ac0b8400eb0b01039c401ce00ee0073811a801ce0a460073803c801ce0b320073801b801ce0c0600738275801ce0de2007382ff801ce0bf600738316801ce0be2007382f6801ce16de007384f7801ce0e0a00738305801ce09720073846d801ce0bf2007382fe801ce129e0073829a801ce08b200738306801ce0b120073822e801ce09ce00738274801ce14360073859c801ce0c4200738325801ce06f2007380fb801ce06fe00738595801ce122600738207801ce0c52007382f5801ce0782007381ca801ce113e007385b6801ce107e0073857d801ce092600738063801ce07260073812f801ce04c600738141801ce03c60073846c801ce153a0073846b801ce06ea0073803f801ce0fc20073803a801ce00e6019383d98064e073a019383738064e162e019381cd828c2018f05990063c12b4018f04ef0063c13c4018f07270063c0734018f08d70063c2bdc018f00a90063c01fc018f0a9d0063c1f84018f00d50063c031c032703bd00c9c06a40327028d00c9c144c0c1d0077803c801de0b320077801b801de0c0600778275801de0de2007782ff801de0bf600778316801de0be2007782f6801de16de007784f7801de0e0a00778305801de09720077846d801de0bf2007782fe801de129e0077829a801de08b200778306801de0b120077822e801de09ce00778274801de14360077859c801de0c4200778325801de06f2007780fb801de06fe00778595801de081e00778314801de0bd6007781e0801de09de007781bd801de09ca00778278801de11c600778044801de092e007780c9801de072a007782b6801de16da0077841f801de0e1e0077800a801de03c600778393801de06ee007780e6801de11ae0077857b801de01520077846c801de1622007784ed801de00de0077803b808c6147e061280f1c0b9c03c701f700f1c0a0c03c7027f00f1c1ce403c7073700f1c078c0463029d05424064e0b320193824b8064e0112019383788064e0bfe019383088064e0abe019385808064e0ae6019381c98064e04be019381318064e11b20193854e8064e11ae0193851d8064e00ee07e0803cc180c00f304eb003cc1bc400f305ff003cc17ec00f3062d003cc17c400f305ed003cc2dbc00f309ef003cc1c1400f3060b003cc07dc00f30037003cc0dfc00f308db003cc139c00f304e9003cc286c00f303c1003cc13bc00f304ed003cc139400f3052f003cc143c00f30561003cc08e400f3007900c9c149c0327036b00c9c0a340327098500c9c097c0327015700c9c018c0327061100c9c14b40327055f00c9c0b84032702f100c9c2c040327067d00c9c1ec40327055d03c14055e0472015782748055e09ce015782728055e0a5e0157827a8055e15e6015782968055e15c6015785898207a00f30037003cc180c00f304eb003cc1bc400f305ff003cc17ec00f3062d003cc17c400f305ed003cc2dbc00f309ef003cc1c1400f3060b003cc12e400f308db003cc17e400f305fd003cc253c00f30535003cc116400f3060d003cc162400f3045d003cc139c00f304e9003cc286c00f30b39003cc188400f3064b003cc0dfc00f3040f003cc116c00f3007900abc148c02af04f500abc143c02af070500abc182c02af01f700abc0f0402af04f300abc13a402af04ed00abc139402af052f00abc051402af050500abc14b402af081500abc2bc402af037100abc098c0afd00798382801e60c16007980d2801e609d6007982f8801e60bda00798277801e609da007980fb801e60ac2007984a4801e6095e0079857d801e6047200798378801e61632007982fc801e60bfa00798310801e611d6007982c4801e60bfe007981bd801e611c600798031801e60c22007982af801e61602007982b9801e607260079812f801e604c60079846c801e611ae007984ec801e600f6007980cc8031a00c704e90031c139400c7056d0031c0b9c00c701bb0031c1c3c0e6d00378275800de0de2003782ff800de0bf600378316800de0be2003782f6800de16de003784f7800de16720037846d800de0bf2003782fe800de129e00378375800de0a6a0037822c800de0c1a00378301800de163200378273800de09d20037850d800de078200378276800de09ca00378297800de09e2003784f6800de0a4a003780f4800de15da003782d5800de0f1600378296800de08a6003781ce800de06ea0037801b8018e11c200638031801e60c4200798305801e600f20157822b8055e0e0e015782c48055e16a60157822d8055e08ba015780d28055e0c96015784758055e028a015784718055e164e015780ab8064e04720193833f8064e05ce0193839e8064e039a0193846b8064e15de0193835b8064e13fa019384ae8064e0326023180d0808c6145a0231825381952028b050f00a2c13cc028b04ed00a2c14bc028b023100a2c13d4028b050500a2c2054028b037100a2c0bac028b031100a2c261415f9) (ReplayFast.packedGroup 3 0xc784f88031e14fe00c785388178a00f30377003cc14bc00f30603003cc0f0400f304e7003cc13ac00f304e9003cc286c00f304e5003cc14b400f306f1003cc17fc00f308db003cc184400f305fb003cc18b400f305f1003cc17b400f30073003cc27cc00f30037003cc016c00f30b6f003cc27bc00f30589003cc117400f301f7003cc2ce400f305f9003cc17f400f3094f003cc14d400f30459003cc183400f30b19003cc0efc00f304ef003cc13b400f30621003cc1e6400f3064b003cc23ac00f30b3f003cc098c00f300790063c1664018f057d0063c024c018f09b30063c2124018f0ac10063c00e4018f0ad704a4401e60a4600798279801e609da00798297801e60a1e00798380801e609ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7785b7801de13de007782c4801de08ba007780fb801de1672007782fc801de0bfa007781df801de0a6600778298801de11d20077849b801de0a6a0077803b801e606ee0079803c8031e059a00c783e78031e03aa00c7817b8031e11ae00c7836d8031e072600c7812f8031e050600c783c68031e116200c7846c8031e168a00c781788031e0952) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x778272801de0a5a00778378801de0bfe0077846d801de0c22007782fd801de0c5a007782f8801de0bda0077822b801de00e6007784f9801de006e0077802d801de0972) (ReplayFast.packedGroup 0 0x1de0a5e00778301801de078200778273801de09d600778274801de1436))))))
def a1 : List (Nat × Nat) := [(27,0xc105d024c07401c), (49,0x38a0e106482c01580a90500270126091), (57,0x1c20c105d024c12203a), (58,0xc680c806082d815c0a8050024c12006e034012408200e), (59,0x1900c105d02c015a093046018008203a), (162,0x7e03901c20c906082f015a0a9050027c126041), (171,0x1c80c506082e816c0ae05682a4126091), (241,0xe106483141820bf04f8244118041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f3002ac00dc00ab0493002ac016400ab03c1002ac182c00ab0607002ac2cfc00ab09e1002ac238400ab0b35002ac25c400ab09fd002ac048c00ab0569002ac050400ab013f002ac066c00ab066f002ac1f2c00ab083f002ac135413750017801b8005e0de2001782ff8005e0bf6001783168005e0be2001782f68005e09d60017822b8005e00e6001784f98005e002e005584a48015600aa0074800bc1bc4002f05ff000bc17ec002f062d000bc13ac002f05f1000bc17b4002f0b6f000bc27bc002f0457000bc07dc002f0603000bc005c00ef060b003bc075400ef025f003bc236400ef0393003bc236c00ef0b19003bc162400ef045d003bc17e400ef05fd003bc181c00ef08eb003bc0bdc00ef0073003bc00dc00ef094f003bc1bac00ef0535003bc116400ef060d003bc139c00ef04e9003bc286c00ef03c1003bc144400ef05b1003bc2d2400ef0a4b003bc1b5400ef0b21003bc116c00ef0b37003bc12fc00ef0b2304f8401d60de2007582ff801d60bf600758316801d609d6007582f8801d60bda007585b7801d613de0075822b801d603ee00758301801d6002e00758305801d603aa0075812f801d611b200758039801d613e600758303801d60f9e0075846b801d6003e00758277801d609e20075817b801d60e4a007581c9801d6167e0075846d801d61632007582c4801d608ba007582fc801d60bfa00758475801d6129e0075829a801d608b200758306801d609ce00758274801d614360075859c801d60c960075801b801d6165600758207801d60c52007582f5801d60926007583ee801d611c200758590801d60bce00758471801d6001e0075803e801d614ce0b2e800bc13ac002f06f1000bc17fc002f05fb000bc18b4002f05f1000bc17b4002f0457000bc01cc002f09f3000bc2dbc002f09ef000bc07dc002f0037000bc236c002f05f9000bc17f4002f0603000bc0f04002f04ef000bc13a4002f04e7000bc13c4002f04b9000bc016c002f0075000bc09fc002f0285000bc1c9c002f01d5000bc1e64002f038b000bc08b4002f022f000bc2584002f0599000bc2d24002f09f1000bc005c00ef0949003bc2a1c107d00758275801d60de2007582ff801d60bf600758316801d60be2007582f6801d608ae00758039801d613e60075801b801d600b60075825c801d616de007584f7801d60b120075822e801d603ee0075859c801d611b6007582fc801d60bfa007584a7801d60a6a0075822c801d60c1a00758273801d609d20075850d801d60c06007581df801d609de00758278801d600ea007781ca801de113e0077841f801de129200778008801de09260077803b803a60e4e00e982b1803a603aa00e981bb803a6073e00e98310803a60c9600e9859f803a6018e00e983dd803a60fa200e98049803a6013200e98046803a606e600e98470803a613e200e9820d803a60a1e07aa8063c0114018f00ff0063c1ecc018f00f1007e401de09d600778378801de0bfe007782fd801de0c5a007782f8801de0bda007785b7801de13de007780fb801de113e007784a4801de095e0077801b801de092600778039801de13e6007781ca801de107e00778008801de00b60077825c801de0b120077822e801de16720077846d801de0bf2007782fe801de0c06007781e0801de0a6a00778272801de0a5e007781c9801de04be00778131801de05060077846c801de11ae0077836d801de11620077803b8031e08aa00c7817b8031e05a600c7839a8031e0f1a00c7814d8031e05d600c781ce8031e139600c783d98031e13e200c782db8031e019a05e2803bc124c00ef005b003bc12e400ef0b2b003bc103c00ef04eb003bc1bc400ef05ff003bc17ec00ef062d003bc17c400ef05ed003bc18a400ef05eb003bc2cfc00ef001f003bc1eec00ef09c5003bc2cbc00ef0071003bc1244136d00758275801d60de2007582ff801d60bf600758316801d60be2007582f6801d608ae00758039801d613e60075801b801d600b6007585b7801d613de007582c4801d608ba007580fb801d616720075846d801d60bf2007582fe801d609ce00758274801d6143600758301801d60782007581df801d609ca00758297801d60c2200758296801d6002e0075820d801d60a460075803b801d606ea007580e5801d6056200758156801d6018e007581c9801d604be0075813e801d604c600758141801d611ae0075836d801d60f1a00758458801d6073e0075817b801d60c420075859f801d6161e007584ca801d60f760075803a803a600e200e9855b803a6071209b68063c005c018f041b0063c148c018f04eb0063c1bc4018f05ff0063c17ec018f062d0063c17c4018f05ed0063c01cc018f09f30063c00dc018f005b0063c2dbc018f09ef0063c1624018f045d0063c07dc018f0b390063c236c018f05f90063c17f4018f094f0063c14d4018f04590063c1834018f04e70063c13a4018f0a1b0063c180c018f03bf0063c13bc018f04f10063c1c9c018f05630063c0754018f03770063c0e7c018f06210063c192c018f0b3f0063c006c018f09490063c000c018f07d10063c00e4018f00ff0063c2b5c018f00ed007d4006e1142001b817d81782002f04eb000bc1bc4002f05ff000bc17ec002f062d000bc17c4002f05ed000bc01cc002f09f3000bc00dc002f005b000bc2dbc002f09ef000bc1624002f045d000bc07dc002f0b39000bc2cac002f040f000bc18a4002f05eb000bc236c002f05f9000bc17f4002f094f000bc14d4002f0459000bc1834002f0603000bc2c64002f04e7000bc13a4002f0a1b000bc13bc002f04f1000bc003c002f008d000bc005c00370727000dc158c003701d5000dc0ddc0037039f000dc18840037087b000dc192c00370b3f000dc03fc003700fd000dc03ec003700e9000dc03ac003709fd000dc03bc1209001782748005e09ce001781bd8005e09ca001781c98005e04be001781318005e11b20017846b8005e11620017803c8005e002e001b800d8184a00f3087b003cc01c413b5) (ReplayFast.packedGroup 3 0x5582fd801560c5a005582f8801560bda005584f980156006e0055824980156002e0055802c8015616de005584f78015616720055846d801560bf2005582fe801560c060055858c801560726005581338015604be005581318015608ba0055846c8015611ae00558459801560956005584588015600aa0073825c801ce0db6007380d7801ce100200738408801ce019a00738065801ce0fd6007383fc827f200ab0b39002ac13ac00ab06f1002ac17fc00ab05fb002ac18b400ab05f1002ac17b400ab0b6f002ac27bc00ab0267002ac117400ab08db002ac17e400ab05fd002ac098c00ab08d7002ac22c400ab025f002ac236400ab04ab002ac180c00ab0b19002ac005c00ab08b3002ac0e4c00ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x758207801d609d600758378801d60bfe007582fd801d60c5a007582f8801d60bda00758314801d60bd600758337801d60fee0075841f801d60df209308039c06bc00e708b30039c12bc00e704b90039c124c00e700590039c22c400e700830039c200400e708110039c033400e700cb0039c1fac00e707f904fe4015609d600558378801560bfe) (ReplayFast.packedGroup 0 0x758257801d6006e0075825c801d609260075800b801d600b2))))
def a2 : List (Nat × Nat) := [(11,0xc105d024c0c003a), (13,0x70837c1820be05e02c0132093), (42,0x30417e0ba0498240074019), (57,0x6af04981fc0c806102a010407c0370178074032011), (58,0x23811806082e812604101d00dc032011), (60,0x5701c80dc06402480f806e03001780b40400120088038018004), (99,0x2220ce03701780a004f026811407802000e805001c00c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x370022c124c008b00590022c253c008b06eb0022c139c008b04e90022c286c008b03c10022c12cc008b00010022c011400e7041b0039c01cc00fb09f1003ec2d1400fb09f5003ec0dbc00fb0877003ec1b5400fb013f003ec04740f7100738259801ce007200738275801ce0de2007382ff801ce0bf600738316801ce0be2007382f6801ce13e600738301801ce00da00738303801ce167e0073801b801ce09260073800b801ce00b20073859c801ce11b6007382fc801ce0bfa007384a7801ce0a6a0073822c801ce0c1a0073804b801ce1696007380b0801ce02ca00738337801ce100e083e8022c12cc008b00390022c180c008b006d0022c181c008b04eb0022c1bc4008b05ff0022c17ec008b062d0022c17c4008b05ed0022c27cc008b00370022c005c008b00590022c0efc008b04bd0022c022c008b09930022c01dc107d00398301800e600da00398305800e6002e0039846d800e60bf2003982fe800e6129e00398489800e60dd600398273800e609d600398274800e61436003981e0800e609e600398276800e6077a0039801c8011608ba004580d580116034e004580d180116166a004584f8801160c1e0045837d80116168a00458289801160a4e004582ae801160b520504801cc0ef4007304eb001cc1bc4007305ff001cc17ec0073062d001cc17c4007305ed001cc27cc00730603001cc01b400730607001cc2cfc0073060b001cc015400730037001cc124c00730017001cc016400730b6f001cc27bc007308db001cc17e4007305fd001cc139c007304e9001cc286c007303c1001cc13bc007304f1001cc1f8c00730377001cc00b400730b37001cc2cf4007309f1001cc238c00730091001cc2cb4007304bd001cc003c00730453001cc1eec007300450498400b611b6002d82fc800b60bfa002d84a7800b60c06002d8036800b60c0e002d859c800b609ce002d8275800b609d2002d850d800b60a6a002d822c800b60c1a002d8378800b60bfe002d82fd800b60c5a002d8305800b60be2002d82f6800b616de002d84f7800b60b2e002d846b800b60c8a002d802a800b609de002d8278800b60fc6002d81bb800b613e6002d859f800b6006e002d8249800b6002e002d802c800b61656002d8207800b60c52002d82f5800b61632002d8272800b60b32002d857b800b60102002d8259800b60002002d846c800b6153a002d83de800b612de002d8022800b60072002d8038800b6005e002d8016801ce0cde007383e2801ce13fa00738309801ce107e00738248826ea00db00170036c236c00db05f90036c17f400db094f0036c244c00db06eb0036c139c00db04eb0036c13a400db0a1b0036c180c00db03c10036c13cc00db04ed0036c01b400e7045d0039c01cc00fb03bd003ec06d400fb01b3003ec06c400fb09f1003ec183c00fb06fb003ec2d7400fb05af003ec144c00fb0527003ec157400fb0b5b003ec141400fb023b003ec08dc0b510073801b801ce09720073802a801ce09d600738378801ce0bfe007382fd801ce0c5a007382f8801ce0bda007384f9801ce09260073800b801ce00b2007385b7801ce13de0073846d801ce0bf2007382fe801ce0c060073858c801ce09de00738278801ce00060073841f801ce002200738089801ce135e0073803b801ce0986007381cf801ce13fa007383a9801ce025600738268801ce06ee0073822a801ce138a007380e981b6a000704af0001c13ac000706f10001c17fc000705fb0001c18b4000705f10001c17b4000709f30001c2dbc000709ef0001c236c000705f90001c17f4000706030001c2c64000704ef0001c13c4000701150001c000c00e7066f0039c046c00e700390039c04fc00e707db0039c262c00e704cd0039c0e7c00e709fd0039c1d4c00e7012d0039c0ddc00e704550039c1ef400e701d3036d401b6095e006d801b801b60972006d802a801b609d6006d8378801b60bfe006d82fd801b60c5a006d82f8801b60bda006d84f9801b60926006d800b801b61672006d846d801b60bf2006d82fe801b6129e006d829a801b608b2006d8306801b60c06006d858c801b609ce006d8274801b61436006d8279801b609de006d8459801b6035e006d8039801b6015a006d8054801b6014e006d846b801b611b2006d859d801b61122006d8283801b60b82006d82cc801b6070a006d853d801b600ee006d84a6801b60cde006d80a7801b600da0906803bc124c00ef0059003bc004400ef01130497401ce002e007380d7801ce09d600738378801ce0bfe007382fd801ce0c5a007382f8801ce0bda007384f9801ce00ee00738257801ce006e00738039801f600ea0b0a803bc12bc00ef0037003bc12e400ef0493003bc005c00ef0059003bc032c00ef066f003bc20fc00ef0011003bc0334126100758275801d60be2007582f6801d613e600758049801d60db60075859d8238200e700170039c06bc00e703bb0039c12bc00e700370039c12e400e700550039c13ac00e706f10039c17fc00e705fb0039c18b400e705f10039c17b400e709f30039c016400e703a10039c2dbc00e709ef0039c2ce400e708db0039c17e400e705fd0039c253c00e705350039c116400e7060d0039c180c00e70b190039c139c00e704e90039c286c00e703c10039c01cc00eb08d7003ac1b3c00eb0289003ac01dc00eb0047003ac032c00eb0075003ec2c2c00fb05e3003ec192c00fb008d003ec27c400fb0455003ec2d1408350077800b801de035e0077846d801de0bf2007782fe801de0de200778301801de163200778459801de095e0077801b801de097200778249801de00b200778207801de09d6007782ff801de0bf600778316801de0be2007782f6801de0c52007782f5801de0cde007783fb801de107e0077837c801de0226092e803ac005c00eb01af003ac236c00eb05f9003ac17f400eb06f1003ac180c00eb0b19003ac22cc00eb0037003ac12e400eb0493003ac016400eb0075003bc062c00ef07cd003bc1f2c00ef0173003bc1fac13f9) (ReplayFast.packedGroup 3 0x5f1003ec17b400fb09f3003ec01b400fb060b003ec181c00fb0b3f003ec00e400fb0b19003ec22cc00fb0045003ec238400fb0073003ec27c400fb0493003ec016400fb0b39003ec253c00fb0535003ec116400fb060d003ec047400fb0b4f003ec159400fb080f003ec04fc00fb04a5003ec19bc00fb0077041f401ce09260073802c801ce0bf2007382fe801ce129e00738375801ce0782007381df801ce0de20073859b801ce13ea007381b7801ce10160073836a801ce00220073844482532008b08db0022c17e4008b05fd0022c1bc4008b06030022c2c64008b00170022c22cc008b006d0022c181c008b060b0022c13ac008b05ff0022c17ec008b062d0022c17c4008b05ed0022c27cc008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x818036802060c160081830380206167e0081801c8020616320081845980206008a008184708020600e6008184f88020609260081802c802060742008184a980206101600818008820fa00fb08db003ec17e400fb05fd003ec180c00fb04e7003ec13ac00fb04e9003ec286c00fb0037003ec005c00fb06f1003ec17fc00fb05fb003ec18b400fb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8182fc802060bfa008183018020609ce008182758020609d20081850d80206006e0081800b802060de2008182ff802060bf600818316802060be2008182f68020613e6) (ReplayFast.packedGroup 0 0x20611b6))))))
def a3 : List (Nat × Nat) := [(1,0x5f02e8126090040018409204101d0080032014), (22,0x7f83041740a80498240074019), (28,0x3041740930480204074019), (34,0x6082e812609003f80e8052019), (54,0x3041740930480104074019), (57,0x197438a0f1072033c1820a904982000c205e0280074032011), (58,0x18d0182093048010406c031), (59,0x4001840bc04d01e0074032011), (62,0xc105d024c12007f03c80e8070019), (64,0xc105d024c12007f03e80e8070019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5582c58015605f2005583058015600da005580da8015603620055844b8015613e20055837d801560d5e005581178015616ba0b62801cc0e84007303c1001cc2be400730511001cc253c007306eb001cc13940073052f001cc06bc007301ab001cc068c0073060b001cc27c4007306fb001cc2cd400730687001cc2d840073023f05a4400b6002e002d801b800b609d6002d8378800b60bfe002d82fd800b60c5a002d82f8800b60bda002d85b7800b613de002d859c800b611b6002d82fc800b60bfa002d84a7800b61226002d8375800b60c06002d858c800b608b2002d8273800b609d2002d850d800b60782002d8016800e603e60039801c8015600aa008181c98020604ce0081812f8020604c60081822e8020611b20081846b802061162008180408021e0c16008783038021e039e008785988021e0b0a0087815b8021e00b2008780d58021e034e008780d18021e13e2008783078021e0df60087811f82d8200b30493002cc0164010f094f0043c25c4010f09fd0043c048c010f05690043c066c010f07cd0043c1f2c010f01710043c060412090081859c8020609d600818378802060bfe008182fd802060c5a008182f8802060bda008185b78020613de0081802a8020604ce0081822e8020611b6008182fc802060bfa008181318020611ae008184588020604be0081846c802060726008180168020600720081801b8020609260081800b8020600b200818301802061632008182738020609d20081850d80206078200818036802060102008784fe8021e0ff2008780b98021e031607cc8040c180c010303c10040c139c010304eb0040c13a401030a1b0040c236c010305f90040c17f4010300170040c00b40103006d0040c01540103027f0040c0a0c0103027d0040c00dc010304b90040c2ce4010306f10040c17fc010305fb0040c18b4010305f10040c17b401030b6f0040c27bc010302670040c1174010302630040c235c010308b10040c0e4c010300390040c124c010300590040c253c010309130040c0efc010301230040c01cc010305690040c24940103065b0040c0e640103039b0040c0474010304510040c20fc0103060f0040c160c0103080704f8401ce0282007380cd801ce0fd607ca8022c124c008b00590022c0e84008b05f90022c17f4008b06f10022c2c64008b05330022c14c4008b04ef0022c13c4008b06210022c19a4008b0b310022c1c94008b09710022c0ddc008b09fd0022c048c008b004502b440156005a0055801c8015609d600558378801560bfe005582fd801560c5a005582f8801560bda005585b78015613de005580f980156006e0055824980156002e0055802c8015616720055846d801560bf2005582fe80156129e0055829a8015608b200558306801560c060055858c8015609ce00558274801561436005581e08015609de00558278801560e4e005580ea8015606ee005580e6801560c42005583058015611ae0055859880156095e005583228015600aa007384fe801ce022e00738036801ce0fbe00738495801ce029200738264803ea00db094f0036c244c00db06eb0036c06d400db01b30036c06c400db09f10036c183c00db06fb0036c08fc00db0b5d05b04015611b6005582fc801560bfa005584a7801560de200558275801560bfe005582fd801560c5a005582f8801560bda005585b78015613de005580168015603e6005580ea801560c420055859c8015609ce005582748015614360055829a8015608b2005583068015609de00558278801560e4e005580e68015611ae00558322801560c060055830580156095e0055801b8015609720055800b801561662005581bb8015600720055802c801560dd60055809180156008a005582b4801560ace0055805780156017a005580da8015603620055808d8015613e20055837d8015616e604508022c0504008b01490022c283c008b04d3007e400e6002e00398275800e60de2003982ff800e60bf600398316800e60be2003982f6800e616de003984f7800e611b6003982fc800e60bfa00398301800e6163200398299800e60a6200398297800e6073e00398491800e613ce0039813381172005b00170016c236c005b05f90016c17f4005b06f10016c180c005b0b190016c01b4005b06070016c00b40073012d001cc04ac13f9002d8301800b600da002d8305800b600aa002d8277800b609e2002d8275800b60de2002d82ff800b60bf6002d8316800b60be2002d82f6800b616de002d84f7800b6008a002d822e800b60fc6002d81bb800b60b2e002d846b800b6005a0039801c801ce13e600738303801ce167e0073801b801ce002e0073802c801ce11b6007382fc801ce0bfa00738273801ce09d20073850d801ce00e6008184f880206010e0081803e80206107e0081800880206024e08fa803ec201400fb013d04c340116007200458275801160de2004582ff801160bf600458316801160be2004582f68011613e6004583018011600da0045830380116167e004583058011600aa0045801b80116002e0045802c8011616720045846d801160bf2004582fe80116129e0045829a8011608b200458306801161632004582738011609d20045850d80116116600458022801f611c2007d8287801f600e6007d84f8801f600fa0081824e8020609560081803b8020611b20081859d80206129a008182e08020611ae008184028020614f6008180438020602ca008180a5825da00fb06f1003ec17fc00fb05fb003ec18b400fb05f1003ec011400fb08e1003ec143c00fb08db003ec17e400fb05fd003ec180c00fb0b19003ec005c00fb08b3003ec00e400fb006d003ec015400fb04eb003ec17b400fb09f3003ec0df400fb03a1003ec00dc00fb094f003ec244c00fb06eb003ec14c400fb04f3003ec13b400fb052f003ec01f40103060f0040c0204011706fb0045c1964011705270045c157401170b3d0045c0a2c011705050045c238c0117020f0045c12f4011708390045c01dc0117075b0045c0e541299) (ReplayFast.packedGroup 3 0x89f002ac184400ab055f002ac161c00ab039b002ac13b400ab04ef002ac212400ab0373002ac0e8400ab03c1002ac2be400ab0511002ac17b400ab05f9002ac13c400ab04eb002ac162c00ab0267002ac0d7c00ab039f002ac0be400ab0727002ac188400ab060b002ac0ddc00ab0b31002ac017c00ab0b01002ac1f7c00ab09f3002ac2d2400ab013d002ac2a4400ab09a70471400e6002e003981d0800e60c06003981e0800e609d600398378800e60bfe003982fd800e60c5a003982f8800e60bda003985b7800e613de00398016800e607ce003980f7800e615f20039846d800e60bf2003982fe800e6129e00398375800e609ce00398274800e614360039829a800e6077a0039801c8015608ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d0040c262c0103019b0040c01b4010301d50040c1f3c010303930040c097c010308d70040c2364010308b10040c2764010307cb0040c1bec010306590040c0edc010305270040c15740d69006d8299801b60a62006d8277801b609d2006d8273801b609e2006d8334801b60ac6006d8392801b604c60798802ac1bc400ab05ff002ac07bc00ab) (ReplayFast.packedGroup 1 0x2ec22cc00bb03b5002ec0e8400bb094f002ec244c00bb06eb002ec17c400bb05ed002ec0dec00bb04eb002ec27cc00bb))))
def a4 : List (Nat × Nat) := [(22,0xc105d024c074019), (28,0xc105d024c10203a), (34,0x197438a0fe067028013e09304001b80c205e02080dc03a019), (42,0x1974bf01c507f830413e09904982000c201d), (44,0x357839012608003f81c80dc06403081780a805001f00dc03a019), (46,0x35798d01fc0f906683141820a004f824c12008003f81900c205802a012404401d), (54,0x7f038019c0c1050027c126090), (57,0x58410007f03701780b603e01e008003a014), (62,0x10006102f013c0920300178080032011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x535002ac116400ab060d002ac139c00ab04e9002ac286c00ab0b39002ac192c00ab0b19002ac23ac00ab0b6f002ac27bc00ab0609002ac075400ab0393002ac234400ab0099002ac2d4400ab0163002ac067400ab0595002ac1f3400ab09bf002ac018400ab0067002ac2d3c00ab08d9002ac0f9c00ab069d022b400b611b6002d82fc800b60bfa002d84a7800b60a6a002d822c800b60c1a002d8301800b6002e002d8302800b609ce002d8275800b609d2002d850d800b61672002d822e800b60c96002d8378800b61632002d8475800b60bfe002d82fd800b60c5a002d82f8800b60bda002d85b7800b613de002d8304800b603aa002d81c9800b611a2002d8207800b60c52002d81e0800b609ca002d8297800b6005a005582968015608a60055850e8015600aa005d82cc8017600ba0091820d80246010e009184f980246167e009184af802460126009180458024613e2009185a58024602c6009182ca8024600b6009180338024613da009182c88115a011705350045c13940117052f0045c13ac011706870045c19040117030b0045c0d8c10d5008783048021e03aa008781c98021e0c0a008782fc8021e0bfa008783788021e09d2008782728021e09d6008783828021e039e0087816b8021e1172008785988021e1086008784b38021e0cda0087825c8021e024e008780dc8021e138e0948802ec12dc00bb0089002ec125c00bb09d1002ec030c00bb00d3002ec066400bb06c3002ec1f2c00bb04dd002ec1b8400bb04d9002ec136c14d5005582078015609d600558378801560bfe005582fd801560c5a005582f8801560bda0055831480156002e00558468801560a5e00558301801560782005582738015609d20055850d8015609ca00558016801560a5a0055850e8015608a60055846d801560bf2005582fe80156129e0055829a8015608b200558306801560c0a0055859c8015608ba005583258015616de005584f7801560c12005580ea8015607260055828b8015613f6005584a48015600aa005d84f9801760e0a005d80e78017605ae005d80dd801761172005d839d801760e7a005d8336801761662005d8032801760386005d81c680176047a005d847180176157e09f0802ac13ac00ab06f1002ac17fc00ab05fb002ac18b400ab05f1002ac17b400ab052f002ac180c00ab03c1002ac139c00ab04e9002ac286c00ab04e5002ac00b400ab052d002ac145c00ab09fb002ac252400ab0311002ac114c00ab08db002ac2c6400ab0017002ac181400ab05f9002ac17f400ab045d002ac23ac00ab0b6f002ac27bc00ab0609002ac075400ab0393002ac234400ab04ed002ac13c400ab0379002ac2cfc00ab095f002ac018400ab0039002ac25ec00ab08e3002ac1a2400ab08b9002ac12dc00ab008d002ac203400ab0077002ac0e7400ab079b04f6400b608ba002d8275800b60de2002d82ff800b60bf6002d8316800b60be2002d82f6800b616de002d84f7800b60c06002d800b800b60c12002d80ea800b60726002d8468800b60c0a002d8595800b6081e002d8314800b60bd6002d846d800b609d2002d8273800b609ca002d81cb800b6129a002d80168015613e60055859f8015612be0055844e8015612ce0055802d80156006e005584708015600720055847180156011a0055848c8015601920594801cc15740073052b0457400de00b60037825c800de095a00378002800de01260037805f800de102600378064800de122e06f88016c180c005b06f10016c236c005b03970016c2534005b05f90016c17f4005b094f0016c14d4005b04590016c1834005b00170016c1814005b04e70016c13ac005b04e90016c286c005b0b390016c192c005b0b190016c23ac005b05ff0016c17ec005b062d0016c17c4005b05ed0016c2dbc005b09ef0016c1824005b01d50016c0e4c005b08d10016c13b4005b04f10016c073c005b02d10016c00b4006f09ed001bc1934006f0a29001bc0714006f0391001bc116c006f079b001bc1ce4006f073b001bc0e74006f038d001bc0704006f09d3001bc1664006f017d001bc05ec006f04ad001bc27f4006f06e1001bc05bc13a1002d846d800b60bf2002d82fe800b60c06002d800b800b60c12002d8275800b60de2002d82ff800b60bf6002d8316800b60be2002d82f6800b616de002d84f7800b60e0a002d845c800b61632002d8302800b611d6002d80ea800b60726002d8468800b609de002d8276800b60972002d802f800b6131a002d81f3800b60a32002d82b8800b60ac2002d81cd800b60b32002d84d8800b6095a002d80a380302002f04eb000bc1bc4002f05ff000bc17ec002f062d000bc17c4002f05ed000bc2dbc002f09ef000bc2ce4002f08db000bc17e4002f05fd000bc180c002f0b19000bc103c002f04e7000bc13a4002f0a1b000bc0f04002f0533000bc14c4002f04ef000bc1394002f052f000bc13c4002f0037000bc005c005b03a10016c00b4007303e7001cc07bc0073089f001cc2be400730587001cc18440073052d001cc0e6c0073055f001cc00e400ab0055002ec117400bb005d0043c021c0117060b0045c19a401170b0103924021e09de008782768021e09d6008783788021e0bfe008782fd8021e0c5a008782f88021e0bda008785b78021e13de008780168021e07ce008780f78021e0c06008781e08021e081e0087846d8021e1632008782fc8021e0bfa0087859c8021e006e0087800b8021e07420087857c8021e113e008783088021e0a5e008782738021e09d20087850d8021e09ca008782968021e0b0e008781cd8021e00720087802a8021e08ba0087802e8021e0ac2008782cc8021e1166008784248021e06e6008784a78021e1226008783758021e03aa008783e78021e039e008781688021e07260087812f8021e11ae0087846c8021e1162008780408021e03220087850a8021e08360087811a8021e038e07388040c0ed40103037b0040c2764010307cb0040c1bec010306590040c0edc010305270040c15740d69) (ReplayFast.packedGroup 3 0x5d80438017613e6005d859f8017600aa005d84f8801760d0e005d802e802461172009180338024614e60091837d802461136009182ca80246124e009180a3802460dd207de802ec14d400bb04eb002ec190400bb01d5002ec0e4c00bb05f1002ec17b400bb04ef002ec13c400bb02f7002ec247c00bb0725002ec1b6c00bb0791002ec0ddc00bb005d0048c0c3c012302330048c20ec012307490048c0c640a79005d82758017613e6005d82cc801760d3a005d84a4801760002005d8030801760f7a005d80648165200ab0603002ac005c00ab0605002ac13ac00ab06f1002ac17fc00ab05fb002ac18b400ab05f1002ac17b400ab09f3002ac2cfc00ab08db002ac17e400ab05fd002ac253c00ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d800b8017611a2005d846d801760bf2005d82fe80176129e005d837580176005a005d836a801760962005d8301801761632005d83028017608ba005d84758017609d6005d8316801760be2005d82f68017616de005d84f7801760c12005d80ea801760726005d82738017609d2005d850d801760782005d8272801760a5e005d82968017608a6) (ReplayFast.packedGroup 0 0x1760de2005d82ff801760bf6))))
def a5 : List (Nat × Nat) := [(11,0x6082e812603a), (22,0x3f81f20ba050024c10003a), (27,0x2bf0300126080028013c09204101f00a403a011), (28,0xfd07c82b4152093), (42,0xba050024c12008003f81e40e203a), (46,0x7f03301740ad050024c10003a), (64,0xed67410bf03f81f20cd062830412608003f81b80c805e02a00f806e022), (69,0xfd07c83c41c80cf064831415a093)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x377001bc074c006f08d7001bc1b6c006f058f001bc03240025002d8378800b60bfe002d82fd800b6002e002d8468800b609d6002d8316800b60be2002d82f6800b6000a002d85b7800b613de002d80f8800b61292002d8257800b603d6002d84b3800b60972002d8301800b60c0a002d80fa800b613e6002d859f800b60702002d8304800b61672002d8595800b611b6002d82fc800b60bfa002d84a7800b60dd6002d8207800b60c52002d829a800b608b2002d8306800b61632002d8273800b609d2002d850d800b60182002d8064800b60332002d800c800b60db6002d8049800b60132002d82cb800b611c2002d84f8800b608ba002d8499800b611d6002d8325800b600ba06d4800cc17ac003304e9000cc139c003304e5000cc004c00330a5d000cc00640c25001382f58004e0f7a001383dd8004e114606ee8002c1bc4000b05ff0002c17ec000b00170002c2344000b06030002c1824000b06050002c13ac000b062d0002c17c4000b05ed0002c2dbc000b09ef0002c2ce4000b0b2b0002c236c000b05f90002c17f4000b094f0002c1bac000b040f0002c18a4000b05eb0002c14d4000b04590002c1834000b04e70002c13a4000b0a1b0002c13bc000b037b0002c0754000b03930002c00b4000b05970002c15dc000b02790002c235c000b03770002c073c000b02b90002c2364000b06450002c27cc000b06db0002c12a4000b0b3f0002c001400270013001bc016c006f0061001bc019c006f09ed001bc0f9c006f0457001bc1644006f0943001bc116c006f06d5001bc12ec006f00c3001bc0354006f0163001bc1f84006f09db001bc29a4006f0385001bc01ac006f0965001bc106c006f09f1001bc29ec006f0515001bc08cc006f09bd031e4004e09d2001382738004e09ca001382ca8004e1392001380648004e01aa001380348004e0f76001383df8004e091e06128002c180c000b00170002c1814000b04eb0002c1bc4000b05ff0002c17ec000b062d0002c17c4000b05ed0002c2dbc000b09ef0002c1824000b002d0002c15dc000b01cf0002c27cc000b0b3f0002c2344000b05970002c1b6c000b08db0002c17e4000b05fd0002c253c000b0b390002c139c000b04e90002c286c000b05350002c1164000b060d0002c235c000b06450002c0754000b02790002c2364000b02b90002c0ddc000b05d50002c0be4000b03930002c2cac000b09130002c1bac000b03c10002c0dec000b03bd0002c1aac000b060f0002c00dc000b08b90002c019c000b01b50002c06c4000b09f10002c1bec000b06a10002c0014002703950009c022c0027083f0009c238c00270013002ac276c00ab007103dd4001611ae00058378800160bfe00058272800160a5e00058308800160a5a000583f7800160426000582cc80016153a0005800282622006f05f9001bc17f4006f094f001bc244c006f06ab001bc183c006f03bd001bc13ac006f09f3001bc1bc4006f05ff001bc20dc006f0735001bc2524006f039b001bc0bac006f0061001bc2b540c21002d8378800b60bfe002d82fd800b6002e002d8468800b60c06002d8304800b609d6002d8316800b60be2002d82f6800b616de002d84f7800b611b6002d82fc800b60bfa002d84a7800b61226002d8375800b609ce002d8274800b61436002d81e0800b609ca002d8297800b608ba002d8016800de077a00378351800de035e003780d6800de034a00378307800de08ae003784f8800de0df60037817b800de0d0e00378479800de0f1a00378175800de05e2052c8016c236c005b05f90016c17f4005b094f0016c14d4005b04590016c1834005b06030016c005c005b06050016c139c005b04eb0016c13a4005b0a1b0016c2ce4005b045d0016c192c005b06f10016c2c64005b08eb0016c17fc005b05fb0016c18b4005b05f10016c17b4005b0b6f0016c27bc005b06090016c0754005b03930016c2344005b06eb0016c00b4006f06d5001bc12c4006f0037002ac238c00ab04b7002ac017400ab0199002ac030c00ab00550043c0234010f04570043c1c1413e5005d84a7801760f9a005d83e58017602d2005d80b38017613fa005d80c08241200ab03a1002ac1bc400ab05ff002ac17ec00ab0017002ac234400ab04b7002ac236c00ab05f9002ac17f400ab094f002ac1bac00ab06d5002ac12c400ab04eb002ac18b400ab05f1002ac17b400ab0b6f002ac27bc00ab0603002ac182400ab01d5002ac0e4c00ab00c3002ac030400ab0089002ac019400ab08e1002ac219c07cd00378378800de0bfe003782fd800de002e00378468800de11b6003782fc800de0bfa003784a7800de0dd600378016800de0daa00378258800de08ba00378275800de0c5a003782f8800de0bda003785b7800de13de00378301800de0c12003780ea800de0c0a0037802e800de072e003784a6800de006e005584f9801560e0a005580e78015605a20055842180156038e0055845c8015612ce0055839c8015602320055802f801560aea005580a3826c2006f0603001bc1bc4006f08db001bc0e5c006f094d001bc17fc006f05fb001bc005c006f08d1001bc12c4006f05f9001bc17f4006f094f001bc14d4006f0459001bc1834006f0605001bc139c006f04eb001bc13a4006f0a1b001bc2ce4006f064b001bc2c64006f08eb001bc18b4006f05f1001bc17b4006f0b6f001bc27bc006f0609001bc0754006f0393001bc103c006f0629001bc17ac006f0379001bc2cfc006f0055001bc27c4006f0087001bc0244006f0457001bc20f4006f091f001bc259c006f06db001bc12e4006f0037004bc2744012f0b4f04704024600ce0091808c8262a010f08db0043c17e4010f05fd0043c253c010f05350043c1164010f060d0043c180c010f00170043c1814010f04e70043c13ac010f04e90043c286c010f0b390043c192c010f06f10043c2c64010f08eb0043c17fc010f05fb0043c2344010f040f0043c0dec010f019b0043c05e4010f01870043c2d54010f07cd0043c059c16ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x37002ac235c00ab0597002ac117400ab08eb002ac24e400ab0929002ac15a400ab09fd002ac0484107d00378002800de070200378301800de002e00378302800de081e00378275800de0de2003782ff800de0bf600378316800de0be2003782f6800de0c52003782f5800de003e003784c3800de0f7a003783dd800de107e0037800581bba005b00050016c0e04005b06f10016c17fc005b05fb0016c005c005b08d10016c180c005b06090016c1814005b04eb0016c18b4005b05f10016c17b4005b0b6f0016c27bc005b040f0016c18a4005b04ef0016c13c4005b01f50016c07ac005b01f10016c27cc005b09670016c2524005b0b3f0016c12e4005b04af0016c00b4006f0393001bc1e7c006f) (ReplayFast.packedGroup 2 0x2ac051c00ab00c9002ac1bc400ab0603002ac236c00ab0017002ac181400ab05f9002ac17f400ab002d002ac22e400ab0b31002ac001400ab0381002ac17fc00ab05fb002ac234400ab0609002ac13ac00ab062d002ac17c400ab05ed002ac2dbc00ab09ef002ac2c6400ab))))
def a6 : List (Nat × Nat) := [(2,0x5d028012603a), (9,0x17e0b4c110070824c0a0030010006402200e), (12,0x2fc16982200e1060024c0a004f02080f806002000e8064022004), (22,0xe105d024c10003a), (27,0x11005d024c0a003a01800bc032011), (42,0xa082e812608001d00c0032011), (46,0x6af0bf039012608003f81e40e406e03201780a803e), (72,0xb002000f206102f0124082011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf0016c22e4005b01af0016c06d4005b045d0016c27c4005b05970016c1754005b07e30016c1a1c005b0b630016c235c005b03930016c09e4005b038d0016c08f4005b06450016c2a740fc10019846d800660bf2001982fe80066129e00198489800660de2001982ff800660bf60019800b8006611a200198001800660d560019830780066000a001981c0800660c0600198304800660c0a00198275800660c5a001982f8800660bda001985b78006613de00198207800660c52001982f58006609ce00198274800661436001981e08006609de001982768006613e60019859f8006600160019800c800b608ba002d82cb800b611ae002d800f800b6006e002d83de800b60f76002d81f3800b606e6002d80f2800b60a32002d839f800b612ce002d8176800b60df2002d848b8184200330603000cc0f04003306f1000cc17fc003305fb000cc18b4003304e7000cc13ac003304e9000cc286c003308db000cc17e4003305fd000cc005c00330609000cc234400330003000cc253c00330913000cc1aac0033060f000cc002c00330605000cc17c4003305ed000cc27cc00330b3f000cc001400330381000cc2dbc003309ef000cc2cac0033040f000cc18a4003301af000cc02ac00330457000cc07ac003301f1000cc259c0033001904a44002e077a000b829a8002e09ca000b82978002e09d6000b81c68002e0136000b836d8002e13e2000b82b58002e0d0e0b628001c0014000703810001c1bc4000705ff0001c17ec000700170001c2344000706030001c1824000706050001c13ac0007062d0001c17c4000705ed0001c2dbc000709ef0001c2ce4000708db0001c17e4000705fd0001c253c000705350001c11640007060d0001c2c64000704e70001c13a400070a1b0001c00b4000708b90001c2cc4000700690001c000c0017000b002ac27cc00ab06db002ac024c00ab0597002ac238400ab045d002ac192c00ab0011002ac029c00ab04a9002ac015400e300c10038c051c00e301990038c15a400e300710043c1f2c010f04cf04fe40156000600558378801560bfe005582fd80156002e005584688015609d600558316801560be2005582f6801560016005584f980156011a0055820d8015611b6005582fc801560bfa005584a7801560dd60055825d8015609720055837d8015613da0055844e80156113604508008c236400230275058e4002e0006000b81c68002e000a000b81c08002e0de2000b82ff8002e0bf6000b800b8002e11a2000b83018002e0c12000b82758002e0c5a000b82f88002e0bda000b85b78002e13de000b82738002e09d2000b850d8002e0a6a000b82778002e09e2000b80f38002e03da000b80e78002e12ce000b84a48002e0972000b82578002e0016001180a3800460182001182c78004607260011846b800460fc6001182b58004608ba00118339800460b8e0011831d8004611b20011858e80046040a001182cc800460a7a0011804480046042e041a8005c13ac001706f10005c17fc001705fb0005c18b4001705f10005c17b4001700050005c2dbc001709ef0005c07b4001709490005c079c001709670005c180c001708db0005c2c64001705f90005c17f4001700170005c18140017002d0005c22e4001700690005c2cc4001703810005c15a4001708050005c049c107d000383788000e0c060003846d8000e1632000382fc8000e0bfa0003800b8000e0c0a000380168000e1172000380348000e1662000380028000e0702000382ff8000e0bf6000384688000e09d6000383168000e0be2000382f68000e16de000384f78000e0006000b84f98002e03ce000b80f68002e12ce000b84a48002e0972000b82578002e017e000b80a38002e0ad2000b84028002e024e083e8001c1bc4000706030001c236c00070b190001c17e4000705fd0001c005c000706050001c00b4000708b90001c01a400070b310001c0014000703810001c17fc000705fb0001c2344000706090001c13ac0007062d0001c17c4000705ed0001c2dbc000709ef0001c2cac0007040f0001c18a4000705eb0001c13a4000704e70001c1394000703790001c021c000709fd0001c0044000709ed0001c0794000709490001c12bc000700550001c1654000700bf0001c0e4c000704a30001c000c0017083f0005c0484001705690005c04f4001700370005c235c001705970005c1174001700a70005c2c74001705990005c245400170b0d0005c002c0c2500118378800461632001182fc800460bfa001183028004600d20011859880046097200118030800460246001180a080046028e0011809e80046017e0011824f800460f660011837c8004600220097848b82532010f00050043c0e04010f06f10043c17fc010f05fb0043c005c010f08d10043c13ac010f062d0043c17c4010f05ed0043c2dbc010f09ef0043c236c010f05f90043c17f4010f094f0043c244c010f00710043c051c010f05950043c0e4c010f0087004bc0f9c012f01e5004bc259c012f04b9004bc02fc012f038f004bc12a4012f04ad004bc12c4012f08e1004bc183c012f0b1d004bc2664012f08d7004bc02a408b90087800b8021e000a008781c08021e0de2008782ff8021e0bf6008784688021e00e2008780a38021e0b2a008781c98021e027a0087809f8021e0c060087846d8021e1632008782fc8021e0bfa008783028021e005a0087845c8021e00d2008785988021e0c5a008782578021e006e0087808b8021e017e0087846b8021e0946008784b88021e0f720087858e8021e000205988038c1bc400e306030038c236c00e30b190038c17e400e305fd0038c005c00e306050038c00b400e308b90038c01a400e30b310038c001400e303810038c13ac00e305ff0038c17ec00e3062d0038c17c400e305ed0038c2dbc00e309ef0038c1f7c00e300610038c045c00e309ed0038c079407cd00698096801a6025609fc8030c17e400c305fd0030c1bc400c30b190030c15a400c301230030c049c00c309fd0030c23f41299) (ReplayFast.packedGroup 3 0x2d8278800b603ce002d8382800b603da002d80e7800b612ce002d845c800b61292002d825c800b6035e002d80da800b6095e002d822e800b613e2002d82ea800b60fc6002d8343800b616c6002d81c9800b6071a00c4800cc236c003305f9000cc17f40033094f000cc244c003306f1000cc17fc003305fb000cc005c003308d1000cc000c003306ab000cc183c003303bd000cc180c00330609000cc1814003304eb000cc18b4003305f1000cc17b400330b6f000cc27bc00330b39000cc2cac0033040f000cc18a4003305eb000cc14d400330459000cc1834003304e7000cc13a400330a1b000cc0f04003304ef000cc13940033052f000cc13c4003300c9000cc0354003300190016c1c14005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d846d800b60bf2002d82fe800b6129e002d8489800b60de2002d82ff800b60bf6002d800b800b611a2002d8001800b60d56002d8307800b6077a002d8002800b60702002d8301800b60c12002d8275800b60c5a002d82f8800b60bda002d85b7800b613de002d8273800b609d2002d850d800b60782002d829a800b609de002d8272800b60a5e) (ReplayFast.packedGroup 0 0xb60032))))
def a7 : List (Nat × Nat) := [(1,0x5d024c10003a), (5,0x1abcc680f9072033c18a0930480204082031), (8,0xc680af054827c126036), (12,0xa082e812603a), (22,0x5d024c12203a), (48,0x197438a16004982000c205e028008003a011), (52,0xd5e093030817c0a804f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5350005c13ac001705210005c15740017000b000cc00b400330037000cc00240033000d000cc238400330039000cc238c00330087000cc01ec0033008d000cc0d0c003308d7000cc27cc0033053d000cc09bc0033056b000cc08040b99000d82f8800360bda000d80018003609d6000d8049800360112000d803f8003613e6000d84718003611ae000d83828003604de0ac28004c00140013055d0004c180c001306050004c17c4001300030004c0f04001305350004c13940013052f0004c13ac001300c50004c0334001300c90004c0344001300d30004c01c4001300090006c1ebc001b053d0006c003400330475000cc244400330687000cc19040033032103a5400360aba000d8272800360a5e000d838280036001a001982968006605e207a08006c139c001b04e50006c0c14001b028f0006c16d4001b06b30006c14640e35000982cc800260aba000982f8800260bda00098001800260c06000981df800260a6a000982748002609ce000982728002609d600098471800260b520009824b800260d2a0009828c800260a1a000984a48002611b20009851f80026010e000981a180026012e000981d5800260f46000981ce800260012000d8006800660c26001982f5800660c520019845480066082200198488800660c82092c8006c1664001b05f10006c17b4001b00030006c180c001b03bf0006c13ac001b04950006c2b7c001b048d0006c2a6c001b07b30006c22e4001b09650006c24fc13d900098001800260a42000982f8800260bda000982798002609e200098004800360faa000d81c48003600de000d81298003604de08d68004c13ac001300090006c0034003309f3000cc27b4003301e7000c4025e09d2009782738025e09ca009782758025e10b2009783eb8025e0fa6009784cb8025e0c52009782478025e0bd606128043c000c010f05210043c13cc010f04e90043c13c4010f024f0043c0944010f07a90043c086c1169007182ae801c6000600718290801c60bda00718279801c609d200718278801c6007200718471801c600e2008781a18021e049e008781288021e0f520087810d822d200e300030038c148400e304ed0038c157400e304f30038c145c00e305050038c0e0c00e306030038c0f0400e305350038c14c400e304e90038c139c00e304e50038c13ac00e3053d0038c0c1c00e3076d0038c0ccc00e3054b0038c01c4010f09670043c021c012f08a9004bc27c4012f0475004bc17ac012f05fd004bc2b7c012f0705004bc2a3c012f09f3004bc246411a9008782728021e0a5e008782758021e0d0e008785928021e0e960087811e8021e07560087851e827ca00e305350038c13ac00e3053d0038c0e9400e306030038c14bc00e305330038c14c400e308e90038c164400e300190038c189c00e308b90038c11dc00e304750038c079c00e308ef0038c1aec00e309f30038c241400e308e50038c054c1281003784fc8169a005b055d0016c000c005b05210016c0ef4005b06030016c0e04005b002d001bc1644006f064d001bc22e4006f0475001bc2394006f07ad001bc17f4006f055f001bc0064006f05a3046a400b60702002d82ae800b60a42002d81de800b60a6a002d8279800b609de002d8276800b609d6002d84b3800b615f6002d802d800b600ae002d828c800b613e6002d84a8800b60a0a002d82b0800b612ea0692800cc000c003301d5000cc09bc00330521000cc180c003303c1000cc14d4003304f3000cc13940033052f000cc13c4003304eb000cc16440033064d000cc16ac00330475000cc14b400330687000cc190400330911000cc022c0033074b000cc16740033034901274002e0aba000b80018002e0a42000b81de8002e0bda000b83018002e0782000b829a8002e09ca000b82978002e09d6000b825c8002e096e000b84f68002e11c6000b82c88002e115e000b83d78002e08ea000b82d38002e1222000b83438002e0c82086a8002c1574000b00030002c1484000b06030002c0f04000b05350002c13cc000b04f10002c13ac000b038f0002c12a4000b05c90002c2364000b026b0002c224c000b02510002c0d0c0a79000383018000e0782000383788000e0bfe000382fd8000e09d2000382738000e09d6000383168000e14360003846d8000e0be2000382fc8000e0bda000382fe8000e129e000384898000e16de000384f78000e002e000383048000e11a2000380028000e0702000380018002e0d56000b83078002e0032000b80168002e00160037801b801c608ba007180d7801c601560071822b801c603d6007180f8801c612ce007184a4801c609720071825780312006f08db001bc17e4006f05fd001bc253c006f0913001bc1bc4006f05ff001bc17ec006f0017001bc2344006f0003001bc1aac006f060f001bc0ef4006f0603001bc1824006f04eb001bc18b4006f05f1001bc17b4006f0b6f001bc27bc006f03c1001bc14d4006f0597001bc00dc00ab0ab5002ac1434154100378301800de078200378378800de0bfe003782fd800de0c5a00378273800de09d600378274800de14360037846d800de0bf2003782fe800de002e00378304800de11a200378001800de129e00378489800de0d5600378307800de005a00378005800de003200378002800de0702003782f8800de0bda003785b7800de13de0037801b8015608ae005580f58015603e2005584b38015612920055825c80156095e00c4801bc14d4006f04eb001bc180c006f0017001bc1824006f04e7001bc13a4006f0a1b001bc1754006f03c1001bc1bc4006f05ff001bc17ec006f062d001bc236c006f05f9001bc17f4006f08d1001bc000c006f094f001bc244c006f06ab001bc183c006f002d001bc002c006f0019001bc0ef4006f0005001bc0e04006f06eb001bc103c006f05f1001bc17b4006f0629001bc1394006f052f001bc06d4006f01b1001bc27c4006f06fb001bc1a1c006f0b67001bc0314006f04b9001bc12dc006f09ed001bc106c006f089d001bc022c08a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x71845c801c611de007184af801c613e600718302801c60006007181e0801c6077e00718297801c6072a007182b6801c6143a007184a5801c60b8a00718070801c611be00718016801c6033200718061801c60182007181c6801c60702007183da801c615f60071828f816aa00df05950037c030c00df03810037c12a400df058d046c400b60a5e002d8299800b60a62002d8474800b60c4e002d829a800b608ee002d8306800b60c96002d849d800b611a6002d8311800b6026e095c800cc168c003305a5000cc11840033055f02364002e0be2000b82f68002e09d6000b80d78002e035a000b80d28002e00160019823d8006612be00198382827ca001703bd0005c17c4001705ed0005c000c0017) (ReplayFast.packedGroup 2 0x14f02d10053c073c014f05f10053c17b4014f04ed0053c13ac014f03810053c0754014f091d0053c1634014f07390053c1cf4014f026f0053c2bec014f08d90053c071c014f03730053c06dc014f08d70053c238c014f0a1502cc401c60c060071800c801c608f60071825d801c609d600718208801c60c52))))
def a8 : List (Nat × Nat) := [(1,0x2e812603a), (2,0x63408003f41f209f0498104074039), (4,0xc6810007f03f41f20e4067830013e093038018008203e01e00e8060020), (5,0x31a03f81f20cf060027c12608103f810407c03a), (6,0xc680cf05e027c12606002080e8062029), (12,0x1c50728380126060), (22,0x6c30bf03f81c80e004982000fe07d032018009e03e), (27,0x1f20e505e02ec126081), (42,0x18d02000ff07c83c819e0c5057028808203f), (55,0x6340a0033c1800bb04f824c12208002080f8078030), (56,0x2e803f81f80f9070033c1920c0049823810007f030010407c03a), (67,0x4001fa0fa07a02b012603a), (75,0xba012c04981b008a03c01800b4048006), (83,0x18d02500cf06682ec16009f0498244082021)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf84a4802be108600af828c802be0ac200af834a802be0b9205a8800fc180c003f0605000fc02fc003f002d000fc1574003f0003000fc1484003f05f1000fc17b4003f03c1000fc14bc003f0533000fc14c4003f08e9000fc14d4003f04e5000fc13ac003f0627000fc22e4003f0411000fc11dc003f0019000fc23bc003f0629000fc1834003f064b000fc02bc003f00c5000fc11b4003f052d000fc2874003f00d1000fc0e04003f01d5000fc09bc003f08d7000fc007c016300c30058c01ec016306db0058c210c11c5001f81c08007e0a6a001f83068007e0c96001f83758007e0bda001f82758007e096e001f80588007e11c6001f84218007e0116001f84f98007e0dae001f80828007e003e0b428068c17c401a300030068c01c401a305950068c12dc01a3000d0068c238c01a308af0470403160be200c582768031605e600c5848e803160dba00c581c08031611c600c5825b801c2017f03c1005fc0efc017f0533005fc14c4017f052f005fc04bc017f0135005fc04dc017f08b9005fc234c017f0623005fc237c017f00e1005fc036c1295002d82ae800b60006002d8290800b60c06002d8302800b60be2002d82f6800b60782002d81df800b60a5e002d8299800b60a62002d8474800b60a6a002d8275800b612ce002d8016802fe0c4e00bf845c802fe08ee00bf800c802fe11de00bf8306802fe0c9600bf8037802fe015e00bf809a802fe026e00bf8469802fe0c4600bf846f802fe01c200bf806d8252a00df04eb0037c17c400df05ed0037c259c00df04b90037c13bc00df04ed0037c01c400df03810037c2bec00df005b0037c075400df09f30037c09bc00df006f005fc1584017f08d7005fc01fc0b3100718060801c600e200d08057c000c015f04f30057c13c4015f00d50057c0664015f07cb0057c1f34015f03b70057c0944015f024f0057c09ac015f026f0057c0e24015f08d90057c235c015f01710057c194c015f03a90057c1674015f08af0057c1664015f007f0342400b60972002d8001800b60a42002d8301800b60c0a002d82f8800b60bda002d81e0800b6077e002d8277800b609da002d8275800b6025e002d802f800b6005a00af84a4802be0a3200af834a802be0b9200af8057802fe017e00c584f98031601a200c580a380316033200c582b4803160fbe00c581ce80316024600c5809380316073600c5839f80316154a00c48068c17c401a300c10068c165401a3063b0068c12b401a306db0068c004411c100c581cd803160a5e00c5846f80316078200c582e480316025e00c582ae803160a6a00c58299803160a6200c58485803160c1a00c580628034611de00d184a580346072a00d18481803460afa00d1831180346042200d1830c803460ed200d1832580346076607cc8062c1574018b09fd0062c1314018b08730062c17a4018b09f10062c0edc018b036303af402fe00e200bf8385802fe018200bf81cd802fe028e07de8057c14d4015f04ef0057c13b4015f04eb0057c041c015f010d0057c0404015f010b0057c27cc015f094b0057c07b4015f09f10057c1584015f03630057c25d40b51002d802f800b60c06002d8302800b6025e002d825c800b60aba002d829a800b609d6002d8257800b6131a002d8060800b6028e002d80cc800b60046002d807a800b6021a002d8080800b60216002d83e5800b613e6002d84a5800b6076e002d84f8800b606c6002d84ba8021a0043000b0010c180c004306050010c17c4004305ed0010c000c004303bf0010c13ac0043095f0010c27cc004307050010c00b40043012f0010c01c4004300a70010c02a4004300c10010c0334004301470010c066400430aa70010c0084015f01e70057c07b4015f09670057c2524015f08050057c124c015f00230057c03d4015f01010057c1f2c015f094b0057c1fac015f094f0057c27f4015f06eb0057c045c015f09b9037d4008e077e002385538008e0ad20023849c8008e0246002380938008e13fa094a8010c002c004306030010c1814004305f10010c17b4004304eb0010c257c004309f30010c1c14004300a70010c000c004300710010c00b4004300a90010c0304004301990010c242c0043012f0010c0efc004301470010c2a9c004300d50010c0344004301cf0010c0f04004304ef0010c13c4004301d50010c1c940043058d0010c09bc004302b70010c2364004308d70010c230c0043015f0010c0ecc004307cb0010c0edc004300ab0010c259c004300210011c13e4004705010011c1474004708e30011c01ec0047064f0011c18a4004705eb0011c008c015f05990057c2a74015f0a9b03f04008e0a62002382778008e09da002382978008e0ac2002384bf8008e0f0a002381898008e047a002383b48008e1562075a8010c180c004306050010c057c0043012f0010c17b4004300030010c0f04004303bf0010c13cc004304ef0010c13a4004304e70010c13b4004304e50010c13c4004304eb0010c093c004303890010c02b4004306850010c193c004309cf0010c2384004306290010c2c24004300210011c008c015f05610057c27e4015f05eb0057c184c015f09490057c2b7c015f00e7002c402b609ca00ad8297802b6071a00ad803d802b600fe00ad839c802b60e7a00ad8471802b611c200ad80dd802b6038e00ad84fc814b20157051f0366402a609d600a981c0802a600be00a984f6802a60a3e06cc8053c13ac014f03910053c12e4014f09ed0053c079c0d99007182f8801c60bda00718275801c6095200718257801c611b2007184a4801c603da058c8016c13ac005b05f10016c17b4005b095f0016c27cc005b01cf0016c1c14005b000b0016c180c005b06050016c000c005b03c10016c0efc005b04e50016c14bc005b08b90016c11ec005b08ef0016c12ec005b00190016c01c4005b052d0016c1184005b00db0016c237c005b002d0053c0664014f01910053c01bc014f038d0053c029c015300c10054c18ec015304af0054c2364015309490054c07b40b19) (ReplayFast.packedGroup 3 0xc382788030e09d600c380f38030e03ca00c384f98030e129200c380868030e011a00c382578030e0ad200c381ce8030e0f3a00c381ba8030e0e1a00c384ee8030e056600c381db81d8a016304ed0058c13c4016304eb0058c22bc016305990058c02bc016301e70058c0794016309f30058c25240163010d0058c024c016305690058c2c340163039d0058c0dd40f3900af8275802be0b5600af8421802be073a00af84f9802be021a05688038c17c400e305ed0038c13ac00e300710057c1654015f04b70057c238c015f08af0057c1664015f00930057c27cc015f01e704214019e0006006782908019e0c06006781e08019e09de006782768019e09d6006781c08019e00ce00af8032802be13e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbf000fc007c00cf00670038c01c4016300c90058c051c016300b10061c238c018700c30062c0754018b091d0062c16ac018b06f50062c09ac018b026f0062c0e74018b08d90062c235c018b05690062c057c018b007b0062c0e64018b0b090062c0404018b010b0062c2724018b0a210062c2594018b023d04d44030e09d200c382768030e09ca) (ReplayFast.packedGroup 1 0x3f055d000fc000c003f0521000fc180c003f0605000fc17c4003f05ed000fc0f04003f057b000fc13b4003f04eb000fc00b4003f))))
def a9 : List (Nat × Nat) := [(15,0x63407e83e41c00cf060027c12608003f810407c03a), (16,0x31a03f81f80f9067830013e09303f810407c03a), (17,0xe2858012608003f81840bc050024008003a019), (55,0x31a050019e0c005d827c13809304001fc08203e), (83,0x2e803f01c009f049824408203d), (84,0x2e803f01c00bb0498184082021), (85,0x1f80e005d828013a093), (86,0x2fc03e41a00c505e0280126091047010406202f), (87,0x2e805801780ad0500274126080030817809e020), (95,0x38a0e004981fc0be04f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f820c8007e0d7a001f82178007e1062001f82b08007e088e001f80f68007e1356001f83c78007e140206168006c04ec001b07cb0006c03e4145d00018275800060be2000182f6800060002000d84f7800360006000d8301800360782000d828d800360a26000d82e4800360012000d85468003604aa000d812b8003604fe000d8140800360506000d846c8003611ae000d800780036001a001f82818007e003e002184b3800860042005b80168016e1566005b803f8016e0db6005b80428016e11c2005b823a8016e1152005b84f88016e16d2005b85698016e0266005b82f58016e15be005b84a48016e08c6005b85b58016e0056005b808d82b6a005b05350016c1394005b052f0016c13ac005b06870016c190416c500218275800860be2002182f680086001e0021846b80086001a0021828180086003e002184b3800860a26002182e4800860a6a002182d880086129200218015800860042002d836d800b61596002d816c800b60c820b628010c17b40043000f0010c144c004305c90010c14d4004304eb0010c0b6c004300210016c1664005b007f0016c2b2c005b064105b14008605b600218275800860bda002182d88008612920021800780086001a00218281800860a26002182e48008609ca0021829780086166e0021856980086156600218296800860d8e0021805680086038e0021842a8008606ee00218157800860fce002183c6800860736002181cf82b6a003f08d7000fc144c003f05c9000fc17c4003f04e5000fc14bc003f0aed000fc1b34003f052d000fc1fb4003f0ab3000fc01fc003f06db000fc2b4c11c1000d8289800360b92000d82798003609da000d800681412001f04eb0007c0144001f004d0007c013c001f09f30007c2b14001f083104a440036001a000f84718003e0b52000f803d8003e166e0aca8006c231c001b0b450006c1664001b007f0559400260c06000981e08002600060009828d800260a26000982e480026077e000981e18002609d6000982f8800260bda000984f7800260a6a00098299800260a62000981b3800260aba0009834a800260012000d8043800360b52000d81a1800360a7a000d856c80036060e000d8396800360eda000d82a5800360666000d82a78003611b2000d800780036001a001f82d88007e16d2001f83a28007e0cce001f83798007e04ae001f81168007e051a001f80ed81de2001f05330007c13a4001f04e50007c14bc001f06370007c14b4001f02eb0007c0a540b7d000d8275800361292000d81cd8003606ce000d82ae800360a26000d856c800360782000d82e480036077e000d81e1800360a62000d8297800360ada000d83ad800360e0e000d800580036059a000d84b3800360f06000d850c80036054e000d8024800360592000d816380036073e000d81bb828ba0013055d0004c0d9c001306030004c0f04001300030004c146c001305130004c1724001303bf0004c0f0c001305350004c13940013052f0004c13ac001308c70004c1ebc00130b450004c14f40013000d0004c003c00130009000fc16d4003f000b000fc1e840a59000f83018003e0782000f80018003e0a36000f82e48003e09ca000f82978003e113e000f85a48003e0a5a000f854b8003e0d6a000f812682842001b06030006c0f04001b00030006c146c001b05130006c1724001b05350006c13ac001b03670006c1574001b07af0006c14f4001b0b450006c231c001b06950006c0efc001b03c30006c14cc001b05310006c13cc001b052f0006c13c4001b02810006c094c001b02150006c0874001b07a30006c002c001b07450006c0024001b01fb0006c07fc001b07570006c1bcc001b02ab0006c0a941339000b82ae8002e09ca000b82978002e0b6a000b8178814b200130ad90004c0f04001305330004c13a4001300050004c15b4001307a70004c0c14001306370004c152c0013072d0004c0a540b7d00058298800160a5e000583ad82a0a000300030000c180c000303c10000c14d4000305330000c14c4000304f30000c14bc000304f10000c13ac000300010002c146c000b02590002c144c000b0aeb0002c0944000b0a8d0002c0754000b06950002c1724000b03430002c0d9c000b055d0002c07bc000b01f70002c07a4000b02870002c14f4000b00050004c16a40013021d0004c2d14001307a30004c1d5c0013056d0004c1d6c15050005828980016118e00058183800160b3a000583b68001603a60a988000c17c4000305ed0000c000c000306030000c13ac000306050000c002c000300210000c14840003055d0000c007c000303a10000c1c14000305910000c0d94000309f30000c259c0003006f0000c00140003005b0000c0324000301990000c003c000308af0000c16640003000d0000c0024000300f70000c03cc000307bd0000c0004005b09490016c07c4106d00098301800260c0a00098001800260042000982908002600160009800f800260b22000980378002601aa000982ae800260be2000981b28002609d6000982f6800260e0a000984f98002612ce000980028002603320009800780026115e000981d0800260b32000980068002600ce000981db8002601920009825c8002600b60009801680026122a000984ee800260f960009837c8002601f2000980ad800260bd6000984d9800260012007182d1822aa00cf00030033c13cc00cf04f10033c094400cf024f0033c09ac00cf026f0033c0e2400cf08d90033c235c00cf09650445400b60006002d8010800b60a42002d8005800b6003e002d81d0800b60aba002d82f8800b606ca002d8275800b60bda002d8382800b613e6002d82c8800b612ce002d8002800b600de002d80cc800b6001e002d8457800b60b32002d8006800b60972002d802d800b60c06002d8302800b60782002d807a800b6021e002d83e5800b60012002d81db800b60a8207608007c016c001f06030007c1814001f08e30007c021c001f008d0007c003c005b03b70016c2774005b00f30016c03d40f95) (ReplayFast.packedGroup 4 0x1f82568007e0b32001f805a8007e095e001f82588007e0952001f81c78007e071a001f83718007e0c12001f83028007e0de2001f82ff8007e0bf6001f82fb8007e0be6001f82f78007e0a6a001f82798007e09de001f82758007e0bf2001f858c8007e0bfa001f84a78007e13e2001f83758007e011e001f804c8007e010a001f845f8007e0df6001f836a8007e11d6001f800f800860042005b85028016e07c6005b81f28016e121e005b81038016e03a2005b85018016e0ad6005b829e8016e042e074e8010c0e4c004306e30010c1824004304ef0010c13b40043005b0010c00840ac1005b81e08016e0a6a005b82998016e09e6005b82778016e09ca005b82978016e09d6005b83628016e0796005b81e68016e0ad6005b827a8016e04d2005b84878016e128a005b840e8016e0a7a005b82968016e042e005b81518016e063a07708010c1b8c004306050010c17e4004305fd0010c1bc400430b190010c253c004306eb0010c22fc004308eb0010c1bec004309f10010c0f04004303bf0010c17fc0043070b0010c1b44004308310010c07b40043039b0010c1844004307850010c22e4004308b70010c1a0c004309ad0010c03740043019b0010c0ecc00430a410010c175c0043095d04fe4007e0962001f82fe8007e129e001f83758007e0daa001f82568007e0b32001f82548007e0942001f83788007e09de001f82768007e1192))
def a10 : List (Nat × Nat) := [(0,0xc680fe07c833c18209303f810407c03a), (2,0x4001f20f407803801900c505c02a0130093), (4,0xc680fe07e83e419e0c104f024c08203a), (5,0x2000fd07c839c1c80e106e8314170093), (6,0xbf047819e08003f81e809e04101f00dc03e019), (7,0x2e803f01f20c1049810404201f), (15,0x32e83f81f80f006002fc12608002080f0072031), (22,0x8003e41e20e40678314160093)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33000fc0ebc003f0085000fc007c007f027701f2400ce09d6003384a4800ce0bda003382f8800ce0bea0033829a800ce07da0033801d800ce05aa003382d1800ce0c820033829e800ce0632063e800ac1b8c002b00b9000ac1824002b04ad000ac1664002b04b1000ac12a4002b038f000ac0e34002b06f1000ac17fc002b05fb000ac17dc002b04eb000ac005400670033001fc2364007f0633001fc112c007f040d001fc1af4007f05f5001fc17b4007f008d001fc020c007f0099001fc18a4007f0419001fc10bc007f0449001fc2874007f04f5001fc00ec007f030d001fc08040e410033800a800ce095a003382cc800ce017200338258800ce093a00338019800fe075e003f8047800fe0132003f8042800fe07b6003f81e5800fe079a003f801c800fe04ee001e8019c0054006704ad0019c1664006704b10019c12a40067038f0019c14c4006704f30019c13bc00670033001fc06f4007f003f0037c120400df03db0037c023400df00830037c10a400df043b0037c20ec00df02070037c09dc00df06350122400fe0dc6003f805c800fe0c12003f8256800fe0b32003f81c6800fe0782003f829a800fe09ca003f8297800fe09d6003f801f801be10ca006f8033801be011a006f834b801be0d8a006f81eb801be0c82006f8343801be0cf6063e8033c139400cf052f0033c109400cf04170033c1b2c00cf067b0033c0cb400cf0687031f400fe0dc6003f805c800fe0c12003f8256800fe0b32003f81c6800fe09d6003f801c800fe09ea003f84b5800fe0076003f82fa800fe0be2003f836d800fe0bda003f813b800fe12be09f2801dc1bc4007705ff001dc14d4007704eb001dc17e400770611001dc17f40077055f001dc27c400770617001dc169400770649001dc0b3c00770641031f400ce002a00338256800ce0b3200338258800ce0952003381c7800ce071a00338277800ce09da00338275800ce0e7e00338037800ce13e600338046800ce010600338019800ee040e003b820b800ee086e003b821d800ee09ea0a248019c13cc006704ef0019c0914006707230019c1de4006704f50019c0cf4085100158256800560b3200158254800560de2001582ff800560bf6001582fb80056036e0015800a800ce0bda00338319800ce00ce006e800ac13bc002b04ed000ac12b4002b0599000ac1584002b01ed000ac07e4002b038f000ac1c2c002b01dd000ac06dc002b06e3000ac02e4002b0609000ac1814002b00b5000ac02dc002b04b1000ac12a4002b049f000ac1274002b038d000ac0e4c002b0531000ac14bc002b04eb000ac259c002b09ef000ac01c4002b05f5000ac17c4002b08d9000ac0084002b0073000ac00cc002b0481000ac1d74002b0479000ac0e54002b07ab000ac04c4002b094b000ac238c002b0101000ac0054125d00338477800ce15be003382fe800ce09de00338276800ce0ac200338385800ce03ba003381cd800ce036e003381e0800ce077e0033829a800ce0a6600338298800ce09d200338273800ce09ca00338297800ce05da0033846a800ce0abe0033806d800ce11ca0033846f800ce0b4a00338168800ce015a00338454800ce08ea0033856e800ce0bd600338564800ce0d0600338599800ce0286003383e4800ce0f8e0033801d800ce007e00338309800ce0c32003380198188a015b05350056c13ac015b030d0056c1904015b07790056c18fc015b0317032b401ce09520073846c801ce0be200738256801ce0b3200738258801ce071e007381c6801ce129e007384f8801ce0dd60073836a801ce144a00738186801ce09ea007383bc801ce11c600738103801ce00f608d68038c13ac00e309ef0038c0e6c00e303c10038c0efc00e306f10038c17fc00e3052f0038c17e400e30b190038c17f400e308e70038c253c00e308b90038c1bac00e30b310038c1b5400e307df0038c0bb400e301430038c184400e300df002d401be095a006f82cc801be0962006f81c7801be071a006f8378801be0bfe006f82fd801be0bee006f82f9801be0bda006f82f8801be0bea006f82fc801be0bfa006f84a7801be13e2006f8375801be0daa006f8512801be061a006f827a801be0ef2006f8317801be040e006f803d818c200cf04ef0033c13b400cf04ad0033c166400cf05610033c07b400cf01f90033c0e3c00cf070b0033c077400cf039b0033c06dc00cf06e30033c02e400cf06050033c02d400cf00b70033c12c400cf03930033c0f0400cf03bf0033c1bc400cf05ff0033c17ec00cf05f70033c17cc00cf008f0033c021400cf00210033c17d400cf05f90033c2c6400cf05fd0033c253c00cf08b90033c1bac00cf0b310033c01a400cf06d50033c1f7c00cf06d10033c050c00cf06110033c037c00cf005b0033c17b400cf062f0033c18c400cf0207042b4016e129e005b84f48016e09d6005b84b38016e13de005b83148016e0bd6005b85998016e0f92005b85b281f1a003f04ad000fc1664003f00b7000fc12bc003f04b1000fc12a4003f038f000fc13ac003f001f002dc17d400b705f1002dc236400b705ed002dc252400b7005b0033c120400cf00990033c27cc00cf01b700104016e09d6005b82578016e016e005b800f8016e0bea005b82f88016e0bda005b84a48016e0952005b846c8016e095a005b82cc8016e016a005b824f8016e071e005b81c98016e0dc6005b83028016e0782005b81df8016e0a5e005b82998016e0a62005b84748016e126e005b82778016e09da005b84af8016e13e6005b83858016e0ac2005b80db8016e1062005b81cd8016e03f2005b80f68016e12ce005b845b8016e0042005b85058016e0906005b84548016e13e2005b836b8016e08fe005b85708016e0db2005b823a8016e017e005b84dc8016e0bd6005b856f8016e11de005b84908016e01b6005b80a18016e0336005b80398016e1666005b846f8016e0f9a005b830c8016e0f92005b82658188a004305f10010c023c004300850010c238c004308d70010c081c10ad) (ReplayFast.packedGroup 3 0x338196800ce0d0e063e800fc1bc4003f05ff000fc17ec003f05f7000fc17cc003f05ef000fc0f8c003f0a05000fc01ec003f02dd000fc0f94003f032d048040056071a00158371800560de2001582ff800560bf6001582fb800560be6001582f78005609d60015825680056096200158257800560172001582cc800560c120015800a8007e1192001f84a48007e07de001f81f08007e0c56001f830f8007e003e00338317800ce00f600338047800ce011a003381f2800ce07da003384b1800ce0cf600338196800ce05ba063e800fc12c4003f04af000fc0054003f03ef000fc2324003f06e3000fc02e4003f0609000fc12b4003f0599000fc1274003f038d000fc00e4003f04f5000fc25ac003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6782118019e085a006782158019e0be2006780328019e017e0067825d8019e0bea006784c68019e16620067853982532007f06e3001fc1814007f03c1001fc1bc4007f0067001fc235c007f0435001fc10f4007f043f001fc12dc007f05f5001fc0194007f00bf001fc2cc4007f098d001fc29cc129900338272800ce0a5e00338365800ce0cf6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f82728007e0a5e001f82758007e1396001f81de8007e0506001f81b68007e06b6001f81b18007e0c0a001f84af8007e003e003f8019800fe007e0067803d8019e11c6) (ReplayFast.packedGroup 0 0x1f81868007e002a001f81c68007e0726001f83718007e0782001f83788007e0a6a))))))
def a11 : List (Nat × Nat) := [(10,0xbf0498104072031), (15,0x7c83c419e0bf05b82b015209804981c0082031), (16,0xc680bf05c02dc15209104401c4082031), (25,0xf9078833c18a0b705802bc152093), (29,0xcba1c507c839819e0c805802b4126070), (45,0x357974023c09e04e024c0bc05402780f8040004), (56,0xcba5d00e283801b209e04e026412608003c013c07c020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ef000fc14bc003f04eb000fc007c006700390019c13d40067096b0019c00cc00df006f0056c0984015b02470056c1814015b06090056c0914015b00710056c00fc015b00ad0058c14fc0163020d0058c020c0163053d0058c1754016306490058c25b4016301c70058c0b44016302a30058c14a4016307730058c1d440163076f0058c1564016302c10058c18e40163035d03b2402b6048e00ad827a802b612d600ad8284802b60a6a00ad8298802b60a5e00ad8275802b60eee00ad8039802b6037600ad80db802b612da00ad8280802b615a200ad83b4802b606ba075a8038c14d400e304e50038c14bc00e304eb0038c0c3400e3035b04e5401be0dc6006f81e0801be071a006f800f801be0066006f827a801be12d6006f801c801be0a12006f81c9801be0de2006f82ff801be0a6a006f8299801be0a62006f8297801be09d6006f8037801c6048600718038802b6010600ad83bb802b600e600ad836d802b6007e00ad82fa802b60bf200ad858c802b60bfa00ad830b802b6129e00ad82af802b60d1e00ad8375802b60c2200ad8563802b6117e00ad837d802b60b4600ad814e802b60fda00ad8555802b60c1a00ad80d2802b60a7a00ad83b4802b6117200ad8141802b60d8200ad81d8802b6124600ad8302802b6000600ad832582ab2010704e50041c14bc0107053f0041c0c440a5900738298801ce0a5e007383bb801ce03760073833f801ce036e007382a1801ce0bae007383b4801ce05de075a8038c13d400e3038d0038c1b8c00e305350038c14c400e304e90038c14bc00e304eb0038c15b400e305a50038c255c00e300710039c1ddc00e700730041c25b401070af30041c06dc010705010041c1824010707810041c1da40107070503ad401ce0a6a00738275801ce0c9200738371801ce0ada007381c6801ce07820073836d801ce007e007382fa801ce075e0073801d801ce0c1200738141801ce150207328038c13d400e300390038c13a400e3020d0038c0c3400e300710039c2bfc007f003f0039c020c00e70099021b401c6071a00718371801c609d600718304801c612be007183c0801c6007e00718168801c6038e007180e781d4200df06e30037c0f0400df038d0037c007c00df00330037c13d400df096b0037c00e400df05090037c1afc00df05350037c14cc00df04f30037c13bc00df04e50037c14bc00df04eb0037c091400df0a030037c1c8400df07230037c14f400df029f0037c0cdc00df030d0037c14b400df08c70037c22bc00df06490037c255c00df06090037c257c00df05290037c1e0400df02a30037c00fc00df02d10037c071c00df07050037c18e40edd003f81e6800fe010a03d68019c13d40067096b0019c00e4006705090019c14d4006705330019c13940067052f0019c13ac006702690019c081c006702770019c19dc0067081d0019c280c006707210019c1c8c0067056b0019c14f40067029f0019c085c0067052d0019c1924006702a303b84007e0a12001f83718007e0d7e001f800a8007e071a001f81c98007e0de2001f82ff8007e0bf6001f82fb8007e0be6001f82798007e09de001f82758007e003e0033804d800ce011e0033804c800ce010a00338317800ce0d2200338204800ce07960033820b800ce0c520033812e800ce04d20033813a800ce040e0033813b800ce0c0a00338001800ce116e00338122800ce151600338216800ce096a0033809d800ce076600338019800fe00ce003f802781a02003f0509000fc1b8c003f06bf000fc0054003f038d000fc0e4c003f03c1000fc14bc003f0533000fc14c4003f08e9000fc24dc003f0535000fc13cc003f04ef000fc1394003f04eb000fc007c007f08a9001fc27c4007f06d7001fc11fc007f0425001fc2b84007f06c7001fc17ac007f05fd001fc23bc007f04b7001fc0234007f0437001fc258c007f05f9001fc0974007f0269001fc09d4007f0207001fc09dc007f090f001fc19dc007f01d1001fc236c007f0605001fc22dc007f0245001fc280c007f0a0b001fc14f4007f013b001fc0ecc007f056b001fc2484007f0675001fc1d3c007f0559001fc00cc007f03ed001fc013c007f003f0037c019c00df03bd0037c06bc00df0a7d0037c189c00df055d0037c2c1400df086f02964019e0f9a006780cc80302007f0509001fc1b8c007f06bf001fc13cc007f04ef001fc0914007f0033001fc0fb4007f004f001fc27c4007f05fd001fc17e4007f05f5001fc17c4007f05ed001fc0ecc007f08a9001fc17ac007f0adf001fc2ccc007f052f001fc14cc007f0531001fc23a4007f0937001fc282c007f0a03001fc0f04007f0535001fc13c4007f04eb001fc0cec007f0339001fc0cf4007f0ad1001fc1de4007f04ff001fc19fc007f01bb001fc1d84007f075b001fc120c007f0a7f001fc212c007f0a6504b3400ce0e16003380db800ce067a0778800fc0ed4003f0509000fc0e34003f0393000fc1b8c003f03c1000fc1bc4003f05ff000fc17ec003f05f7000fc17cc003f0535000fc13bc003f04ed000fc1394003f052f000fc13ac003f030d000fc007c0067003f0019c272c006700330033c0ef400cf02830033c0db400cf035b0033c0d8c00cf06050033c257c00cf00670037c01ec00df08650037c238c00df062f0037c1c2c00df05610037c17c400df03810037c07e400df01ed0037c01c40be9006783788019e0bfe006782fd8019e0bee006782778019e09da006783188019e079a0067846b8019e0bda006783858019e0ac2006782fa8019e0702006780fc8019e03da0070801fc1b8c007f0609001fc19dc007f0b69001fc2194007f0697020b4007e061a001f82848007e071a001f83718007e0782001f82998007e0a62001f82748007e09ce001f800f800fe0c12003f833b800fe04f6003f8140800fe0506003f8130800fe04be003f857e800fe0ef6003f82e4800fe0e8e003f801f8019e10ca0067834b8105a007f0531001fc1394007f052f001fc2ac4007f075b001fc263c0a59) (ReplayFast.packedGroup 3 0x6bf0037c13cc00df02470037c091400df020d0037c0f0400df001f0037c14fc00df02030037c1c7c00df029b0037c1cfc00df056d0037c0e5400df05350037c13ac00df053d0037c0ea400df03a70037c09b400df00030037c12d400df02610037c181400df02790037c005400df03930037c15ec00df08630037c16e400df00c10037c033400df01630037c00cc00df05f50037c008400df04010037c101c00df03ed0037c288400df04930037c00f4110500338378800ce0bf2003384a6800ce0bfa00338347800ce129e003384f8800ce0dc200338375800ce0206003380ac800ce0df6003380aa81f0a003f0509000fc1b8c003f06bf000fc0e34003f03c1000fc14d4003f0533000fc13cc003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2790058c0984016300150058c0e34016303930058c14d4016304eb0058c01bc0163052b0058c2604016303590058c1c4c01630b070058c0dd4016301c30058c0ec4016305b90058c0304016300cd0058c02b4016300850058c10ec016303e50058c2954086900ad8200802b6080e00ad837680fb200df05090037c13bc00df04ed0037c1b8c00df) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2470058c09140163020d0058c0f040163001f0058c14fc016302030058c1c7c0163029b0058c1cfc016303bd0058c082c016303a70058c09b4016300030058c12d40163) (ReplayFast.packedGroup 0 0x16305090058c13bc016304ed0058c1b8c016306bf0058c13cc0163))))))
def a12 : List (Nat × Nat) := [(15,0x3e417e0b7054824c082031), (25,0x197438a17007e03c012608003501a009e048), (31,0x1e00ae0498240082031), (51,0x30010007f03b01b80bc04101f00f0070020), (55,0xff07e03c01d20bf05b82b41520930488200082031), (56,0x7f83e41e20cf06282c0152093), (57,0x3e41ec0e806603141700b00548290126091), (65,0x1f20e90660314152093), (86,0x11c078027813809804981c007600c), (88,0x10107f83c01d20bf05b82b815a0a90498244082031)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf384c6803ce00f60430805cc06ec017306e3005cc18240173006f005cc007c01730509005cc1afc0173038d005cc0f0401730535005cc13940173052f005cc13ac017304f5005cc02e401e700f10079c169401e7053f0079c172401e700ef0079c272c01e7051d0079c14ac01e707810079c1c140f0d00f18284803c60a6a00f18279803c609de00f18275803c60cae00f1829e803c6048a00f182a381c8201df06e30077c1a9401df00850077c10c401df055f0219402e60c1200b981e0802e60a6a00b98299802e60a5e00b98275802e60a7200b9829d802e601da00b9833f802e60f0200b98324802e605a200b984b6802e6038e00b98151802e60e0a00b98295802e60a5200b9831c81dba004306e30010c18240043006f0010c007c004305090010c0e34004303c10010c14d4004304eb0010c02e4004300b10010c13d4004307770010c213c0043053f0010c1c7c0043053d0010c0b5c004300ed0010c1e04004301cf0010c1c14004307510010c070c004100ed829a803b609d600ed8358803b6043200ed828e803b6126a00ed84c0816ca004306e30010c007c004303c10010c0e34004305090010c02e4004300b10010c13d4004307770010c14fc0043084f0010c1c7c0043056d0010c14d4004304eb0010c14f40043006f0010c14cc0043052f0010c1e24004307570010c008401db09810074400860dc6002181e080086071a00218284800860172002180588008609ea002183bb800860a7e0021829a8008609d600218427800860a7a002181d4800860c120021800f800860e3e0021816b80086072a002181d3800860c0a0021803780086002a002181c9800860a5e00218299800860a620021847480086126e002182798008609da002182d6800860a0a002181c8800860a3a00218001800860f02002180e7800860e7a002181c0800860182002180b180086033200218019800860bea00218010803b611ae00ed8505803b608ea00ed85288120a01d3052b0074c1bfc01d305590388402e6003e00b98037802e6016e00b98371802e60c1200b98284802e60d7e00b9800a802e6071a00b981c9802e6078200b9829a802e60a6200b98279802e609de00b98272802e60a5e00b98275802e6017200e9829f803a6060600e98187803a60c8200e9831a803a60a7a00e98296803a6164a00e98122803a6075200e9818b803a6054600e98105803a6018600e983c3803a6108a00e98073803a60a56096c8073c1b8c01cf06050073c031401cf00d10073c034c01cf00d50073c01ec01cf043f0073c10d401cf08c50073c02fc01cf00650073c057401cf01670033403560dc600d5830280356082e00d5821180356085a00d5820e80356025e0a748069c12e401a704b701fa4034607c600d1803d80f92018b043b0062c01ec085100c3829a8030e09d600c383208030e09e600c382768030e0e0a00c381b48030e0f0200c382d68030e0a0a00c381258030e04920770805cc1824017302dd005cc1424017303c1005cc14d4017304e5005cc14bc017304eb005cc1de401730777005cc272c01730203005cc13fc017304f7005cc14f401730641005cc1d2401730315005cc155401730787005cc1c1401730781005cc1ac40b6500b78371802de0c1200b78284802de071a00b781e0802de0a6a00b78277802de09da00b78272802de0a5e00b78275802de0e1600b780db802de0f4a00b782e1802de052a00b782d1802de053600b783bc802de0eee00b7832b802de09ea00b78058802de139600b78320802de0e9200b7818a81e1a00df001f0037c142400df06e30037c1afc00df00150037c0e3400df03930037c0f0400df06f10037c14d400df04f30037c13bc00df04e90037c139400df052f0037c13ac00df02610037c09b400df02790037c091c00df06050037c182400df00030037c091400df04b50037c080c00df006f005bc02dc017302dd005cc0cac017309cb005cc1d2401730361005cc0d5c017303bd005cc0eac01730541005cc14f401730319005cc0c5c0173067f005cc171401730777005cc13fc01730383005cc164c0173070f005cc1cdc01730381005cc1df4017300c1005cc23b40173070b005cc051c017305f5005cc0e6c017305f9005cc2c64017305fd005cc22e401730069005cc2cc40fbd00b781c6802de0dc600b78297802de0a6600b78298802de11d200b78058802de09ea00b783bb802de06e600b780dd802de036e00b7805b802e613e200b9836b802e6080e00b98231802e6090200b981f6802e60d4a00b98477802e6091600b98355802e6023e00b98027802e60b4a00b9853b802e60c3600b980a681872016f009b005bc0214016f043b005bc1014016f0431005bc0f94016f0151005bc047c016f004f053b402c60d8e00b1820b802c6011e04368037c1b8c00df02610037c182400df038d0037c0f0400df05350037c13ac00df053f0037c175400df00b10037c2c9400df006f005bc1b1c016f0417005bc023c086d006f8371801be0782006f829a801be09d6006f8130801be0c12006f829f801be0baa006f81c6801be164a006f800f801be048e006f835f801be09e6006f8284801be09de006f8122801be0406006f829e801be0e3e006f82b6801be0536006f805a801be0d36006f8105801be0a66006f8297801be00de00b78295802de130200b781a0802de0dfe00b78389802de03860756805ac14cc016b052f005ac0bd4016b0a89005ac0d040ec900b1829a802c609d600b18371802c604c200b18304802c6078200b1829f802c60baa00b1835f802c609e600b18284802c609de00b18123802c6048a00b18101802c60a7a00b18105802c6041a00b1813c802c604da00b1800f802c6071a00b18274802c609da00b18272802c60a5e00b181a5802c6016200b58187802d605ba00b58198802d606c200b581ab802d60b8600b58296802d60b5a00b58151802d60a0a00b583b8802d6104600b5810f802d6106600b583be81cda016300b1005ac1b1c016b0417005ac023c086d) (ReplayFast.packedGroup 3 0x749007bc22d40b6500c382848030e09fe00c382908030e01e200c383c38030e062e00c381518030a01e706e30079c182401e700b10079c0b7401e706050079c005401e7038d0079c0e4c01e703c10079c0e8c01e705a50079c150401e7053f0079c172401e705a10079c1d2401e703910079c0eb401e700d50079c22dc01e707810079c013c01e7013b0079c148401e700c10079c019c01e705bd0079c066401e701670079c270401e706e10079c17f401e708e50079c157c11a900d58371803560c1200d5830280356016200d5816e80356078200d5829f80356071a00d582a0803560e9200d5815f80356058600d582d2803560b4200d58382803560b0a00d5800c80356017e00d5806a803ce0702))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc3829a8030e09d600c383208030e164a00c382978030e0cfe00c3816e8030e037600c381b98030e0a1200c3835f8030e072600c3845b8030e0f0200c380278030e0d6200c38061803de01ee00f9818f803e6108a00f981b4803e60e9200f98069803e60d9200f981d3829da01ef04f3007bc13a401ef04ed007bc16b401ef0505007bc084401ef) (ReplayFast.packedGroup 0 0x30e0dc600c381e08030e0c12))))
def a13 : List (Nat × Nat) := [(16,0x30017e0b705702a41260910440200082031), (55,0xff05f82dc15c0a90498244082031), (88,0x1e00ae056024c082031), (90,0x4001fe0f607703ac1c20d80678330192093), (91,0x3f81f00c005b82b81520990498244082031), (92,0x30017e0b705702b41520930488224082031), (97,0x3f81f00f1072030017e0b705802b81580a904f024c12208904001e4082019), (98,0x3e015c0ac04981e0082031), (104,0x2b81580980498104062018), (105,0xac04e024c08203d), (106,0x3f81ca0c806002b815809f049824410004101f00f0062019), (115,0x7f03e01c00c806002b815809c04c024c10006a02080f8070031), (116,0x8003f41d80eb06e02c015a0a4), (118,0xe283ac1cc0bb05802b4152093), (119,0x3c01980c8057024c082031), (120,0x75039016e0b00548290126036), (121,0x3f81ca0c806002fc1700ae056024c12208003c8104062019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298362800a6078200298343800a607be0029835f800a60a6a00298298800a609e600298277800a609d6002981ed800a601f200298014801460a7a0051831a80146042e0051818c80146048a0051827c8014609f607108014c13ac005309f30014c17b4005305f10014c17d4005305f90014c17f40053094f0014c1bac005306f10014c1b8c00530b190014c18140053013b0014c12d4005305350014c0f640053060d0014c13940053052f0014c1b14005303c10014c1a1c0053032d0014c14ec005303a50014c00a400a3052d0028c0f4400a306df0028c1a3c00a307490028c1b8400a3064b0028c017400a303ab0028c0c8400a301a10028c22140df500298275800a613e6002982f6800a60be2002982fa800a60bf2002982fe800a6129e00298378800a60dc60029858c800a60c0a0029809d800a60a6a002981ec800a60c1a00298362800a60d7e002981e0800a6077e002982ff800a60bf6002982fb800a60be6002982f7800a609e600298277800a6072e0029847f800a6129a002982a3800a601ba00298122800a60c960029802e800a60a16002980cc800a6140a0029802780302002f06e3000bc1afc002f0015000bc0e34002f0393000bc14cc002f0531000bc13cc002f04ef000bc13a4002f04e7000bc1394002f0509000bc007c002f00170014c0974005302690014c09d4005302070014c09dc005306770014c1814005300030014c22dc005302450014c0ecc005306350014c14dc0053053b0014c0cbc005305470014c03c4005308190014c15bc005307790014c13fc005304f50014c0dcc005307030014c1d3c005303770014c0ae4005301d10014c03e4005300290028c15b400a3072b0028c032400a303810028c014401eb004d007ac1934078d00c98371803260c0a00c9807d80326027600c981c6803260a6e00c9807c80326096a00c981e080326018200c98064803d6019e00f580cc803d600ce00f584da803d610ea00f580ad803d601ea00fd807b803f60c9a00fd80fe803f601fa00ff833c803fe119e00ff81ba803fe0fa203dc807ec0abc01fb02f3007ec18f4090500fb8216803ee011a03de8014c12d4005308b70014c1b8c005306050014c0f04005303bf0014c13a40053037b0014c13940053052f0014c14b40053070d0014c06f4005300210014c03cc005300f70014c00f4005300c10014c0334005300cf0014c05dc005305e50014c23dc005309b50014c1f040053013b0014c04e4005303f30014c1214005304890014c10540053042d0014c00a401f7097d04f2403e60b3600f98350816da01ef06f1007bc17fc01ef05fb007bc17dc01ef05f3007bc17bc01ef0a09007bc023407e900f38276803ce09e200f383c5803ce0d3e00f3841a81dfa004304ed0010c13c4004303810010c1e2c0b71001783718005e0de2001782ff8005e002e0021836d800860bea002182fc80086004200f382d1803ce0b4a00f38308803ce0abe06168010c005c0043006f0010c13d40043003f0010c007c004306e30010c1afc0043038d0010c0f04004304f30010c13b4004304e50010c14bc004300f10010c0c64004300210079c09ec01e702830079c2adc01e707010079c2c1c01e705590079c155c01e708150079c1bfc01e706990079c1d3401e702b10079c0a840a590021800b8008600de0021801f80086071a00218371800860d7e0021827a8008601e20021818c8008610760021836d800860bea002182fc800860bfa002184a7800860dd60021800f800860a120021800a800860726002181e0800860a6a002182988008609e6002182778008609ce00218272800860a5e00218275800860c1200218320800860d0e00218592800860e9200218187800860a5a002182ee8008605460021805b80086117e0021831a80086004200f3810680912016f0279005bc0d3c016f06f30165401be0d2e006f84328105a004305f90010c17f40043094f0010c1bac004306d50010c1aac004306e30010c1814004305090010c1afc004303c10010c0efc004306f10010c17fc004305350010c13940043052f0010c13ac004304f50010c1eac0043083b0010c1ddc004307230010c03c4004305c30010c14b4004306110010c255c004303a70010c0e14004303a90010c20cc004300dd0010c000c004306a90010c1b84004304b50010c0304004300eb0010c057400430167043c4005e003e001781c68005e0dc6001781e08005e0a6a001782758005e00de0017800b800860c1200218010802de077a00b782db802de10e200b7832082c92002f006f000bc007c002f0509000bc1b8c002f06bf000bc0e34002f0393000bc0f04002f0535000bc14cc002f04f3000bc13a4002f04ed000bc1394002f052f000bc13ac002f0255000bc09ec002f0281000bc0a0c002f00b3000bc02ec002f025f000bc005c016f05c9005bc22dc016f00b70079c02e401e700b10079c13d401e70af50079c211c01e70b070079c1ddc01e7084f0079c03c401e70ae70079c14b401e708150079c0dd401e7029b0079c0a5c01e709810079c03a401e707e50079c0e7401e707570079c0ddc01e70a850079c0e7c01e700c30079c00f414dd00c381fb8030e010a0400805cc13a4017304e7005cc13940173052f005cc2cdc0173077b005cc1cf4017302e3005cc0ba40a5900b78371802de078200b782e4802de071a00b7829a802de0a6600b78279802de09d200b78273802de09da00b78297802de09d600b7833f802de15ea00b78058802de166e00b78171802de0ef600b78536802de0e7200b783d8802de16be00b78158802de0e6600b7837f802de042200b782d6814120043006f0010c007c004305090010c00540043038d0010c0e4c004306e30010c0f04004305350010c14bc004304eb0010c1824004300b70010c0084017301bb005cc02e4018700b10061c0314018700d10061c0b74018700f30061c19040187067f0061c2c94018700c3007bc1c1401ef0787007bc0c7c01ef0845007bc18f401ef00e7007bc0ea40a79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6e3001dc181400770029001dc005c00770599001dc02540077007f001dc1afc00770015001dc0e3400770393001dc0f04007706f1001dc17fc007705fb001dc17dc00770535001dc13cc007704ef001dc13940077052f001dc13ac0077050d001dc00ec01eb0537007ac0ccc01eb090f007ac091401eb0631007ac235c01eb043f007ac10dc01eb054d007ac17b401eb05f5007ac25cc01eb0975007ac0d8c01eb063f007ac02fc01eb0435007ac10f401eb0323007ac2cc401eb052d007ac10cc01eb0863007ac29cc01eb06d1057d400ee0dc6003b8302800ee0726003b8378800ee0a6a003b8275800ee0192003b846b800ee087e003b821b800ee0bea003b84b9800ee12ea003b81b1800ee007600f5805f803d6086a00f581de803d6087a00f581ca803d60da200f58598803d6129a00f581f2803d6024a00f5825d8271a019303c10064c081c019301d10064c0144019305a30064c1694019305410064c14fc0193066b0352401460a6a00518275801460ad60051829e80146042e074e8014c005c005305990014c024c005300890014c02540053007f0014c1b8c005306bf0014c00540053038d0014c0e4c005303c10014c14d4005304f30014c13bc005304e50014c14bc005304eb0014c0f34005303d70014c0f2c005306c50014c0974005302690014c09d4005302070014c0cb4005306870014c000c005308b70014c00a400a3090f0028c18fc00a30319029e400a609ca00298297800a60dc6) (ReplayFast.packedGroup 0 0x77))))
def a14 : List (Nat × Nat) := [(11,0x17e0b7054824c082031), (16,0x2f013c0980498230082021), (20,0x7f033c17e0b70498240082031), (29,0x3f81f20d0067830017e0b7056824c082031), (40,0xe6072033c1600af056829812608e), (55,0x15c0ac0498240082031), (91,0x8083fc1dc0d0067832818c0bf05b82b8126090), (92,0x100078839018a0c105802b81520a004f024c122088), (97,0x3c015c09c049810406201c), (100,0xe283981a00cf05f82dc1600af056824c122070), (121,0xcc06002f013c09d04c024c12008c), (123,0x2b0138093048010406201c), (124,0xfe07c03901a00cf058024c102041), (125,0x3f815809304801f8082031)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x609001dc2da4007703c1001dc14cc00770531001dc13940077052f001dc14b400770397001dc0b8c00770b01001dc1ce400770585001dc1ec4007702b1001dc19a400770733001dc0c340cf900298378800a611960029821f800a60dc60029845d800a611ae002982fa800a60bf2002982fe800a611d6002982ff800a60bf6002982fb800a60c62002982f6800a6002e00298217800a6078200298304800a604fa0029813d800a60b920029805d800a6050600298140800a6002a002981c6800a60726002981df800a60a6600298298800a609d200298273800a60a5e002983c9800a6116e002983bd800a60e8e00298014800ee082e003b8037800ee0112003b82cc800ee16d2003b805c800ee01a2003b80dd800ee0cfe003b8015800ee0862003b8576800ee01be003b81fb800ee00b6003b8249800ee009207fe8014c1bc4005305ff0014c17ec005305f70014c18c4005308cb0014c1b8c005306090014c02f40053038d0014c0f04005305350014c13ac00530029001dc0f3400770093001dc1664007704f5001dc1b040077053d001dc0c0c0077084f001dc1c840077054d001dc1cbc00770b59001dc2a0400770299038b400a611760029846b800a60bea002982fc800a60bfa00298475800a6129e00298205800a609d600298378800a60bfe002982fd800a60bee00298318800a60bda00298314800a60bd60029829a800a6087200298306800a60782002981bd800a609ca00298297800a606f200298423800a60dfa002981fb800a6086600298296800a60d1e0029844f800a6156200298542800a60c96002981f2800a6086a0029859880162002f038d000bc0e4c002f06e3000bc0f04002f03bf000bc1bc4002f05ff000bc17ec002f05f7000bc14d4002f0533000bc14c4002f04e9000bc139c002f037b000bc1394002f052f000bc13ac002f00170014c16640053007f0014c0254005300890014c024c00530029001dc182400770677001dc232c0077027b001dc09f400770281001dc0a0c007700bb001dc02f400770261001dc097c0077040b001dc10e400770631001dc235c007708bb001dc10fc00770437001dc105c007703cd001dc172400770843001dc22dc0077077b001dc1d1c0077060d001dc17b4007705f5001dc04ec00770629001dc17e4007705eb001dc17f4007706fd001dc253c00770433001dc14b40077068f001dc038c00770ab1001dc2a140077064b001dc2ccc0077005b001dc10d400770b3104ef400a6002e002982cc800a6012600298044800a6012a0029803f800a6002a002981c6800a6072600298371800a607820029829a800a609ca00298297800a609d600298014800ee04c2003b8136800ee04ee003b813c800ee0006003b821b800ee082e003b81e6800ee080a003b816e800ee0656003b83fd800ee087a003b801d803d6139600f58428803d60e6200f5818c803d60dbe00f58438814b2007706e3001dc1814007708bb001dc235c007705f5001dc17e4007705fd001dc2ca4007704b5001dc1bc4007703bd001dc0d6c00770361001dc10ec00770435001dc138400770b31001dc014c00770a61001dc0304007706e9001dc051c0fbd0029800b800a60b3200298044800a6012a0029803f800a6071a00298371800a6078200298299800a60a6200298274800a60052003b8064800ee007600f5820b803d6084a00f58134803d604ea00f58103803d603a200f58196803d60e9e00f58381803d60aaa00f582ad803d60a7200f5829d803d6113200f5831f803d60e9200f5838e803d6052200f5814f803d6059600f5839e803d605fe0744801dc1b8c00770017001dc166400770095001dc00a4007700c9001dc01fc007703c1001dc00ec01eb027b007ac09f401eb0283007ac097401eb05c9007ac2d14086d00c9816e8032605a200c9816b81a9200770029001dc005c00770599001dc02540077007f001dc1b8c007706bf001dc0e3400770531001dc139c0077003b0064c03d4019306350064c032401ff0437007fc209c01ff08c1007fc13e401ff04fb007fc13f401ff00ff0087c168c021f05a50087c10c4021f055f0219403fe0a6a00ff8299803fe0a5e00ff8275803fe0a7a00ff8320803fe0d8200ff818c803fe0f0200ff8398803fe0e2200ff8389803fe0e0a00ff82ac803fe038e00ff80e1803fe0f0e00ff83ab8233a01eb003b007ac1b8c01eb0605007ac00a401eb0017007ac166401eb0095007ac01fc01eb06bf007ac005401eb038d007ac0e4c01eb03c1007ac14bc01eb0533007ac14c401eb08e9007ac24dc01eb04eb007ac14dc01eb03a5007ac03e401eb00f5007fc09a401ff0275007fc000c01ff08b7007fc12d401ff00ff0087c27c4021f06d70087c282c021f05fd0087c23bc021f09210087c1a2c021f013b0087c17e4021f01830087c17d4021f07cb0087c17c4021f01990087c17b4021f00c10087c0e04021f004d0087c210c13d900ff8103803fe065e00ff80e8803fe0e9e00ff829d803fe0a6e00ff8279803fe09da00ff807e803fe0dbe00ff84d2803fe10b600ff8190803fe044200ff810e803fe048200ff82d68141201fb04e5007ec14bc01fb052d007ec071c01fb084d007ec1ce401fb01bf02bc403d60a6e00f58371803d6078200f58272803d60a5e00f5821b803d6065200f5807a803f60a5a00fd8191803f6038e00fd83a4803f60a8e00fd82a4803f6118200fd827c803f609f60712807ac1b8c01eb0605007ac10fc01eb08bb007ac235c01eb05f5007ac17e401eb05fd007ac23ac01eb094f007ac0ca401eb06f1007ac17fc01eb05fb007ac17dc01eb0631007ac17b401eb0535007ac10e401eb060d007ac102c01eb043b007ac0e9401eb053b007ac14dc01eb03c1007ac0efc01eb037b007ac139401eb052f007ac13ac01eb0395007ac15b401eb06df007ac253401eb09cb007ac1d2401eb068f007ac038c01eb0321007ac192c01eb0787007ac10f401eb0863007ac275401eb0705007ac229401eb0afb007ac063c00b5) (ReplayFast.packedGroup 3 0x4581bd8011609ca004582978011606f2004584238011607ee00458022803d60a5a00f581cb803d6160206fc8022c10bc008b00030022c1264008b06f10022c232c008b043f0022c1b8c008b08bb0022c235c008b05f50022c17e4008b05fd0022c23ac008b094f0022c14d4008b04390022c1834008b040b0022c1824008b03c10022c0efc008b03950022c227c008b094d0022c0f94008b068f0022c038c008b064b0022c011401eb08b9007ac1fb401eb043b007ac017401eb016b007ac063401eb0197007ac273401eb0a35007ac200c0ce100b981c6802e609ce00b9820b802e600de00b98044802e60b3200b9801d802e6037600b98187802e610be00b983bc802e60a9a081e801dc1b8c0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5350014c13940053052f0014c18c4005300290022c0964008b00b90022c011401eb03cd007ac01b401eb0093007ac2d6401eb0599007ac2aec01eb04f5007ac2adc01eb0959007ac0c8401eb0145029640116081600458275801160de2004582ff801160bf6004582fb801160c62004582f6801160c52004582f5801160dc600458304801160782) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6090014c09f40053027b0014c1724005300bd0014c02ec005302830014c0a04005300170014c00540053038d0014c0e4c005306f10014c17fc005305fb0014c17dc0053) (ReplayFast.packedGroup 0 0x5306e30014c0f040053))))))
def a15 : List (Nat × Nat) := [(11,0xbf05b824c082031), (20,0xfe078833817e0ae049810406202e), (29,0x10007f03c41c80ce06402c01520a004f824c122041), (100,0x38a0d1067824c122070), (126,0x3c41c80d006403141600ad054024c12208e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2580128045e05ce011780898045e0b320117804a8045e0142011782248045e08e6011785108045e07da011781bf8045e007a0a568089c0e34022707770089c012c022705030089c21bc0227010f0089c023c022704190089c0f8c0227042d0089c108c022706e502144043e0a5e010f82998043e0a62010f84748043e126e010f82248043e1416010f81f68043e08ea010f837281202014300950050c0224014304010050c210c0849002583718009607820025814a80096052e0025814c800960c120025844f800960ada002581c6800960e32002583a18009600760025801280286022600a18025802860b3200a1804a80286012603d68025c13d40eed0047835e8011e013204488012c0e74004b05330012c14bc004b037f0012c1d54004b08f10012c28cc004b00250023c0334008f06bd0023c1124008f068d0225400ee078a003b804c80fb2004b003d0012c1b8c004b06090012c02ec004b00b30012c124c004b0a330012c00ac004b0a530012c011c004b004b0012c1edc004b087f0012c009407a500298371800a6078200298304800a604fa0029813d800a60b9200298141800a605020029800b800a6071a002981c9800a60a6a00298299800a60a6200298275800a60052003b8131800ee04ae003b835c800ee116e003b83a3800ee0006003b801d802860ada00a1844f8028601fe00a180878028601420117808b8047606fe011d801e804760236011d81728047608e2011d82368047614ae0446808dc17240237072f008dc2d8c02370731008dc0c3c02370a49036f4045e0dc6011782b68045e071a011781e08045e0a66011782978045e02260117808a8045e07fe011781728045e0f1a011785ad81d52022b0533008ac13b4022b052f008ac13c4022b078b008ac16ac022b00af008ac1cbc022b0b5b008ac0a6c022b05d902e2402be054200af8172802be0e9a00af819081fa2014306e30050c18240143089f0050c0f040143038d0050c03fc0143010f0050c1724014304ed0050c13c4014303a10050c0284015f003d0057c02bc022b0113008ac0454022f078b008bc1fa4022f0321008bc2d6c022f02a103a640456071a01158371804560782011582bd8045609d6011581e38045607fa0115851580456012601158086804560dca011582cc804560806011583d58045605320b628089c2c9c01ed00af8371802be0c1200af805e802be017600af8378802be0bfe00af82fd802be0bee00af8276802be09e200af8222802be0c6600af8227802be0d7a00af81fc802be027600af800e802be021a00af82f6802be012600af83c5802be164e00af80578044e0b32011381ba8044e0f560113809e8044e06e607d08050c1b8c014306090050c227c014303c10050c0e34014300ff0050c043c0143056d0050c02f4014300bb0050c02cc014306f10050c17fc014305fb0050c17dc014300a10089c1114022706330089c113c022706bd0089c110c0227013b0089c17b4022708090089c0234022700770089c050c022704190089c02bc07f1010f81c68043e0dc6010f81e08043e078a010f80498043e011a010f82cc8043e07c6010f81878043e0f56010f814c81cba014306e30050c0f040143038d0050c03fc0143056d0050c1824014300bd0050c02cc014300a10087c024c021f008d0087c1664021f030f0087c1cbc021f02990087c1eac021f0b270087c107c021f00f70087c295c084100a18015802860dc600a181e080286077e00a181bd8028607a600a181e48028607b200a181ef8028607a200a1809d8028610fe00a183478028601c200a1807180286020200a180508043e014a010f84568043e13be010f851b8043e031208bc807fc172401ff02e9007fc217c01ff0b15007fc1cbc01ff0b63007fc29240dbd003b845b800ee09d6003b829a800ee0dc6003b81e0800ee0b92003b835c800ee0c12003b805e800ee077e003b8378800ee0bfe003b82fd800ee0bee003b82f9800ee0bde003b8272800ee0a5e003b8296800ee15da003b801d803fe112a00ff8428803fe150200ff816f803fe169200ff82cc803fe012600ff81e3803fe07a600ff81ef803fe0d7a00ff81e7803fe07aa00ff8502803fe007a00ff809d80126023609d6801dc14bc007706e3001dc0f04007705c9001dc13940077052d001dc13ac00770535001dc1ae40077038d001dc13cc007704ed001dc00ec009305990024c1604009300890024c024c009305050024c0f2c009302e30024c25a400930b5b040a400ee0dc6003b8304800ee0a5e003b81e0800ee09ca003b8296800ee15da003b805e800ee0176003b81c6800ee0de2003b82ff800ee0bf6003b82fb800ee0be6003b82f7800ee0a6a003b8273800ee09d6003b8536800ee0732003b8171800ee056a003b816f800ee01f6003b807b800ee10da003b8433800ee007a003b8395800ee007600498046801260d7a004981ea8012607b6004983728281200770609001dc1bc4007705ff001dc17ec007705f7001dc17cc007704ed001dc13ac0077062f001dc1084007703cb001dc108c00770429001dc02fc0077001d001dc2b940ba100298371800a6078200298304800a604fa0029813d800a60b920029805d800a6050600298140800a6002e0029800a800a6071a002981df800a60de2002982ff800a60bf6002982fb800a60be60029829a800a609ca00298297800a609d600298014800ee00f6003b803f800ee0b32003b805c800ee0a5a003b8576800ee01ea003b81fa800ee0832003b8432800ee0c5e003b8204800ee085a003b8210800ee083a003b85b4800ee0076004983148012612920049806f801260b760049845b801260bd600498249801261666004983ff80126027600498024828ba01eb04f5007ac2a0401eb0895007ac2aec12b100b9803f802e60b3200b981c6802e60dc600b981e0802e609ce00b98187802e6008a00b98432802e6037600b9842f802e60ef200b982a68207a008b030f0022c1eac008b09f70022c2ae4008b02990022c15340e5d) (ReplayFast.packedGroup 3 0x5330087c1d1c021f08b70087c1ac4021f07930087c227c021f056d0087c0e34021f03c10087c045c021f05990087c06ec021f07e50087c08a4021f07790087c215c021f03110087c0a6c021f07350087c043c0223008f0088c1064022303e30088c107c0223042d0088c108c022304290088c04440dc9010f82bd8043e09d6010f82398043e1442010f80878047602020474808bc1b8c022f0609008bc227c022f056d008bc15ec022f04eb008bc0254022f00a1008bc1124022f0473008bc2884022f03ed008bc0dfc022f003d052b400960a6200258299800960e8e0025845b800960dc60025830480096113e002582b6800960782002582bd8009609d6002581cc8009605320025814b80096052a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe3805e8038e017600e381e08038e077e00e381bd8038e013200e381e98038e079200e381ec8038e07be00e381e88038e027600e380ad8038e0d1e00e380708038e01c6010f80818043e115a010f84ef81f22004b03930012c0054004b00170012c1b8c004b06090012c09ec004b027d0012c0a04004b02830012c00a4004b00250087c14c4021f) (ReplayFast.packedGroup 0 0xe383718038e0c12))))
def a16 : List (Nat × Nat) := [(18,0x1fc0ce06482fc13c0930488104076031), (20,0x3f81e20ce05f824c082031), (29,0x3c01300930480104062018), (34,0x4001e20c906283041700b605802b815a0a9), (35,0x3c016c093048010406c031), (36,0x4f026010006102f012408a03e01b807c034019), (37,0x1d00b805802b4152088), (80,0x78028012609102080c405201c), (87,0x4001e20ee06883241600ad050027412608d), (92,0x4001e20c906082e016c0ae049810406202f), (113,0x3f819c0cc04982400e204101f00c403e016), (122,0x2000f2078839019a0c506082f01700b605802b815a0a9), (127,0x2000f1077032418a0bc05c02c0126091), (137,0x10007f03c01d00e006c03241700b60548260126088028010406201f), (138,0x2000f107703901bc0cc06483141780b0056828013a093), (141,0x2000f107703401920c505e02e0160093)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd805e8037e045200df81138037e13ee00df83918037e12b200df814f814b2017b00b3005ec1664017b04f5005ec1b8c017b03c1005ec09f4017b027b005ec1724017b001d005ec0e34017b0535005ec13ac017b00bd006fc037c01eb004b007ac1c8c01eb084f007ac0a4401eb0225007ac14f401eb0aa3007ac154c156d00df83718037e0ada00df81e08037e0a6600df82748037e053e00df81498037e13ee00df85518037e044a00df831b8037e0aa60ab6805ec1b8c017b03c1005ec0e34017b001d005ec0a04017b027d005ec09ec017b05c9005ec02cc017b0599005ec02f401bf0257006fc13b401bf04f3006fc13d401bf0505006fc00a401bf0283006fc14d401bf0533006fc139c01bf04e5006fc14bc01bf04eb006fc14b401bf0959006fc2a5401bf0225006fc14f401bf0819006fc27dc01bf0723006fc191c01bf0307006fc1cac01bf0aa3006fc205401bf0af9006fc0a9c160900bd8272802f60a5e00bd80e8802f60fca00bd839c802f6038e052c8059c1b8c016703c10059c0e340167001d0059c09ec0167027d0059c0a0c016700a50059c00a4016703bf0059c0f0c016702810059c005c0167007f0059c0254016700890059c024c016704490059c10dc016704250059c0f5c016702630059c095c016700c90059c0744016700a10059c22dc016700030059c1cf4016707390059c0dd4016701c70059c1a940167089f0059c0a4c016703ed0059c0b140167039f032e402960b9200a5829a8029609e600a582768029609ca00a582978029609d600a585a280296166e00a58016802960c8200a58343802960b0200a585ad802960b5a05048014c1b8c005303c10014c09f40053027b0014c1724005302830014c0074005300170014c0e34005305350014c13cc005304ed0014c13940053052f0014c13ac005302650014c096c005305d50014c009400530b250014c2d140053002d0014c1a1c005305810014c2d6c005305ad028240076002e001d81c6800760dc6001d81e0800760a6a001d82748007609ce001d8272800760a5e001d8275800760c12001d813d8007604fa001d8140800760506001d82e480076003a00298132800a604b600298133800a60ef600298012800a60b9e002980148029600de00a58051802960b3200a5807a80296008a052c8051c01fc0147009301e6400a60b9200298272800a60a5e0029807f800a60a5a002983d8800a605c607308012c1b8c004b03c10012c00fc004b00b10012c055c004b05990012c01fc004b0095021b400760dc6001d81e0800760c12001d813e8007604f6001d82e480076017a001d805d800760506001d814080076002e001d81c980076077e001d8297800760a66001d82988007611d2001d849b800760a6a001d81bd8007609ca001d801480076003a002582968009615da002580128028e089200a384f88028e0dae00a384548028e082600a385058028e08fe00a382398028e08c600a382008028e0bfa00a3856f8028e11de00a384908028e0bd600a3830a8028e01b600a382fc8028e0bea00a3805180296116e00a5809d80296166600a584ad80296031e00a583e6802960f9600a585678029602d600a581db802960c0200a58240802960aba06b48051c13a4014702590051c098c0147003f0051c02c4014708d70051c2bcc0147007f02cc40096005200258371800960782002583048009604fa0025813d800960b920025800b80096012a002582cc80096004a00a3812c8028e04c600a3801f8028e02ae00b08012c0254004b05990012c0214004b00990012c023c004b06e30012c1824004b02810012c14bc004b03c10012c09f4004b027b0012c1724004b04e50012c0074004b052d0012c2bb4004b00290012c02ec004b00b30012c005c004b038d0012c0e4c004b03bf0012c22dc004b00250051c0f34014700470051c0f1c014703cb0051c0f4c014703df0051c0f3c014702570051c13d40147013b0051c037c014700030051c2564014708ad0051c12640147003d0051c0e24014709b50051c029401450025845b80096012a002582cc80096011e00258371800960c1200258140800960a5e002581e08009604fa0025813d800960b920025827280096003a002582968009615da002580148009601760025800b80096071a002581c98009616d2002580128040e04ae010380018040e020a010380e38040a020b041d0082c10b4020b04210082c0fd4020b04190082c0f8c020b013b052c4040e10a6010385408040e044e07388012c1b8c004b06090012c0e34004b03c10012c13a4004b04e70012c02c4004b077b0012c071c004b0a81039c400760052001d8371800760c12001d805e800760176001d8059800760506001d814080076071a001d81e0800760de2001d8299800760a62001d82748007609ce001d82b680076113e001d800e8009600060025812c8009604ae0025845b800960ef6002583a380096007e002580588009615620025832f80096108e002585428009606ea0025806180096004a010380428040e11960103821f8040e0866010381f28040e086a0103809d8040e020601058249824ba004b052f0012c14cc004b05310012c23a4004b09370012c15ec004b04eb0012c282c004b04730012c2884004b03ed0012c11d4004b013b0012c124c004b01010497400760052001d8371800760782001d83048007604fa001d813d800760b92001d800b800760d62001d800e8009604c60025801f800960162002580ab800960b320025803f80096012a0436800ec1b8c003b0609000ec0a04003b089f000ec15b4003b0029000ec02f4003b00bb000ec005c003b0393000ec0f04003b03bf000ec14bc003b0533000ec14c4003b08e9000ec24dc003b057b000ec0dec003b04eb000ec22dc003b0025000ec00ec003b0047000ec00ac003b00e3000ec27c4003b06d7000ec0f5c003b0413000ec282c003b047f000ec11cc003b0a21000ec23bc003b0921000ec04ec003b090d000ec0074020b00e10082c041413bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8581c980216017a0085801f80216004a0085812c80216116e0085805d80216038e008580428037e06ee0738805dc00fc0177038d005dc1b8c017703c1005dc139c0177052f005dc03bc01770ae3005dc2c4c103d00858371802160782008581c680216014a0085801f8021616d20085827a802160b92008581df8021607860085805d802160a6a0085827580216038e0085857a8021612da0085842a802160c8e0085818380216054e008581648021613ee0085857e80216073e008581c28021607360085806f80216010a00f58224803d6138603ec806fc10bc01bf09c301f2402f6016600bd82cc802f609ea00bd8371802f6078200bd813e802f604f600bd82e4802f6071a00bd8272802f60a5e) (ReplayFast.packedGroup 2 0x10b00b30042c1664010b06e30042c0f04010b027d0042c09ec010b05c90042c0e34010b04e50042c14bc010b0085005ec2a04017b052d005ec0a64017b02970025402160166008582cc8021609ea00858371802160782008581c680216003a0085813d8021604fa0085814180216014a00858014802160b920085814080216002e))))
def a17 : List (Nat × Nat) := [(14,0xce05f824c082031), (18,0xf007203041740b6057024c082031), (20,0x1fe0c105f824c082031), (66,0x3b81820bf056824c082031), (81,0x15c0930480104062029), (82,0x100078833c18a0c105e02e0160093), (89,0x3b81820bf0498104062029), (93,0x3c01c80cc06082d815c0a9052024c082031)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12780148049e0c0a0127800b8049e071a012781c98049e0782012782988049e09de012782738049e09da012782978049e02220127829d8049e05460127818d8049e0bba012781658049e073e012780848049e0f1e012784158049e0e0a012780f08049e01be0127839e8049e0e72012782b08049e0562012783ad8049e0dfe012782ac8049e0e9e012781068049e0ece012782db8049e024a012780478049e0802012782318049e07da0127802f82632024b00d30092c1b8c024b06050092c1074024b06a70092c263407c50111829a8044609d201118275804460a7a01118381804460402074e8084c2114021302d10084c0d4c021303550084c0444021302b10084c0acc0dfd00d9805e80366016600d9800e80366071a00d9837180366078200d9829a803660a6600d982758036609ea00d985008036601b20109829580426064a010984ac804260e260109811380426042e0109815880426055a01098154804260a7a0109837f804260c8e0109840c8042606a602ca806cc0364021300bd0084c2804021300030084c13d4021306e30084c15b4021300b30084c00a4021306050084c00740213038d0084c0e4c021303c10084c1bc4021305ff0084c17ec021305f70084c17cc021305ef0084c14d4021305330084c14c4021304e70084c1394021304eb0084c0474021305010084c14a4021301250084c14f4021305dd0084c1924021302170084c0a8c021307730084c1dc4021302b10084c0ab40213081d0084c0d4c021303510084c165c021302cb0084c0ddc021302290084c1c8c021307210084c1cac0213071f0084c23e40213076b0084c0e6c021301270084c0264021303cf0084c281c021303c70084c0f54021301090095c01340257003d0095c04c40257009b02e84049e0802012781eb8049e0906012782038049e08ea0127801e8049e02520a468092c02f4024b00b30092c00a4024b001d0092c005c024b00150092c0e34024b03930092c14cc024b04e70092c1394024b053b0092c0804024b084f0092c205c024b07210092c1cac024b03070092c151c024b08610092c0494024f078f0093c048c024f01d30093c0e240e9d012582cb804960eca0125817a804960e5208668091c011c024700030091c12d40247052f0091c14cc024705310091c23a4024709370091c0484024700990091c282c024704630091c120c024704810091c044c024704e10091c05ac02470175043e4048600060121824c8048607be012181e78048607ba012181ed80486153e012182708048602d6012180ba821f2023b04f5008ec14d4023b04f3008ec13b4023b052f008ec13ac023b0505008ec2564023b0815008ec085c023b0225008ec14f4023b0307039040366017a00d985008036609ea00d98371803660ada00d9805980366003a00d981c68036609e600d982768036603a200d9816880366038e00d98087803660a7600d98100803660e9e00d9839080366071200d98183803660a8e00d9806c80476064a011d8110804760b5a0504806cc0e3401b3001d006cc074401b30751006cc0dcc01b30739006cc06fc01b30381006cc000c01b304b5006cc13d401b306e3006cc00a401b30605006cc005c01b30015006cc0e4c01b3057b006cc14cc01b304eb006cc217401b30855006cc14ac01b30817006cc218401b300c1006cc032c01b300d9008ec05dc023b0199008ec0444023b078f008ec1c14023b0113008ec045c023b0489008ec28ac023b03f3008ec223c08f9011783718045e017e011780ad8045e1472011782268045e090e011782348045e110203f08089c000c0227052f0089c14cc022705310089c23a4022709370089c112402270a0b0089c120c02270499054f4044603a20111839c804460702011182cb804460eca0111817a8190a021f01c70087c0744021f05350087c13ac021f00510087c1924021f022503b9402f6016600bd8014802f6003a00bd800b802f6071a00bd8371802f6078200bd829a802f60a6200bd8274802f609ce00bd8297802f609d600bd801f802f6016200bd805d802f6037600bd833f802f605a200bd80e3802f6017a010f828e8043e0f22010f83ca8043e05f2010f80e78043e020a010f829e8043e0bba010f815180b2a020b04f50082c14ec020b06470082c2084020b02cb0082c0a9c0ee500bd80e3802f609ce00bd805d802f6036e00bd80dd802f609ea00bd829a802f60a6200bd8279802f609d200bd8276802f60a5e00bd8275802f60a0a00bd84b6802f610a600bd8581802f60a7600bd82d6802f6104200bd8183802f6049a00bd8390802f60a9e00bd82e9802f60eb600bd8382802f60f2e00bd817a81d92017704f5005dc215c0177084f040f402ce005200b3800e802ce002e00b381c6802ce0dc600b381e0802ce0a6a00b38273802ce0a5e00b38275802ce0baa00b382b5802ce0f2200b3801f802ce016200b3828e802ce09ea00b38059802ee0cfe00bb842b802ee109e081e8059c13d4016705350059c13ac0167096d0059c291410a50029800e800a6002e002981c6800a60dc6002981e0800a60a6a00298275800a604f60029813e800a60506002982e4800a6014a00298014802ce0ad600b3801f802ce016200b38042802ce0b3200b3827a802ce157600b38509802ea010b007f0042c0254086d00298371800a60782002981c6800a6003a0029813d800a604fa00298141800a6014a00298014802160b920085814080216002e008582988021609d200858273802160a5e00858059802160b3200858042802f6016200bd8131802f604ae00bd845b802f6020600bd80e8802f6017a0105839e804160e72010583f2804160cfe01058154804161546010582ee804160a7601058100804160e06074e805ec1b8c017b03c1005ec1394017b052f005ec02f4020b02d102964040e01ea010381eb8040e011a0424807ac023c01eb009901e54037e08ea00df80478108a017b0399005ec1b8c017b03c1005ec227c017b0299005ec0a5c017b02d3005ec0a540225) (ReplayFast.packedGroup 3 0x8e90096c24dc025b05350096c29fc025b06e30096c15b4025b06050096c0e34025b04f30096c13b4025b05ad0096c1414025b02090096c2644025b05c30096c0e04025b00c10096c033c025b01990096c04ac025b008f0096c10b4025b04190096c003407c5012b8297804ae0a66012b8298804ae11d2012b849b804ae0892012b8505804ae001a03ec8093c0074024f00bd0093c0364024f01030093c0744024f00b30093c0e34024f06e30093c14d4024f04f30093c13c4024f04eb0093c049c025706b10095c177c0257021b0095c1484025702010095c093c02570343029e4049e01b2012780818049e108a012780698049e003a012781688049e017a012780e88049e0dc6012782b68049e0166))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd82ee800360546000d82ac800360596000d83a78003606a6000d853f80036103a000d8137800360496000d845b800360e8a000d84178003601a6000d8096800361062000d82dc800360182000d8067800360332000d809580036011e000d8216800360832000d800680f8a025b01030096c20bc025b00d30096c14bc025b05330096c14c4025b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd8059800360052000d830280036002e000d800a80036071a000d81c9800360a5e000d8299800360a62000d847480036126e000d829a8003609ce000d8275800360a7a) (ReplayFast.packedGroup 0 0x36076e000d800e800360206000d81688003603a2000d8371800360ada))))))
def a18 : List (Nat × Nat) := [(6,0x1f80fb07803981c80cd05f82e015e0ac054824c082031), (20,0xc105f824c082031), (66,0x1e00ae0498104062029), (89,0xf0077839017e0b8054824c082031), (93,0xb805b02c015c0ad0548244110086), (94,0x2000f007202fc1700ae054824c082031), (108,0x4001e00e406682fc1700ad054824c082031), (111,0x3c01c00ac0498180082031), (122,0x15809304801c4082031), (129,0x1e00ac0498240082031), (130,0x77039c1bc0d0067833418a0ba05c02c015c0ad054823811808a), (132,0x2000ff07e83b81be0cf06683141800bf05802bc126091), (135,0x3981c80cf06682fc1600af0568290126091), (136,0x1dc0ea07202e81600af05602a412608e), (137,0x4e81fc0fc07802e816c09303800f807802a), (139,0x2fc17807e03e01c00c805b026012607f038813c08203b), (142,0x3f01c80cd05f82f01700b005782b4152093), (144,0x1fc0fc07c0320174093048020007c03c01c00dc054010), (145,0x3f81f80f807803201740b6049824010004101f00e006202a), (146,0x64030015809c04c024c10006102f010407c02c), (147,0x4001fa0f0072033417e0b8054824c082031), (149,0x5f823c0fe078033c16c09804982000f4070027810407c01f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f802f80fea009b035504154010600520041800e80106002e0041800a80106071a004181c9801060dc6004181e0801060a6a00418272801060a5e004182758010601660041805e8010601b20041829680106020e0041827a80106024e0041800180106026a0041802080136027a004d8114801360402004d829e80136009a013f8388804fe026e013f82a9804fe0106013f8555804fe0096013f81aa804fe0532013f814980b2a009b01070026c14bc009b06e30026c0f04009b04e50026c14b4009b038d0026c1404009b004d009fc020c027f086f009fc0a740095013d8391804f6053e07208026c12d4009b01070026c14ac009b08610026c14bc009b06e30026c0f04009b04e50026c14b4009b05970026c14a4009b00d70026c0304009b038d0026c14d4009b05330026c13bc009b04ed0026c13ac009b074f0026c0e14009b02010026c14f4009b03a90026c0134027b013d009fc19fc027f00e5009fc012c027f029b009fc1cfc027f0a8903be404f60132013d8023804f6013603da8072c19fc01cb02d7039e4035e070200d784fd816e201370499004dc14d4013704eb004dc14f4013703a9004dc14bc013706e3004dc0f04013704e5004dc14b401370395004dc0efc013700d7004dc061401370a43004dc027c013704cb004dc137c0137016d004dc18340137009b0072c253c01cb06e10072c1bac01cb068f0072c135c01cb00e5009ec1bec027b03fb009ec1fd413f9009b829a8026e09d6009b829e8026e0752009b81e08026e077e009b82998026e0a62009b82978026e11de009b84a58026e14f6009b84348026e01c2009b80aa8026e110e009b846f8026e0c3206228026c12d4009b06e30026c14bc009b05330026c14c4009b08e90026c1124009b09f10026c1b5c009b04070026c1004009b04810026c1264009b08ef0026c1a2c009b004d004dc05b4013700c1004dc035c013d004181c680106017a00418297801060dc6004181e08010609ca0041806c801060a5a0041800e80106020e0041809a80106024e004180018010609ea004180598010600520041830280106002e0041800a80106072600418299801060a620041847480106126e004182bd801060a6a00418275801060f1e004180e9801060e9e004181c28010604020041829e801061056004181d48010615560041809b801060a5600418294801060082009b82248026e1416009b85108026e0906009b833181202008304b50020c14bc008306e30020c0f04008304e50020c14b4008303950020c18140083038d0020c0efc008305330020c14c4008304eb0020c026c008300990020c04e40083067f0020c0b5c008307050020c1d440083073d0020c012c008303750020c0e04008301ed0020c0e9c008300c10020c0334008300d70020c058c008300330020c17d4008305f10020c2364008305ed0020c290c008309ed0020c25240083002f0020c124c008308cd0020c1ecc00830041009ec1304027b09fd009ec237c027b094b009ec188c027b09310469404e6008e013981ef804e607a2013981ee804e60cc603da809bc14d4026f04f3009bc13b4026f052f009bc13ac026f0505009bc1c44026f0981040a404d609ea0135829a804d609d60135810b804d6044a0135829e804d6061207208099c2064026703450099c0d1c01d10127827a8049e09e6012782768049e09e2012783588049e04360127828e8049e1082012781278049e0b66012781a281412020f052f0083c1b8c020f03c10083c1394020f052d0083c0e34020f04e90083c040c020f01d10083c19fc020f02d70083c1cf4020f07510083c07240e1d00d9805e80366016600d9837180366005200d9830280366003a00d9800b80366002a00d981c680366072600d981e0803660a5e00d98299803660a6200d9847480366126e00d9829a8036609e600d982738036609e200d98275803660ada00d9806c8041e0206010780e88041e05a2010780938041e001a01078083804ce0d6201338138804ce0bbe01338137804ce04360133853f804ce04020133845b804ce049e0133829e804ce0bba01338415804ce0a02013381c8804ce0546013383b8804ce059601338159804ce0f62013381cf804ce0e8a01338446804ce07020133817e804ce0182013383b5804ce02ee013380cc804ce025e01338047804ce085a0133820c804ce083a01338214804ce110203e28097c0f04025f03bf0097c14bc025f05330097c14c4025f08e90097c24dc025f037b0097c1124025f09f10097c1b5c025f04130097c282c025f04630097c120c025f08ef0097c2484025f00db05674041e003a010780818041e05a2010780e88041e0dc6010782b68041e0166010780148041e0c0a0107800b8041e002a010781c68041e0726010782978041e0a66010782988041e11d20107849b8041e0a6a010782778041e09ce010782768041e0006010780888041e096a0107829d8041e0546010782ee8041e0596010781cf8041e020e012f853f804be0f1e012f8382804be03c2012f806f804be0e72012f82b0804be038a012f8092804be011e012f8231804be07da012f8200804be00ae098c8083c040c020f01d10083c0b44020f05310083c1b8c020f056d0083c139c020f053b0083c1774020f02a30083c0b2c020f039f0083c12d4020f06050083c13bc020f04ed0083c165c020f0b1b0083c037c020f012d0083c1c2c020f05610083c0e6c020f03810083c07e4020f01070097c026c025f010b0097c1994025f014703ef4041e0dc6010784f88041e1152010782318041e0906010782038041e08020107856f8041e0bd601078083804be0362012f801e804be166605d08096c1b8c025b06050096c04b4025f04630097c0fb4025f04830097c25e4025f01b104c6404b60dc6012d8302804b60af6012d8275804b60136012d8047804b61446012d820e804b607c6012d802982632001b001d0006c040c001b01d10006c02cc001b038d0006c14cc001b000d0096c14ec025b02010096c177c102d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3181e0800c6077e003182bd800c609d600318510800c601c200318297800c600be00318272800c60a5a0031829a800c60a6600318298800c611d20031849b800c608fe0031830a800c6002e00318224800c6003a0031800a800c60726003181bd800c6073e003181aa800c605ea0031823a800c6020200318029800c614e600318300800c613060031834d800c6018200318067800c6028e003183e3800c60f920031847b800c60fbe00318021800c6098e00318018824f200bf05a3002fc16940d4900418371801060082005f82d18017e0b4a005f83528017e01de005f80478017e00be0099820f802660abe041c802fc0e3400bf06e3002fc0f0400bf0545002fc14fc00bf0777002fc026400bf06c5002fc06dc00bf0373002fc1c8400bf022b002fc08a400bf0225002fc172400bf0391002fc169400bf04e9002fc14cc00bf0539002fc18dc00bf0531002fc168c00bf04e7002fc14dc00bf05dd002fc150400bf03a3002fc00a400bf0605002fc007400bf0017002fc005400bf0393002fc14bc00bf051d002fc14ac00bf0529002fc1dcc00bf0003002fc167c00bf0755002fc076400bf01d7002fc0b2c00bf039f002fc013400bf0073002fc19f400bf0019002fc042c00bf005f005ec165c017b05b9005ec1994017b0a73005ec032c017b046f005ec117c017b03eb005ec047c1525005f83718017e0c0a005f85458017e0b42005f80bf8017e1472005f80cc8017e0342005f83328017e144e) (ReplayFast.packedGroup 1 0xc61152003182f5800c60dc600318014800c60c0a003184f8800c615be00318599800c6096a))))
def a19 : List (Nat × Nat) := [(6,0xfc07d83c01c80cd05f82e015e0ac054824c082031), (24,0x7f83c01be0cc05f82e012607002080ec06201f), (32,0x8003c017e0b8054824c082031), (38,0x1ee0e606f835817e0b6), (47,0x1c50780394126070), (77,0x14107e03981c80cc05b027012608003c81c408203e01d80e006e026), (107,0x32417009e04e024c082021), (114,0x3901a80cf066032418a0b0054828012208e), (131,0x1e00e4067833015e0ac054824c082031), (147,0xe282fc1760b805782b4152093), (150,0x1f80f0064030015809e04c024c0c205e02080f8078031), (151,0x1c50bf03f81f80f006402d8126080038017809e01f), (153,0x2000fe07e83ec1ea0da05d02c015a0a4), (154,0x1c80c905f82e01600af05682ac152093), (155,0x1f00e607202f01700b005682a8148093), (156,0xfe07e03e01e00cc05b024c12004f02080ec062010), (158,0x32418a0b805802a414c0a4)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb84f9803ae0bda00eb82f8803ae0bea00eb82fc803ae0bfa00eb81ef803ae11d6013e8035c0f6c00d7008d02144015e0062005781898015e074e005781de8015e0dc6005780148015e0c0a0057800e8015e002e0057800a8015e071a005781c98015e0782005781df8015e0a5e005782998015e0a62005784748015e0a6a005782738015e09ca005782758015e00d60057825b8015e00f6005780448015e0b32005781878015e0606005782968015e0a7a005782ee8015e0752005781518015e017a0057804e8015e03a2005781658015e073e005781a78015e01d6005782338015e07de005782258015e0daa005782448015e01ba005783458015e1242005780b88015e00ce005781c08015e00ae010b839c8042e038a04028075c14bc01d706e30075c0f0401d704e50075c14b401d703a70075c0ef401d706050075c0efc01d700d90075c03ac021700dd0085c042c028305ed00a0c17c4028305f500a0c17e4028305fd00a0c253c028306e100a0c1bac028308bf009fc253c027f06eb009fc0c4c027f03a7009fc0ef4027f0535009fc13ac027f015d009fc278c027f07cd009fc1384027f019f009fc1bec027f0759009fc0da4027f0119045c4042e09d6010b84a48042e023e010b83ac8042e02ee010b80608042e0702010b857d8042e038a07388075c14bc01d706e30075c0f0401d704e50075c14b401d703970075c181401d706f10075c17fc01d705350075c13ac01d706110075c119401d7046b0075c110401d7094b0075c17d401d7060d0075c253c01d705f10075c1bac01d705ed0075c03ac021704e10085c138c021706fb0085c192c021708450085c2bec00cd00eb8378803ae0bfe00eb8308803ae0bea00eb82f8803ae0bda00eb81f4803ae09d600eb84d0803ae14aa00eb80bb803ae08c200eb8060803ae105e0afa806cc0f0401b303bf006cc032c01b300dd006cc27ac01b3016b02354032e019600d9846c80366089e00d982fa8036602ce00d982fc803660dc205fc8065c05ac0197016d0369402760dc6009d806280276085e009d821880276118a009d80b680272017b01b702e1402760de2009d82ff802760bf6009d82fb802760c62009d82f68027609d6009d806880276023e009d83ac8027602ee009d80608027615f6009d803280276105e04348035c00c400d703130035c0e9c00d703bd0035c1b8c00d700290035c181400d700170035c1bc400d705ff0035c17ec00d705f70035c17cc00d705350035c13ac00d708e30035c18bc00d706910035c102400d704270035c106400d704290035c17c400d706290035c183400d705f50035c17e400d705fd0035c253c00d700350035c18c400d7007f0035c191400d705990035c0c3c00d703030035c107400d70a7b0035c01ac013b00eb004ec05b4013b0a5b004ec0e6c013b011f004ec1c2c0d0100358471800d60be2003582fa800d60bf2003582fe800d6129e0035829a800d6084e00358306800d6081200358275800d60de2003582ff800d60bf6003582fb800d60be600358317800d60c5200358189800d608520035800b800d6083200358371800d60d22003581d3800d6077a00358014800d60c0a0035800e800d6002a003581c6800d60726003581e0800d60a6200358277800d609d200358273800d609da003580e8800d60082003582b6800d601320035829e800d60e3a003582ee800d614f600358151800d602da00358165800d6073e003581a7800d6085a00358325800d60f9a003585a6800d613c6003580ca800d6033e003581c0800d609360035804e800d60eb2003582b0800d6006a0680804cc14ec01330549004cc1d3c013305df03814010609d200418272801060a5e0041829680106053e0041839e801060ea2004180e481c3a0063001d0018c005c0063038d0018c1b8c006303c10018c14d4006304e50018c14bc006304eb0018c00c4008309cb0020c21c4008306410020c1a1c00830b250020c1cc4008305990020c01fc008300890020c024c008300950020c105c008303cb0020c0744008100958272802560a5e009581918025606320095836f814b2008305350020c13a4008304e70020c13940083052f0020c13ac00830b410020c14f4008306df0020c15240083052d0020c1d3c008305df0020c0c8c0e050031800e800c6071a00318371800c60082003182cc800c6012a00318044800c6012600318042800c6084a003181eb800c603a200318064800c60062009982b680266038e009983a8802660e72009980df815e20063038d0018c005c0063001d0018c0104006305990018c0214006300950018c0224006304250018c024c006303d70018c0744006306e30018c017c006300430018c14ec006304eb0018c14d40063056b0018c27c4006305fd0018c17e4006305f50018c17c4006305ed0018c0324006308ef0018c1b5c006304490018c00a4006306050018c0054006303930018c0f040063052f0018c14cc006305310018c23a4006309370018c15ec006304f30018c13a4006304e50018c13c40063052d0018c28840063028f0018c18dc006302cb0018c0e7c00630031004cc282c01330921004cc023c013306b1004cc25540133021b004cc1474013305df004cc093c01330745004cc153c0133081b004cc229401330acd004cc1c24013305b7004cc120401330401004cc2bec0133016b004cc12e400cd008f804a8023e0a5e008f82998023e0a62008f84748023e126e008f85058023e073e008f84f88023e0bfa008f82fc8023e0bea008f82f88023e0bda008f800e8023e010a008f80498023e07ae008f80e88023e0112008f82128023e0dc6008f80148023e0c0a008f800b8023e071a008f82758023e0006008f83c78023e096a008f83828023e03c2008f823a8023e1086008f84fd8023e0cbe008f80508023e0202008f80d78023e15f6008f81f68023e06ea008f8249824ba0063001d0018c09c4006305970018c000c0063003102034010e09ce0043841280142007b0401001ec00f414ad) (ReplayFast.packedGroup 3 0x30f0075c0c0c01d705fd0075c14b401d7041d0075c14f401d705dd0075c253c01d702a30075c29ec01d7016d0075c037401d7042d0075c23ac027d00dd81a580376069e00dd83b880376044e02ca806dc0cc401b706e3006dc00a401b70605006dc007401b70017006dc005401b7038d006dc0e4c01b703c1006dc0efc01b70535006dc14c401b704e7006dc139401b7052f006dc13ac01b70089006dc023401b70599006dc1af401b709f3006dc0c3c01b70303006dc17b401b7052d006dc0f3c01b7053d006dc177401b705f1006dc036c01bb00dd0075c0ea401d702a30075c17d401d705f90075c17f401d706e10075c05b401d700eb0085c0d2c0217034f0085c1dc4021702270165403ae09d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x605002bc007400af0017002bc005400af038d002bc0e4c00af03c1002bc1bc400af0535002bc14c400af04e7002bc139400af052f002bc13ac00af0331002bc0c4c00af00570075c01bc01d7006b0075c036c01d708e30075c1a4401d704270075c106401d703cb0075c17c401d7060d0075c024c01d705f50075c166401d705f90075c2c6401d7) (ReplayFast.packedGroup 0 0x2bc00c400af06e3002bc00a400af))))
def a20 : List (Nat × Nat) := [(24,0x2000bf05c024c082031), (26,0x2020f107703a41c80d005f82bc158093048810406202c), (30,0x3c0138093038013c09a04101d80dc03e019), (32,0x1d20e4068033018a0b0056024c12208e), (33,0x1cc0e406782d81600af05682a012608e), (43,0x3c41dc0e9072034017e0b8056024c082031), (53,0x3e015809304801e0082031), (71,0x7f03c01be0c905f82e81700930268104062029), (74,0x3c41da0e9072031415a093), (76,0x7703a41ce0b005782b011c08a), (78,0x3e019a0c806002d815c0ac04c024c12208003501a008203e01e00e006202e), (94,0x3e01900b80548264126091), (101,0x3f816c09303c81dc0d4064), (108,0xe283f81900b604981e40ee06a), (109,0x2020f107703a41c80d005f82bc12609003c810406202d), (110,0x4041fe0ee07603ac1a00cf065031817e0af)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5781c88015e03da0057806a80342004f038d0013c1b8c004f03c10013c009c00af0541002bc14fc0e91002780188009e077a002780148009e003a0027800b8009e071a002781c98009e0dc6002781e08009e0a62002782748009e09ca002782978009e00ae002783a48009e064e00278013801ee005e007b8044801ee0f0e007b803d80336116a00cd8046803360f2200cd83cb803360bea00cd8358803360b6600cd80e7803360bf200cd828080336072200cd828f803360bfa00cd845c80336019a00cf82968033e0b9600cf83878033e105600cf83a88033e053a07688066c0234019b05f50066c17e4019b05fd0066c1bc4019b06e30066c2c64019b06050066c01a4019b038d0066c0f04019b03970066c1ec4019b094d0066c0e04019b01ed0066c263401a1007b83a4801ee0782007b8273801ee09ca007b80e8801ee00f600cd83c780336019a00cf80f68033e03ce00cf8067803ee0ada00fb818b803ee056600fb8088803ee0d5a07508067c13a4019f04e70067c1394019f052f0067c1c54019f070f0067c2d04019f067f03a84033603a200cd82738033609ca00cd8297803360f6200cd8296803360e2a00cd807282d0200f701d1003dc1d2400f703c1003dc14cc00f70531003dc139c00f706b1003dc09bc00f7021b003dc287c00f705b3003dc1d1400f704ff003dc01ec019b0b410066c2094019b07150066c1544019b02a70165402260e920089819380226078200898273802260e0a008983cb802260f1e008980e8802260d620089810d80226143e008982d98022609fe0089803d80226168200898412802260e2a008982a880226054e008983d88022605fe02ca803dc14d400f7052f003dc13ac00f70777003dc080400f7067f003dc0c5c0a79002f8193800be0756002f81de800be0dc6002f8014800be0c0a002f800a800be0726002f8378800be0bfe002f82fd800be0bee002f82f9800be09d2002f81ad800be069e002f81b0800be0112002f8062800be116a002f8046800be0bea002f82fc800be1632002f82fe800be129e002f845c800be0dd6002f8034800be1662002f837d800be0976002f8270800be005e007b8001801ee04e6007b82d9801ee0a3e007b8066801ee0c62007b803d8033e0c5e00cf81fa8033e015200cf80948033e0b1e00cf80c281952019b008d0066c17d4019b05f90066c17f4019b094f0066c1bac019b06fb0066c12ec019b06f10066c1b8c019b0b190066c1814019b08b90066c01a4019b03bf0066c17b4019b08e30066c01ec019b00a90066c0304019b03f70066c0334019f00cf007dc1ff400b5002f8014800be003a002f800b800be002a002f81c9800be0dc6002f8358800be005e00fb83ca803ee070200fb80e781612011b05f10046c235c011b007b04714022600520089800e80226002a008981c680226072600898371802260782008982748022609ca008982978022603a200898138802260b2e0089800180226011a008982fa802260be20089847180226011200fb82cc803ee022200fb818b803ee0a5a00fb8072803ee0cfe00fb83a8803ee0392070e8046c0eac011b06e30046c1814011b03c10046c1bc4011b04e50046c14bc011b05f90046c2c64011b05fd0046c253c011b08b90046c1bac011b00690046c2cc4011b06fb0046c1b54011b002f0046c0e04011b00530046c0194011b07b10046c1cf4011b06f70046c1a04011b01b90296400be1172002f825a800be0182002f8531800be028e002f837481f7a004f00310013c0e34004f00570013c1d24004f03270013c0ef4004f06e30013c00a4004f06050013c0074004f00150013c0e4c004f03c10013c1bc4004f057b0013c13ac004f006f0013c03ac004f05990013c00bc004f00710013c09c4004f05970013c0d84004f006b0013c000c004f04b50013c0384004f008d0013c009c01f708e3007dc10ac01f70a23007dc108c01f700c1007dc17c401f7010d007dc04c401f70147007dc17d401f70a73007dc0244129900e18371803860c0a00e18378803860bfe00e182fd803860bee00e182f9803860bde00e182758038613e600e181ee80386140e00e181ea803860bda00e180988038600a600e182f880386018200e182fa80386028e00e18598803860fe600e183ef803860232094c8017c005c005f013f0017c03ac005f05990017c01bc005f00310017c0e34005f00570017c1d24005f03270017c0eac005f03bd0017c1b8c005f00290017c1814005f001d0017c0054005f03930017c0f04005f03bf0017c1bc4005f05ff0017c17ec005f05f70017c17cc005f05ef0017c14d4005f04eb0017c03ec005f010b0017c15b4005f07150017c0ea4005f01410017c0f2c005f09f30017c0f64005f03dd0017c0f44005f04b70017c17b4005f060d0017c1a3c005f00e10017c17c4005f05f50017c17e4005f05fd0017c253c005f08eb0017c1b84005f064b0017c1adc005f01710017c1f34005f09fd0017c019c005f01950017c0e04005f09fb0017c2814005f06a90017c00bc028706f500a1c28dc000501418371805060ada014181de805060c0a014181e080506077e01418378805060bfe014182fd805060bee014182f9805060a6601418298805060a5e0141827580506011a014180138050612be01418471805060c5e014182048050608520141821580506083e014183c3805060be20141831480506097601418070805060cc201418453805060bea01418340805060182014180be805060bf2014180bb8050611ba014182fe8050613460624809fc1af4027f008d020c4027e02d6009f824c8027a021707490085c14d4021704e70085c13940217052f0085c13ac0217052d0085c0c5c021702af0085c0acc021702a70085c14f4021702010085c1c84021707790085c13fc0217072b0085c19e40217010b009fc0af4027f05df00884042e0402010b82988042e0eea010b84168042e0676010b84998042e0ae2010b83948042e03be010b80f080b2a01d700890075c024c0795) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x170044c0074011300290044c009c011300570044c00c4011303bd0044c1814011303bf0044c1bc4011305ff0044c17ec011305f70044c17cc011305ef0044c14d4011304f30044c139c011304ed0044c13940113052f0044c13ac011307910044c1e5c011306b10044c1474011300890066c0cc4019b03270066c0c8c019b03190066c16cc019b052d0066c14f4019b02230066c0874019b028f0066c1a7c019b05050066c0ec4019b08150066c0cd4019b07ed0066c257c019b033f0066c216c019b07410066c20a4019b01bd0066c19fc019b0a050066c1aa4019b03d10066c266c019b03c70066c0f54019b03dd0066c0f7c019b04930066c0404019b0aaf0526402260dc600898358802260a6a00898275802260c82008981c680226078200898272802260a5e008983a480226011200cd8051803360b3200cd848480336061e052c8044c14d4011304eb0044c1904011307490044c18fc0113051d0044c13cc011304f10044c1c14011301cf0044c1e1c0113007b0044c1b7c011302190044c0d0c049d007b829a801ee09ca007b8297801ee09d6007b8296801ee121200fc802bc150400af053f002bc172400af066b002bc1d2400af051d002bc0cac0f21002780188009e077a002783718009e0052002783028009e003a0027800b8009e0726002781e08009e0a6a002782758009e004e005783208015e0656005781968015e05860057815f8015e0b46005782e48015e00de005783cb8015e0b0a) (ReplayFast.packedGroup 0 0x44c1b8c011303c10044c0e340113))))
def a21 : List (Nat × Nat) := [(19,0x78834017e0b8056024c082031), (23,0x10107f83c41dc0ed072034017e0ac0498244082031), (43,0x7883941a00cf062830017e0b805b02c015a093), (61,0x7883901a00cf06403141760b0056824c12208e), (68,0xfe078834017e0b8057024c082031), (70,0x63405702b0082031), (79,0x13605b01fc0f203e01d80e006e026), (112,0xfc070030013c09304802000f204101f00f0070010), (117,0x1580930480104062029), (159,0x2d8158093048010406c031)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1010539401fe061e007f81808010a000f00530003c09bc000f00030003c12d4000f001d0003c074c000f05970003c14d4000f04eb0003c1b8c000f03c10003c0e34000f00170003c00a4000f00270003c015c000f06410003c00c4000f03bd0003c0054000f03930003c14cc000f04e50003c14bc000f052d0003c23fc000f03230003c0e9c000f03130003c01fc000f05c30003c001c018303690060c20f40183081d0060c1aa4018300c1006ac05dc01ab00cf006ac024c01ab0599006ac13d401ab0303006ac1c8c01ab053d006ac089401ab02a303b84033e0d7a00cf81ee8033e07be00cf81ed8033e141a03ce8003c170c000f026f0003c000c000f04b50003c0074000f05970003c00c4000f03bd0003c00a4000f038d0003c0e4c000f06f10003c17fc000f05fb0003c17dc000f05f30003c17bc000f07870003c14ac000f00890003c1664000f00930003c0f54000f03db0003c2814000f03cf0003c001c019f011f0067c019414ed0089827a802260e460089811281c4200ff057d003fc083400ff030300284014e003a0053829a8014e09d6005383718014e0782005381c68014e002e005380148014e004e0053802b8014e0c82005380188014e002a005381c98014e0a66005382798014e09da005382728014e0a5e005380448014e06b6005381a58014e069e005381b08014e06ae005382d68014e00a6007f8001801fe0f2a007f825a801fe00fe00cf80518033e0db600cf82cc8033e0bea00cf827a8033e0bf200cf82828033e0bfa00cf82948033e129e00cf845c8033e0c7200cf83758033e0df600cf8067803560a5a00d58191803560c7a00d5829e80356054600d5848d80356043e07708067c1bc4019f06e30067c1814019f0b310067c2c64019f05f90067c17f4019f00690067c0e54019f09ff0067c2534019f06a90539401fe0a6a007f8275801fe0c82007f81c6801fe0dc6007f81e0801fe0a66007f8277801fe09d2007f8297801fe09e2007f80e7801fe0e4a007f80f6801fe03ce007f831c801fe019a007f82b6801fe00fe00cf83a48033e063200cf829e8033e0c6e00cf814780b2a00ff03a7003fc0c3c00ff0599003fc01fc019f043d0067c10d4019f043b0067c0f94019f04e1052a403360a6a00cd8272803360a5e00cd8275803360a5a00cd807e80336064600cd80e3803360c7a00cd848d814f200a706e30029c0f0400a7038d0029c005c00a7001d0029c00a400a700270029c015c00a700310029c022400a703570029c0d6c00a705ad0029c0d8400a7034b0029c14d400a704eb0029c190400a703bd0029c181400a706f10029c14c400a704f30029c13b400a7052f0029c13c400a706b10029c147400a702730029c093c00a705050029c086400a704f50029c087400a7053d0029c166400a707490029c0c0400a7007f0029c028c00a7075d0029c235c00a704350029c10c400a7043b0029c101400a7070b0029c17d400a70b310029c04c400a700530066c297c07c9) (ReplayFast.packedGroup 3 0x5330060c13a4018303270060c0c640183053d0060c18dc0183028f0060c01940183078f0060c0d340183034f0060c216c018302290165401960d620065810d801960a3a05b28003c014c000f001d0003c14d4000f04eb0003c1b8c000f03c10003c0e34000f00170003c00a4000f00270003c015c000f06410003c00c4000f06050003c0054000f03930003c1bc4000f05ff0003c17ec000f05f70003c17cc000f05ef0003c14cc000f04e90003c165c000f01d30003c001c00cb056d0032c01fc00cb066b0032c0c9c00cb03190032c14f400cb06370032c0a3c00cb02cb0032c0e7c00cb05db0032c0bdc00cb01e10032c257c00cb09fb0032c0f5400cb03dd0032c281400cb03d10032c01940183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b83a4800ae0dbe002b8187800ae053e002b8148800ae0536002b803f800ae042e002b82cc800ae0e7e002b81bb800ae0576002b8049800ae0ee2002b806e800ae0d7a002b81ef800ae07b6002b8502800ae140e002b81db800ae02d6002b8027800ae005600d5809d803560bd200d580c781f220183056d0060c14d4018304eb0060c19040183) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b802b800ae0c82002b8018800ae077a002b8302800ae0726002b8378800ae0bfe002b82fd800ae0bee002b82f9800ae0bde002b8277800ae09da002b8060800ae0c7e) (ReplayFast.packedGroup 0 0xae004e))))))
def a22 : List (Nat × Nat) := [(3,0xf106802fc17009f0498240082031), (21,0x7141e40f1068033c1920c506002fc1700b605802bc14409e0498240082031), (41,0x78834017e0b8057024c082031), (50,0xe283f01da0bf05d82bc15a093), (63,0x3c41d20e4067832416c0b005782b412608e), (68,0xec05f82f01700b005782b4152088), (96,0x7142020f107683901a00cf064830017e0b605782b413c093), (102,0x7883901b80d0067832018a0b0056824c12208e), (103,0x17807f03f01f00c805b024c120010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1467 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1467 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1467 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1467 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1467 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1467 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1467 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1467 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1467 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1467 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1467 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1467 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1467 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1467 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1467 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1467 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1467 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1467 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1467 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1467 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1467 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1467 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1467 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1467 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1467 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1467 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1467 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1467 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1467 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1467 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1467 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1467 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1467 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1467 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1467 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1467 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1467 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1467 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1467 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1467 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1467 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1467 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1467 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1467 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1467 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1467 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1467 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1467 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1467 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1467 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1467 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1467 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1467 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1467 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1467 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1467 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1467 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1467 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1467 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1467 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1467 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1467 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1467 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1467 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1467 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1467 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1467 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1467 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1467 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1467 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1467 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1467 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1467 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1467 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1467 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1467 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1467 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1467 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1467 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1467 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1467 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1467 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1467 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1467 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1467 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1467 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1467 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1467 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1467 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1467 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1467 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1467 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1467 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1467 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1467 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1467 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1467 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1467 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1467 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1467 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1467 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1467 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1467 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1467 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1467 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1467 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1467 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1467 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1467 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1467 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1467 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1467 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1467 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1467 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1467 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1467 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1467 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1467 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1467 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1467 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1467 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1467 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1467 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1467 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1467 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1467 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1467 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1467 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1467 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1467 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1467 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1467 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1467 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1467 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1467 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1467 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1467 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1467 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1467 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1467 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 34, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1467 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8994) : outRef i%2≠0 → outRef i/2<1467 ∧ newAt (outRef i/2)=i := by
  by_cases he0_70 : i<4480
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
    · by_cases he35_52 : i<3328
      · by_cases he35_43 : i<2752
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
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
        · by_cases he43_47 : i<3008
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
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
      · by_cases he52_61 : i<3904
        · by_cases he52_56 : i<3584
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
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
            · by_cases he58_59 : i<3776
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
        · by_cases he61_65 : i<4160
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
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
  · by_cases he70_105 : i<6720
    · by_cases he70_87 : i<5568
      · by_cases he70_78 : i<4992
        · by_cases he70_74 : i<4736
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
      · by_cases he87_96 : i<6144
        · by_cases he87_91 : i<5824
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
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
              · by_cases he94_95 : i<6080
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
        · by_cases he96_100 : i<6400
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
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
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
    · by_cases he105_123 : i<7872
      · by_cases he105_114 : i<7296
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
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
      · by_cases he123_132 : i<8448
        · by_cases he123_127 : i<8128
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
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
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
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
        · by_cases he132_136 : i<8704
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8994 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8994 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8994 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8994 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8994 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8994 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8994 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8994 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8994 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8994 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8994 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8994 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8994 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8994 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8994 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8994 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8994 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8994 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8994 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8994 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8994 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8994 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 59, newAt (1408+i.val)<8994 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1467) : newAt i<8994 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := newPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := newPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
        · have h := newPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
