import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3cec5d017c4f44175904f1798f2b90323fd8f8a3a58ff23e18e9106a0d30fa40ac4fae0ac0fa60ab4fa58f823be8e8ce65396ce66061ce5f0618e5d0614e5c15ec911159092815a8ad416388fd8f4a3a227289c38e807b71eb07a81e9c2190d1c3380cc422208e022b08902230570157 else 0x2c7169a5f28975260c97458bc98025cc97f58b460e18506135bf460d589562418416925a456fa0fcd71a576169d0d54354590d642092018d57395cd56cc11756b811400055a4309d1313090c2e44d8c254b58c2944ba4198ffe3e4268cf8f26b64188ffa3a64ba8779390478e1de85ec) else (if page < 3 then 0x627e48691f2452907e4058f223ae4bcd2f54bf17a84bd12fe621647b9192428907a41490123ea8f1e3ad45457295cad72d5ca172a629d07a41e50865a99085421189a3dccf723df16373dc4f793de1635917a42f904e4038f6e3c68eb17563110c413108c435c5e38a5f68b132c7569c else (if page < 4 then 0x7389ec972b5cac7d11cc1728df79733dca67cc9b9d6e81f067c3df087995ce06ac9ab67041c0c6e5dba56e65b946afdabe60d5839637583660ed8df647648b922a48891fa43390ae421905e3ed8ec2489921e47d90ca42a9082416901a3ec8f7a3c98ebd7db513d7de4fdd402501d7d2 else 0x701573d5cf174b5ce57455ce97485ced74a6ed5bb4894624f89362906b7dade8929add6b7224289055c2570152954715187f35fce8571fcf7f461587f4e15a8836183849df9a84bdf8c86121cc84b13bf4ec12a94aa9d2a743e0b07435d1d83f1d1c74221257481d0a8291d1a83d1bb0))) else (if page < 8 then (if page < 6 then 0x62b989361017f65f857d35f097ac5e597645a9d63952a545248451744224f7d3770d3627749881f2875d187c4340d6424f88c223188d223388da32e88e235f885a1de8d2e18a864a2fd858a3488d5613b8b4a0c68a362c97d5e2af7bbdeee8a15eed8bd5d3a74e5d3389f627c74da2a5 else (if page < 7 then 0x2ab0aa52a60a8529d8a682968a3c28aca1623948e0236c8d623408c622b88a5224c87e21bc8592120835202c6e91b986e11b6c6c61af86b41ab46a31a6068b19f466e1978546150c53f14ec533149c51314244e8135c4c812dc49111dc44788f95976555946649d924641d902639d8bb else 0x4e4138c4e253854df13684d853534a312884a1128049ed26f493524048d110e442910544050fa43bd0d0431d0b842ad09a410d03f40e903640c102640490073fecfec3f84fd03c50f103c34f063bfceeb3b88ed23b14eb73a40bf22f9cbd02edcb9e2e30b7e2dacb5a2d18abb2ad4ab0)) else (if page < 9 then 0x2c350702c193cd41ac96d3d989614b489683d8c75c38a07535140e234d18e224cad2264889221387c10b386474909e815d05500ec0a524c764a990c63418cd63258c4608981a605180f602568b5a1d68359fd67959b96195859613583d60b580d5ee53e94ef53a54e2534d4bd52d5392 else (if page < 10 then 0x805de5f794de6273620248076227588e028809e026809629a8c3e2f6895e2568955d7a8bde2e566a5f4b7d4610384021c87b99ed986d9ee582da17e78b5e4579121b3805a0097fedffa78e1dba6cbda5667a579261b98ff63c18ec63acfb9626d88056d95b527709da5f315b256c57a9 else 0x6bd000f4b191134124f1d54ad3c3300cc0260c976f5e7cac623b987661f58625f1d7c65e1168e00b18dc626161c63a58ea54b94c793264c893064c092fe4bd92f24bb92ea4b992e24b792da4b592d12dc4f55fc00b0da1f8a79d7d75e49a75468c13447e27b78b91a5335519980b1ffd)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x80ba274824208a822d9568a860ec6de203965a596665a20f26a3142c4c360106571e1d1371d7851914164c95b6e89499597f060c15a849a59315e4766b8c107a19a132765bf8659dcb215519626d9e0590bcdb7665ae14550adb4b189d0556d8a4c3546d8bc311d50b25e118573d1aff else (if page < 13 then 0x51ad46c0e303910f203c746a174e46bd1ab46b03d906cc2c607206f76f107116f3e1a17f262d30731b5a6811c5a6a59a956dde07e6e221b286b57d47c0e31f7a35e8c07d57af7c9da686fde2d485403207f31aab6a21a6f699db4769aa154854a1aa655da82881a2078825be46561a94 else 0x4af9a8982f21c0894e10f0a24170744122429393fc69ddd056d31cb63dbd50e548831d7c65b7385e21c56bbdaf08705a1668522e473e1d4c0bb4901252cb081c3119e7ebd1a01c2d07b0bb81c6082d3215f9d43550b4a780f340475d34cdb33581ee37ec1f007b43174c753240cac19e)) else (if page < 15 then 0x412cf1f5e1952d4f152c8445561e00207f03a4d7fe08f0239089854e6575ced80aded164d855a78d89235dae0215dca0386a48bd550be02a2c78afe60423047291ea701ed5194aa173f37cc6fe5099ee838c50590bd42e53cbd50837853173934e4c1e7879d39541513e7c71430c5076 else (if page < 16 then 0x5cc182f5cd5fae807dc57802147901757118530f1c016d9355c2600104c9a930c91ecb14ad72f2e9125265097320e11ec67d00ed506e8070072601b7dfe0187a0a0296384f7a4fe991a260422f15213fb6dc8e9c08484ab712d2103d15209801120861d176d30fd09e6190ac723bd690 else 0x380c96a3cb53be462c1102311289609906480717336d8c5ba726519115d40f24b95a710f54df12bfcad037fc70850c1c6575254d76d38e6e3edcd385db8fd4467459680dc09d2bc15f057c582450d05fa1c1866006751390b9c680154c36838f18f87161f7e102601a7e0e006803e00d))) else (if page < 20 then (if page < 18 then 0x41054f32eb10b615a20933c2120f7ff9cf57131c4a654cf2e8b3090265501f96a5d5054bb449320349f51fc911052fd0d23c6570472b9918547911264660235e4c0600b3cdfa0f303995094ca57578e2c30f10540a59c640b68df406d039a0ea42f70f9c3b7259c37306c551207c5fbc else (if page < 19 then 0x32f0f250da5d5474b1d4b8215d5d0d9036d06f01b907f03630e3831507883d006b0b0306ec1c11c0c35a16081a41d80de50db08fc30750511618c2817b91377571e96547582d6facadc46109ab0608bdb2a8d8071605433351856337ac30646a952549592f81c592f01724b176060beb else 0xb3109f7eed79915b01b554258725c1861506b470504752ba336969b89ddf9d4c7a02d15d0566014c35e0d8836554816ff5e612910f101fe0f50fbf86f9e1f7af43c273ec11e8bc201173f420639c200b017c3764630e8039e9fff75c031e4f3831f463518e333111a253d70b3e40e78)) else (if page < 21 then 0x7eb00560130631454e2034ee8dfc37b945f6a4482280093bb061131b18594623d511a36f0dcef4e685f361d5ec260b1f377a0df35468931a4699cd95c0d5ef518d2b74474c9544818a9334d71e517805a60b863301f409c455105e73ba2f2612452a754970089c07a107a857d0b38e42 else (if page < 22 then 0x60dc61e7b3c4db23a1f4780888370cfc98701f097960f097b25f097a0e0d5800bb1be56f25ca87339cf6105dcf10c31f2072e1f2e7149a6b4f51f2d69c9a74727a0158029ffc7141f845e7614773493117cd1bc772e5fb0850dceb0165ca10c2cad1730dcf372adc561259c533ca8ded else 0x934861754006087aa05ed54349f84eb9e9264b95c68511c4d181dece1ce11982c508e9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x333d51b93d24f493d24f47bc24f493d1ead93d24f46a1551a5d2e4f444f1f6051758ba93d18452c1a4f493d24f493d0554752a4f43104f9159c0e5f3d064f493d152893d24f493d20405d324f493d24f493d1ea693d183d1c1a4f460cdea9017455b655c00015b5eaa80fc70565548f1 else 0x63164f493d24f45cf64f474564f493d24f44860a7e93d24f493d037093d24f493d24f493d171673264f493d09635ad440e07ee4f471cd8be93d24f4742e4f480b64f493d24f493d113893d121293d09883f6a4f493d173c7a7ce8f6eb64f41420f31807e4f43d0095f93d24f493d24f4) else (if page < 3 then 0x27a4f493d24f493d24f493d24f493d0f3093d24f493d1cca018a4f4017a4f493d24f493d24f493d24f475314e25d1d95693d24f493d24f4031a4f493d24f416424f493d24f493d24f480ca4f493d24f425324f493d24f493d24f493d24f457d15114f164f471c24f493d24f493d24f4 else (if page < 4 then 0x93d24f493d24f493d24f445024f493d24f493d24f493d24f493d24f4414a4f493d24f493d24f493d24f493d24f493d00af93d24f493d1ccb93d24f493d24f493d24f493d24f43cae4f493d24f45d2a4f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d204d else 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f403224f493d24f493d24f493d113293d0f2893d24f493d24f4))) else (if page < 8 then (if page < 6 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f40f9e4f493d24f493d24f493d24f493d24f493d24f493d24f4 else (if page < 7 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4)) else (if page < 9 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else (if page < 10 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else (if page < 13 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4)) else (if page < 15 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else (if page < 16 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4))) else (if page < 20 then (if page < 18 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else (if page < 19 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4)) else (if page < 21 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else (if page < 22 then 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4 else 0x93d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f493d24f4)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0xe203101680a7101680a4023c406202f008f101880bc053880bc052011e203101780b7101780b4023880bc05a0299784b65e12997847e5e1119684a65a11f968447881b406202dc405a02b006e202f01680af580bc05600bd603b01780afb01780ac017ac05e02d015de02d015802fb01780b40572908fca423329088fe037017809f101780a404f9c06e02f013e7014809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809f08084032011c202100e8066100e80640238404201f00cc201f00c80470808403e01d8403e01d008c201f00e80663e11d8f8446d80ec03e01bec03e01d00dc642235c06e01f00bd701b806402f5c03e01900bee01f00c805e100880340133405a01d006cd016804401b6807402200d84032011004c9014806401324052011004c900c80440134806402200992029004801e48044012007,0xa300a0209d509a70979094c091e08f108c408ae08980882086c08560840082a07fc07cf07a207740746071906eb06be0691067b0665064f062205f505c70599056b053e051004e304b60488045a042d03ff03d203a40377034a0334031e02f002c302ad027f0251022301f601c9019b016d0140011300e500b70089005c002e0000) else (0xfa05d02d8077e81740b604dfa06102e816fc8164092019f206102c806708164092019f206102c8127c81640ae019b20570248067081640ae019c205902b812708144092011e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781370817c0a204fa701b80bc050027812808c00ecf037817c09f9e05f027811fe81b40ba04dda04d0228036e813408a00dd604f026812ed813c09a04bd204902280267812408e007ce04f024811eb813c092047c5032815408b8a04d0228017140aa04d022e2812408a005c5032812408b8a0550248117f80fc05e01ffe03f01b80bff01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc03ff80ec06e02f9d84be761299d847e740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a6e12f9b84a66e111fe07701f80de6c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00e006e032013005b880c405a011,0xca40c760c480c1a0bec0bbe0b900b620b340b060ad80aaa0a7c0a4e0a2009f209c409960968093a090c08de08b0084c081d07ee07c0079207640736070806da06ac067e0650062105f205c3059405650536050804da04ad047f0451042403f603c9039c03860370035a02f60292022e0218020201ec01be015a00f60092002e0000)) else (if page < 3 then (0x7f03e81ec0d7790b8de42c3790a4de425f79094de423379088f7033815c06ffc0ee05701bff03b819c06ffc0ee06702bf903b815c06ffc0f207701bff03c81dc0cf710b0dc429f7109bdc425f71096dc42537108fdc423371088ff037813c05ffc0de067027ff03781ac09ffc0e206f027f1037819c09fc40de06b027c081f40e206dfa06d02680b7881b409a02dfa07103680b7e81c40da04dfa06d03580b7881b40d602dfa07103681afc81a4092029e206902480a7c81c40d2029f207103481274819c092029f206903380a7881a40ce029e20690338126c214db084eec212db084a6c211db08466c21118103081640a3fc0be04f00fdf02b813c03f7c0b604f00fe102f813c03ffc0c205f027d7421b0207d0308177e817409a01dfa06102e8077e81840ba04d,0x943091508ff08e908d308bd08a70891087b084d081f07f107c30795076707390723070d06f706e106cb06b5069f068906730645061705e905bb058d055f0530050204d404a60478044a041c03ee03c0039203640336030802da02ac027e02680252023c0226021001fa01e401b501870159012b00fd00cf00b9008a005c002e0000) else (if page < 4 then (0x708304142091e10608284133c20a104c824704142099048f0830414209dc105082741234209d04c8247841820a104fe0828413e091a104f8264123820a104f827674136095046d0827413608da104f8274137b60bb04f826f6c13e09d04deb827c132097c105882841234209104682268412208f044e782bc12208fcf04f824411f620ad04882373415a09d046e682b412208dcd04e824411b920990488226a4132091044c081f40e20618103e81e40c30207d03c81c6040fe071030c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe13bbf84defe12fbf84b6fe11fbf8446fa179be85c6fa161be84eefa137be84befa12dbe84a6fa11fbe8476fa119be8447e81d40da05dfa07b03680f7e81ec0ea05dfa07b02d80efe81ec0d603bfe07d03d80eff81f40f605b,0x99309640935090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b3038403550326031002fa02e402ce02b802a2028c02760260024a0234021e020801f201dc01c601b0019a0184016e01580142011400e600b8008a005c002e0000) else (0x1dc0de068033c1940c604777833c11e04fdf067823c09fde0df067813f3c18e08f027f7833c18e04fcf065823c09fde0cf065813f4419e08f027f7834419e04fed066831411bba0cd0628237b41ba0cd062f6834419a0c5ed066832c18bb60cf066832fa41920c5044ec832418a089e906c832418ba20c906282272418e0c5044f4832418e0c5d9064831c18baa0cd0628117541920c5022c001820be05e02e016004080030417c0bc05c02800810006082f01700b00500103041720b1050e082f41620a180830417e0b1c105f82c4143820bf05c82870417e0b9058e082fc17a0a1c105f82f41630107f830417ffe0bf05d82defc1760b7057ff830417e09fff06082fc15f820bf057827ffc1820bf05bff830417e0bbc105f82ec15ff40be05e02ec1640aa01d7d02f01760b205502680757c0b805b82c814c09601b7b02e016e0b2053025806de20c10588247c41620a9048f883041620a9c105882a4123e20b10568247c41820b1056e082c415a091b105682a4123e20c105882bf041620af048d882bc152091c105882bc153620af0568247041620af056f682f415a08d,0xcfd0ca70c780c490c1a0beb0bbc0b8d0b5e0b2f0b000ad10aa20a730a440a1509e609b709880959092a08fb08cc089d086e083f07e80791073a070b06dc06ac067d064e061f05f005c1059105620533050404d504a604770448041903c3036d031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x3b40dbd2069e1030ef817f740bbb605bd902ceb815f540aba2051cd026e48126fc07f7a03db1018d780beb405b52029a3011d080866c037320199700bca8056440231e00f8d006c48026020f10708306020f90708306020f90788306020ff0708306020ff0788306020ff0788386020ff07c8306020ff07c83c7fc1f60f705fff83ec1b60bbf907b83d41d3fe0f706b82dffc1f20f705bff83e41ee0d7f107683a41630107883b41d30107883bc1dbfe0ef06782bffc1e20ef067fc83c41d20a9f907883a4193fe0e106f833f741b60cd04ef083741b60cdf906c8324133c20d90648267e41c20d9064ec835c192099f907083641afe20d10678247841a20cf048e8833c192091f1068833c193c20d106783274419e0cd048f8834419e0cd,0x8f208dd08c808b3089e08890874085f084a08350820080b07f607e107cc07b707a2078d07780763074e07390724070f06fa06e506d006bb06a606760646061605e605b605860556052604f704c80499046a043b040c03dd03ad037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0x5182700e601cf005182700e001ce005182700c001ccc051827009801cc8051827009001cc0051827008001cba051827007401cae051827005c01cac051827005801ca8051827005001cfe05182600fc018fc05182600f8018f805182600f0018a304c01cc031e00a304c01c0031c00a304c0180031980a304c0130031900a304c0120031800a304c0100031740a304c00e80316c0a304c00d80315c0a304c00b8031580a304c00b0031500a304c00a00314609e04c0078031f80a303e004fe0146078009f8028c0e0013e00518180027900a3024004f00146040009dd028c074013b605180d80275c0a3017004eb014602c009d4028c050013a304f00780274609c00e004e8c130018009ff028c12007e0087e028c12007c0087c028c1200780085182400e6010f005182400e0010e005182400c0010cc0518240098010c80518240090010ba0518240074010ae051824005c010ac0518240058010a80518240050010a304f024003c010a304e0240038010a3048004c021c506271408901040ff81ffec0f7f2079f703bfa81d7c40e3de06f,0xc930c640c280bec0bb00b740b380afc0ac00a840a480a0c09d009940965092908ed08b10875083907fd07c107850749070d06d106a206730644061505e605b705880559052a04fb04cc049d046e043f040303c7038b035c032002e402a8026c023001f401b8017c0140010400d500bf00a90093007e00690054003f002a00150000) else (0x7e02e814607c01d7c02e814607801d5d028c0e603af005d028c0e003ae005d028c0c003acc05d028c09803ac805d028c09003ac005d028c08003afe05b028c0fc036fc05b028c0f8036f805b028c0f0036b605181cc06de00b605181c006dc00b6051818006d900b6051812006d800b6051810006d740b605180e806dfc0ae05181f805df80ae05181f005df00ae05181e005d5c0a303980bbc015c0a303800bb8015c0a303000bb3015c0a302600bb2015c0a302400bb0015c0a302000bae815c0a301d00bad815c0a301b00bbf81580a303f00b3f01580a303e00b3e01580a303c00b2b01460730167802b01460700167002b01460600166602b014604c0166402b01460480166002b01460400165d02b014603a0165b02b01460360165702b014602e0167e02a014607c0147c02a014607801454028c0e6028f0054028c0e0028e0054028c0c0028cc054028c098028c8054028c090028c0054028c080028ba054028c074028b6054028c06c028ac054028c058028fe05182780fc01ef805182780f001ee005182780c001ecc051827809801ec0051827808001eba051827807401eb6051827806c01eae051827805c01eac051827805801ea8051827805001efe05182700fc01cfc05182700f801cf805182700f001c,0xebf0e830e470e180ddc0da00d640d280cec0cb00c740c380c090bcd0b910b550b190add0aa10a650a2909fa09be09820946090a08ce08920856081a07de07a20773073706fb06bf06830647060b05cf05930557051b04ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 9 then (0x3e80f403bf407a02df405a01dfa03d01dfa03b016f901c8067c80e4053c80a4033e4072037e406e019e406e029ea015ea0259402bd407be8097a80e79012fa039ea033e4067d80dc0679405a025b404a005b4052025e806402b580340171c012007f004801e2803400b3005eec36cff03f014607e03e7e03e014607c03c7f03c014607e0387e03c014607c0387c03c014607803878028c0e6070fe070028c0fc060fc070028c0f8060f8070028c0f0060e005181cc0c1e00e005181c00c1fc0cc05181f8099f80cc05181f0099f00cc05181e0099980a30398133c01980a30380133801980a30300133f81900a303f0123f01900a303e0123e01900a303c01232014607302478032014607002470032014606002466032014604c0247f030014607e0207c030014607802060028c0e6040f0060028c0e0040e0060028c0c0040cc060028c098040c8060028c090040fe05d028c0fc03a,0xab20a910a700a500a2f0a0f09ee09cd09ad098c096c094c09380924091108fd08ea08d608c308b0089c0889086908480828080807e907c907a8078a07690757073f070306c7068b064f061305e405a8056c0530050104c50489044d041103e203a6036a032e02f202b60287024b020f01d30197015b012c00f000b40078003c0000) else (if page < 10 then (0x3e01ee0d905b028f5814609e04c025f7817c0a004f826812dac0b6051826012f0007083781b80d4062828c140091fc07c03d41a80a3d506282f01700a3e106f03701b00d0060f1409a049f3051f5828f9c147ca0a3fb06d832fec1ba0dbf706c835fd41aa0c5dd06a8317641aa0c5f206d03581a8092db06beb8357901a80cc06403141097a0ad04ee082f413b820bd056de82ec15b820bd05dfc82e4133720a904cfc8304173820b904ce082e4153820b905bfa02f01700b20520252f412b72095bd05cd9828eac1474e0a3a5051ce826412b46093a3045d1821e8c10bf40ea055fa075032fd03c81d7d81cfb81cfa81cf5812c057ec0da06bee069033ed03281174819408bec0b601bba05b00dfb02e816ee815408b640aa045e6057,0x8e608aa086e082507e90778073c070006b70694067f066a06550640061e05fc05da05b80596057405380523050e04c504a30481045f043d041b03f903d703b503930371034f030602f102dc02c702b2029d028802730251023c0227021201fd01dc01bb019a01860172015e013d011c00fb00da00b9009800770056003500140000) else (0x36817409e04d822b901680ac05401100480140060026362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a8300081978c6a0ba01d5d22d4827803d740b4e09e00f70237683800c1b68d5e0d606a01580a9b60d860d602b5a82bf82700396a0afe09800c74038a83a81cc06a03372c38b83980cdc58dda0e403270236c83680b5bb0d860da02d6d835783500a9ac0d0e0cc026580049022810c084009002800c004eac74107801c3ab1cb41d406ad1065d0640123b51d041e4072eae0f203971419c040e28138081c50ddbc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b536a0b03698aff7e04001fc0fa06e02f00ec06f7e04001fc0fa06e02f00f80770007f83841b80cf06682822007102680bc0400110070033981ac0c8063821a000fc07083781b40d806a0340199f20f207083681b2092ff079037c1a80cf0494e80f403e01e00ec05401a80030417c0bc05b82800816004001840b804f026808003f7004001c40d806102780c005fc50668327d01820bb05b82901297003c81c40dc06803081400616003081780b80580280082e008003881b80d804f02680c3a01c5c147f00e906c83141500a3,0xe060dca0d5b0d290cf70cc50c930c610c2f0bfd0bcb0b990b4d0b1b0ae90ab70a6b0a390a0709d509a30971093f08cc089a08680836080407df07bc079907810769075107390721070906f106d906c106a90691067906610649063105cd0569051204ae0472040103b8036f031802c1025d01f901d6018d012900d2006e00490000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x3a01700b00548298149f00f007483981c80c8f807803a41cc0e40547803a41cc0e406402a3e01d20e6072032015150098048022410c084fc07803b41d40e40667e03b41d40e406602b3b01780ad0550290119d80bc05802b41540a4cc056027011a08a04256027012008d0450213301580900468228109f80f007683a81c80acd80608274132088be02000fa07302e00f38a0b701be7830416e0b0057828ebf02481140860426c02e014009904b0252d81200360087903841be0d4067824a000fe07a03881b80d806802f014007dc505d80eef008003e81e40ec06801c7a837014009d0464001fe0e106a834019e0c5c805402601120860427f83c41c20de06e03341410007883b81d80d0054f140ca04d9d02e807c03b01c80a8035c08d63c80cc064031412be20e406a034419e0c504258010006102c013c09202000fc001f00e106e03501a00c805002635813c09804b821b301740a304f027009801bee05f02bc1540a604766027012008d0450212000e106f03241320918c018409203800c8050023a00cc050027012208e0450220109b80bc050027413408ccf05f02c015e0aa0535e01d80dc03e01d00c8032f01600ad0550290119a00c805802a01400980488230109e20ec07403841a00c10585f010007d03a01b00b803cdc05e02741320910467203001740b405602a0130038012b882000fa07a03880ec05e02dc104e826813208cdd86aff106082f81780b80500103a084041e40c103f01c80e1bb0d8605f027807e000c105f02f01700910205e00fa07903881240330007d03d01d00e206e03601a0078030cd06082b4146091ea06d033019608a,0x12d21289124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e980e4e0e2b0de20da30d5a0d2b0ce20c650c420beb0baf0b580b0f0ab90a6f0a4c09f509dd09a1094b08e70876083a07e4079b0752070806b1064105f805af055a051104a1044b03f403ab033c02d8029c0284022e01d50196013f00f50078003c0000) else (if page < 13 then (0x5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074b80dc03e01780a804c00e9701b806002f015009801d7003881b80d806802800c2e008003881b80d80680285c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c25c06e01f00c005e02a0074400a0030010004401c00888014006002000880380191802c00e004001900a00223005801c008003201600a6783241600a004c824411d1c02e00f004001d00d0053b419a0c5058028012208e8003e41ec0f406482e2000e106f03701a00a08003841bc0dc06c034230058010006402c008bc050027413409404657027812008f045021bc01620ae05602a0121d00b80548298148088e805802a414c0a40447602c015a0aa0520233c01800b105702b0151d80dc068033419408c8003e41ec0f407402e2000f907b03d01b00b8be02000fa07a0360173e81bc0dc06d83281350007f83e81ec0ee06f7c03641ac0d40640263801b20d606a03201312803400c00520260045e010007903b01a00b1f80e006e835019809cd0058024411c08c0447702c015e0aa053023a000f107703b01d00d0f107703b01d00d00584b00d803001680a80190007083781b80d80507403601a00c90630223601700a004c8258111a00b0050024411c088d0050024411c08c0446802c01400910470233401600a004882301110007883b81d80d00584001e20ee07403401610007c83d01d00d805c6402601200890430213601700a004c82501110007f83d81dc0de05f4001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023b201500900448218109700b00548298148088,0x135b130412ad125611ff11a8115110fa10a3104c0ff50f9e0f470ef00e990e420deb0d950d3e0ce80c9e0c540c0a0bc00b770b2e0ae50a9c0a530a0a09c10978092e08e4089a0851080707be0775072b06e10698064f060605bc0573052904df0496044d040403bb0372032902df0295024b020201b9016f012500db009200490000) else (0xfe07c02f81700b705180db601820a004c82581110007c83d01b00c9054fd83a81c20dd06682ebfc1e20e106a833c18b0007883b81d00d0056eb00660240098010005c600b001f00c804400f0007883b81920a9048df010007d03d0170067748afe0b604e00d80397c03f81f40f205c01ddc02b41520a60488223341780ad05502a4123a00c1054826412208cdc066830413a09a048de00fa07903081240530006082ec13e0990204001820bb05782a40812c01d80bc05a0290067e03ec1d40ba04df602f015a0a30467c03dc1cc0d605b7f03f01f60ea05d5d027813809b0456d027813809b0457e03ec1d40da05d6b02d813c0970436b02d81300970437e03e01ea0e406a78833c15e0a3048c001e40e106a033c19a0c104c824a000fa06102f014004001d00a0032e80f404f01d80dc03e01d00cd8010006102f013c09202000cce817407f02d80f807603200ec600d204902280e004001900a5c019e08003881b00be04f0184001fe0e106c03501a00a30505c010007103601a009e0308c01840ae03701000640297c03e81e80e807103080b63807d030808003a0140064600b003800c8058028008a401a00b005002481180117804001e40ec07402c00e2fc08003f81e80ec06e02f5f010007d03d01d00d803cbe02000fa07a03a01700795c03001740b405402600725c06e01f00c005e02600743009802c00e0034014004b002000c205e02e01600a16004001840bc05c02c0082c008003081700b00500104a00d003801480980480089601b007803001680a80492803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc02000f207403401600717804001e40ec07403400e29806c02e014009a04a0064400a00300088038018008,0x141c13c6137d133312ea12a11257120b11c11177112d10e11097104e10050fbc0f730f290edf0e950e4b0e0f0dd30d970d5b0d1f0ce30ca70c6b0c2f0bf30bb70b460ad60a730a0f09ab094708e3087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 15 then (0xbf00ac0165f805400a36103500a9970180040cb80ba01d63405b00db1a02b805da1819004892048022810c084009004001400600257f04e0260038018bf40ac05400b0051c581c80e00320182fc02a014609000c8027201460900148064013a181f20a90518064022009b000a30480042aa022810c084e805c02a4146091e060a3f906d0364146099e820fc05181f230058014807c032016008ec828c13c09704ac600b005501b808003e019e046af02d01580a9c20da06c8324147c08d5e0d702d0153f01e00ea07202f01600ad0550293e01900b8054828c111e00a805182780f206900f5f010007d03d01e40b803ce806ed051fe033014606102e80778014609e048008403bf80f8070028c0ea060fe07c03dc1cc0d9d8064830413a099048fa030414609d04cd80049022810c084027807c02400f0024001820be05802800817c0b805b828c12c0368003841b80d8067828009f28038819c06e03001480923005801b808003e01900a5f010007d03601840aa03c8003841bc0d00648304133280388194070030014809ae0080038813c09a02f016c700b803c00f807403200c8e017007801f00e80500192c03e81c407602f01680a70417c0bb054828012204094012407003001480980497804001e40ec07402480e26e07603701a00ce0460134bc0ec06e034019c08c026bc81d80bc05802b811802d7103b01780b0057023005afe07603701a00ce0460135fc08c02600b0038010007be81e80dc06c03581280551c02e00ec04001f00e8052fc07f03e81c409e03b00fdf010007d03a018409a02d,0x122411ff11da11b51190116b1146112110fc107f104010010fc20f760f2d0ed40ea20e700e340e1c0de00dae0d570d1b0cc40c850c490c0a0b9a0b510afb0aa40a7f0a3609ed09a40968091f08e30863081907d00779072206cb0674061d05c6056f051804c1046a041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 16 then (0x3f8146071037813f801980c80518183a01c5414607f037813e000e106c035019e0a30507f03f01820be05d828ff01800a304876b07f83f01f00f107703841bc0d006682a41470007f83e41dc0d4060028c08003feac7172c004b814607f02780f806002f014804801c004e046af03f817c0a804fff07c83c41dc0d006482c3301900a805180a376047814605e02a00f804001f00e804801c004fc066032014607ce046af030817c0a804ff106782f815e0a9051d8005180ac02400d0037882e01520a30445fa2e884b01580a803e81340780300067883241520a304cd182400ca010ae05181c40de04fa304f013009001eff06602f814607802600dba083f814607ee800a303881bc09fd58dda58009702b814607103700ec06e030017804801dc20de06e033c1920a004cc001c20de06783241460a004ed4028c098048014580088028c0a004f0180080024011004580051813c024011007801357846014605a01c00800320140047f83e417c0b7051ff833c15e0a304ffb02f81700b7051fa02f01700a304e0263880a3f8070028c10207d038f4005181c40d4069014df010007d03881ac0b803be820f805181e3811abc0f205a02c8067e01500a304c01e0022009f8070028c12008103f8042f808003f81f40d805c01df882ec15a0a30467c82b814608802400b8051f20a300c8044014009c105882b814602e0140043e01900b8054828c130090f006002b81500a3018d6028c12003101780a6b81580a805181c4063f00f005c02c01520a3ae054028c120071018eae0e281977601680ac054d5e0e006a017c0a804f00fe3605b02b806c02ee280e403258104e0072c08260031ab819804c,0x133a12fe12c21276121f11d611a7110d109c0fe80f9c0f460f0a0e700e340de80d9f0d530d170c970c5b0c2c0bf00bb40b5e0b2c0aed0a3909e3097f094308c3086a07f707bb077f074306fa06e4069b064f05f805c6057a052404ce0477043b03e5039c034602f002a7025e021501cc0183015e012c00d30094006f004a00250000) else (0x25807d03580ec06002d0125e010007d03c815c06e019dc06c01d80dc05e02d014ed82f81780bb05902a80757004001c40dc06c02481140612c03601140780300168017801700b0054828c12206000c7f83f01f20c105181f006d0007c83c81c20de06683041240910305c010007d03881a009e030016ff83e41820b7051f5638b83a81cc071037813f701780a004e82641196004001840bc0580248080023c20cd05e0274128091b801c40dc06c034013c09203088013c09203001780800320118c00e004001900b004400b7e04001fc0e206702f00f806fb00b804e82641220889701c40dc03e01b80bc05200e8003881b80d806801b80bc0520248003e81e80d804d01e00c005a02400ec7c10007d036017007602000f80765807d03880ec05e02d0124001840bc05702800dc04001900a5f00fa07a03a01b00c203c8003e41e40e106682e0132092048c001f20f2070834019a0b80500264125ac01980c005601f40da040bb05782b41480910466362e882b8150037013e3405702b007602be407003681a80cc06402600b0045b68d5e0e106c82640ac054c680c105880b8059d58e2e170075039810007d03881a00a004f0184001f40e206e02680c004001d008e682f01600ad0550293901900b405602a01300900450090013811abc2c00e004001f40e2050027811404001dd6065d0e28130091ab838a04c02470235783b01ac0d40678334118060be02000fa07303600f2e008003e81c40dc04d01800462208003881b80a004902280e006002000c80523005801c0080032013d805001e00b405201100700300117e04001fc0fa06e02f00ec05f0006102f014009a03c010007402800c9b02d807c03801b80980271802c012407002000c805002310027812406002000c804401d2e02780f807603001780b404dc08d5e073fe07e03e4146090f1067830415e0a304fd7028c09e011007ff03f01820bb05b828ff81f80c105d828c13ff20f106082a4147e20cd06082b4147f80f006082c015a0a3,0x16f2169b164415ef1599153514de147b142513a71343130712ae1265120111b8115410f0109910350fec0f880f180e9b0e2a0dd30d630d0c0c9b0c1d0bc40b7b0b2f0af00a810a2809e9094f08df0896081a07800741070f069c065205ee0556050c049d043903bc03650301029d0239021401d8018f0153010a00c1008500490000)))) else (if page < 20 then (if page < 18 then (0x55507f02b012407e01655507e030012407c020555064027812404800f55506002b81240400174700fa04d00e80640239e0c105b82bc1540a9bf45a707802a00e0028f006002b01500a3018fc03c01820ad054828ff01e00c1056828c123e20c1054828c130090f905802a41460980487e03e01c00c005182065006801b80bc05a029ff07883b01d00e1067c600b003700f8074033fc0fc07c03001460819400dc05e02d0148023e41920a90530290111820be0568264122040bc01fc0fa07902480dee9027812001e00855504f026003c018ba409e04e007803974813809800e0062aa83f815c07e0175550660300098040aaa0cc057013005d5541fc0a803f00a28c120071028813ec01520a304c8247541820bc05181e3301900c005181035415c0a30177c0354146078e106a034419e0a3f805181e00ab2e05701c80dc06401f00dc06002f016804801c004ba05701e80dc03e01d80c005e02d0150038019c40dc06c034014007803001680a80490007103701b00a003e01800bc04c00eb602f016007c037013008003e0190074001f40f407403881b80d806802800f2000f207403401840bc05802800e00410007c83c81c20de0680334140092fa07103700f807602f01680a404dc00cd05f02e015c09c030010003f7c09602000fa07a03880ec05e02dba01e00ec06402f010007c02c00bd4067830417c09f04b0248123c409203801480900400110064001f40f206701b80c00520248801c40c2030010004401c0088f015c09e03e010007c03200e8f017807c03b010007c03a00e8003e81840bc05000e80640192e03881ac07c03b01800bc01d2e03700dc06002f014807c01df40f2071037014009203000cc4009e04901800a40400110074400a002d010004401c008f9070830417c0bb04e81025007902480c00520240044001c20de06c033418a0a0,0x153f14f314a7145b140f13c5137c133012e7129e1255120c11c3117a113010e7109d1054100a0fc10f780f2e0eef0eb00e710e320df30db40d750d360cfa0cbe0c820c460c170be80bac0b7d0ad80a4109c5094808cb084e07d1076006f10681061005a0053d04db0478041403b0034c02e90285022101bf015b010400ae00570000) else (if page < 19 then (0xe046af0b0035010007f03e81840a805002481140412c03e81c407803001680a805310038812406002000c804401d0007903841bc0d806b030413a0928003841bc0d806483041230007903841a80cf06483041320928003e41e80f006c032018a0b80544001fe0f907903841a80d006682801252006e02800f806e02f01480800320110074801b80a003e01d80bc05a02000e804401d4009e03801b80c003e01900a00440116002200a302800bc05a0200090044011e008003e81c40dc06801c00b4052008a8034014006002901200800320110076e02f00f806002f013008003e0160074001c40dc06c02800f006002d0120032000f206803081780a003801000640115c06801d80e006e03001780b405200e9001c00b4052026010007402200e0047f03e81e80e204d01e00b405201da003701800bc03e01900a0044011c40d804d01e00b40520200088023811abc23006102d00dc03e01900a7d028013406002000e805002200ee046af08c01840b40370148064023f40e206801c00c005a0290060023811abc23006102d00dc03a01900b4001e40ec07403400c00520260125401a00c204901800a40320110075e02480f8076037010007c03a019fe07d03b01b809e030017809803fe00cf03f81f40e204f01d80bc05b0007d03c81c40d80490180064023c00cd05f02e013806002000bc03f0007d03d01d00e206e02800b40237e04001fc0fa06102780ec05ff20f1070835019e0c9050024be419a0bc051828013e09d04cfc030417c0bc05682a4146040f9070837819a0c506082640c1e40d406782f814009f04d023a7407f03e80ec05e02d00f8077e81d00e206e03081340780309d01fc0d603e01d80b40352801b80c005202400c801eaa83c81e009e04901c003d748aaa0f004e02480e001caaa0f207803801240700304a006e02f01680a4032011be01fc0fa07403881ac0795541fc0c804901f80900228e01f409a02000e80640232802480dc06002f01480923805c01d808003e01d0065c00fa07103701a00a0030ff07883041780b705801031b15541980b6049013006d7804001fc0f207402c00de3807d02680b404001d00a5e010007d03c81600ae0378003881b80920290130046f808003e81b00aa01daaa0fc07002480f8060aaa0fc04f02480f801e,0x1a34198d192918c5185417fd178c171b169d16131589150d148d141013931317129a121d11a0112310b410450fd60f630ef40e810e120d9f0d2f0cbf0c500be10b710b010a910a2109bd095a08f70894083107ce076a070806b1065a060105a8054f04f804a1044803f1039a034302ec0296023d01e6018f013800e20098004c0000) else (0x2f017007c03c01d808003e01d00700331a030417e0360174001c20de06e032418a0a0d5c1c502aeae0e2844009e02f014807c03201188013c09a030016804401c0088003041780a90500244081ac0cba1c5032eb032e87140e2051027eb032e87140a204f008c400a003000e804401c0088c01600920290100064029ac0cba1c5002ff835c17c0b805b82c8132036e046b032e87142c008003e81840bc05001075639685f01fe0fb05d82000fa05c026c001fe0fc07d83841bc0d806a033c1980c98003fc1c20de06e032418a0c104fde010007d03c81a00b0038c906282e01600a90530292000c205e027812406002f01000640230006102f013407801d00c8046b80e406e032012407c03701800bc05a020009004401c00c0027102f014009e03e01b80a404001f00c804401d10038814005201f00c804401d10038814005202000c804401d0006082f815a0a90206b032e87140c2051027eb032e87140ab0007c83d81e40de06d03501700b705702a013209201b6ae0e282d815c0a8037013007c03001780a404800ece058028013c09203001780a4011978ba20ba05b02b815806801c00c005e02900765c05d02b815802b8003fc1f80f907503781ae0be05d7c835c1700a004f8264129820b7051827c133a007c03701800bc054029012003b901a80cc06283041600a90530290123ab838a005d6065d0e283573c17c0b0057828fe41920c105482901230007103701a00b00500248118060008c680f9064830415c0ad01b809ff01e00c105782b41475c08003901c40dc064028013407c03701800bc05a01200700122007102680bc05a020008803bab1bb42e00a304001c40d80610278114061f80f006082e814603a01600a3f01e00c1057028c05c02c0147e03c01820ad054828e000ff07c83c81dc0d406782ec15e0929601f409a03c01800b405200c8003f81f40e806e02f013407c03b9601b007803001680a40197004001c40ca05002280c2e008003881b80ca04501870235785c410007d03881840a804d0106af0b803f8100071036014008a030017f02357858010007d030814009e02000ceec030817c0a804f9d02e80fe07d01f00f007603201563405b02b8150027,0x192218a61867181017eb1778171416bd168b163f15f3159c1545151314b0142313a3131812a7125011fa117d111a104f0fb90f550ef10ea70e5b0e290d770cd00c610bc70b880b170ac10a850a16099909740942090608bd084007da079106c6066205d50572050f04c6044803e40374031d02c6026f01ef016f00ef00b0003f0000))) else (if page < 21 then (0x2000ff07e03841a00c906082f01700a3050580088028c0a004901800b4040012008803800960025c0a3037013c07c03001780a402400a00258009704b014606e02780f807803001780b405402400965d05181bc09e02fff07c83c41dc0de06b82fbfc1b60be05d82a813e03a9601f40d603c01800bc05a0249401e40ce03801800bc052024bf03f81e00a304001f40e004f01f7803201600a90518222740fe05d02c014609e04e02440fa03e01e00c8050018f8078030415e0a9051fd030417c0bb05180ea5007902480c0052024003de010007d03c81a00ae038d5c1c5028813c023d002fc0a304001fc0fa04f01f5c01580a304001f40e206e036813c060029d5c1c50b802b010007d03881b809e030d0064828c14009c04c824411df00f006082a4146091d4067830417c0bb051827013209101d5c014608003e81e40e206e0280120060011cba0a3035019bfc1c20d006683041460a004cfe038419a0c105182741320608003fc1f80ee06f03681820a304f8277fc1f80f906a03041460a004f8274131f80c105d828c13e09dd5c1c50b802000e206e036013c0617804001f40f2071033815c071abc2e00a304001f40f207103701900a0030ff07c838419e0a30500247f014607c038814409faa0a302601232e85f81fc0a304001f409e03ec680be051827c132036b8038014608003e81c40dc06002780c005f700b0038015c0a304001f40e2066032013c0900300105c01c00a304001c40dc06c02780c005f7e01f80f005d828c12207d03881b72e85801c00a304001f40e204f01070028c0fe05f027f5632e85f81fc0a304001fc0fa06402780fb761b0c23c0a302a013c07c02000f807402400e0024001f20e106a033c1460a0030740097028c09e03e01800bc052012b000a302780bc02400f002580097028c0dc04f01f00c005e02a0090013a0028c0de04f017f802d815c0a805182000fa07903801a007c03c01800b7a01820a905182475707141ababc14606a03301928c12006a0330190021bb01c20dd06c827c13a092d5c1c5030814409fac0cba1c506603231a02d815c0a804001fc0f205e027805a780ec06e03001780b405201f0045d204f0270042019008ee01f00ec06002f01680a401c00c9b02d80ec03e01d80e006e026,0x19e2195718bd1823176f173016da1684162015bc154b15021450140713be1367131012d1126b11e0116010fd10b410370fac0f7a0f170eb40e360db90d700cfd0c990c0c0bb60b6d0b3e0ad80a8c0a01094f08d1085e07eb07af0722067b061705a4054b04be047f03ce0392036d032e02e5028c024d020e018e011f00d300640000) else (if page < 22 then (0x3f01f00a304081c40c3f80f807803201500a304f01c00c2011ff070835019e0cd060828c133f80f807803801900ae054028c1200300087e028c13009000c4001f80e106c03501a00cc0518276000fc07883b81d00d0066028ffc1820a304c01f40f2071037014009a03001480632e96002580a303e81c407603001680a404e012006fe033015c0a8051827412008003e81840335c0a3048013c05e01200780133015c0a8051824010007d030813c098019fc070033015c0a8051827412208003e8187f01e00e006a030415c0a8051827412208003e818409a019b002000c205e02e0140033abc1e00ae05602a014608003e818409e04d00ceaf2c0058414607d03701900bc050027813406002f01680a402400efc0518106380e0066028c0fa03c010007402800cde06e836c1a80cf051828013e0980474001c20d4068033c1980a3050024411d0007083781a80d00518280132091ee068033c1920b0056828c14009f048f8833415a0a3048d7028c09e01f007fc83c41520a3048dfc10007d036013407802000e8033f81f80da06082ec14609e04e7e03c41780b805802a414609c048c001fe0fc07883841a80c1051827813bf80f106082c01520a304e8243c41a00c10500244118088e820fe07e028c10007903701b00bc03e01dfe03c41c20d4064030414609e04ee803341820b004e82441110007f83c41a00cd05802b81460a004f02441110007f83c41a00cd06402c015c0a8051828013c098048ff83c41820af051c001f80f107703501980b0056028e000fc07c03c41dc0d005802b01500a3f106082f015a0a304e0242000ff07c83c41c20d4060828c13f9741b60a302b4001e20ee076032418a0b0ff078835019e0c1051827c1230007d03d01e40ec06c03400f0071fe0fc078835019e0c1058028c13e09dff078835019e0c1058028c1400910477142000fc07c83841a80c906082701230007f83e41c20d4068028c141f20f107603401920c10587883241600a90518247761b0cb0011e051815009e03e010007c0320120070013501a00cc05802b01460a004e02641237c08e02000fa06c02680f004001d0066ae0e2858010007d030813c04001f00ef882b414609d048ff83e41e20ee06a03401600ad0518247e41ea0c90500264123f80f905b828c1213a05d028c12007d03c81dc07c03c01b807c021820b705802bc14609e0486af094028c10007d03c812407803801800bc05a029d5e12805181a809203801800bc052024,0x1c3a1bf11b741b111a871a4b19da197618d2182b17a1173e16b4162a156c1515147b13a0137e1300128312051194111710db109f10630ff20f8f0f1f0ea10e3e0de80d5b0ceb0c950bfd0b4b0b0f0a9e0a2009ca0959092708d0086d07fd078007030685062105cb058204ce045103d303530317029a02510215017d012700800000) else (0x7142500fc072038018a0a3048018009804902280c00520240088023f01c00ac05182641200610280047fc1f20c105b02741320880430103fc19e0c105602a0146031008fe03e01820a304e8267c015c0a301880b40230006082c013a0990204441820ac05182700fa061028013c09202000e7f83041760a304d00eb3418a0c104e8268133f80e0056028c13209003e5201e20c105c02a4146058028012408dfe0f1076034019e0c10587e03241580a304c8242b81580a805180c4023fe0e106783241820a304cff83801980ac051827012008003e81c408003000a6602b01500a304e024010007d03881b80a004c0185f010007d03a01b009a01dfc056828c120018,0x80f073606c6065605f305aa05610517047f043603ed0397031902c3027a023101db01370093003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1428 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9426 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000100000000001000001100000020000000080001000000000001000012200001021000020100
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9427 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9427 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9427 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9427 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9427 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9427 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9427 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9427 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9427 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9427 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9427 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9427 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9427 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9427 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9427 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9427 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9427 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9427 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9427 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9427 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9427 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9427 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 20, refAt (1408+i.val)<9427 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1428) : refAt i<9427 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9427, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1428) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9427, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1428
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x530039c1e9c00e7049d0039c03cc00e701b30039c05ec00e7090d0039c24e400e705d70039c20240641006381938018e0646006383fa8018e0f6a0063856e8018e0a8e00638031801ce06520073855a801ce101a00738106801ce101e00738198801ce150a00738196801ce00a6007382eb801ce02f608d68031c1f5c00c704e70031c1d8400c705290031c14ac00c7052d0031c14c400c705350031c14e400c7053d0031c164400c7055d0031c0c8c00c707b50031c2b7400c705450031c0c9c00c700dd0031c13b400c7032b0031c152400c704eb0031c13a400c7013d0031c071c00c708690031c018c00e7080f0039c0cb400e700530039c04b400e7016103384018e064e006380e38018e0f6a0063856e8018e0a8a006381898018e0622006381918018e0162006383ad8018e0ec2006382948018e0a56006382968018e0a620063829a8018e0a720063829e8018e0fc6006382c88018e01ba006382768018e0656006382a48018e0fea006382a38018e0b7e006382528018e0946006381178018e0f76006384d68018e05c6006381038018e133e006383018018e02c2006380298018e13c6006384358018e0e7a0063859180c5a00a707b50029c2b7400a705450029c0c4c00a703110029c02c400a7075b0029c1d8400a705290029c14ac00a7052d0029c14c400a705350029c14e400a7053d0029c1f8c00a700dd0029c1fd400a7032d0029c2c7c00a701c50029c03cc00a707850029c040c0d2d00498435801260bae00498402801260636004982278012600e20916800ac04f4002b01c7000ac01d4145d00018586800060f6a0001856e800060a8a000180008005601c2001580728104a00030b130000c2c34000307f50000c1304000307b50000c2b74000305450000c151c000303130000c0c440003075b0000c13b4000304eb0000c13a4000304e70000c12bc000304ad0000c2c94000307fd0000c0d1c0003042d0000c104c000303bd0000c15ac000305490000c02cc000300b50000c1644000307690000c14f4000305390000c14d4000305310000c14b40003052b0000c14a4000307c10000c178c00030001000ac069c002b0063000ac01a4002b0151000ac05c4002b00150024c014c0093042b0024c04f4009308690024c21840093066b0024c0bf4009301250024c1ecc009305ff0024c157c0093080f0024c21ac009302070024c153c009303e50024c1dcc009300550024c22d400930049033a4014e0f6a0053856e8014e0a8e005383fa8014e077a0053800a8014e0eb6005382b58014e0b220053829e8014e0a720053829a8014e0a62005382968014e0a56005382738014e0626005381888014e0166005383b48014e0a06005382538014e094a005382518014e0952005382ed8014e100a0053810c8014e1586005381408014e0f5a005382b28014e001e00538029801ce0ee6007380398030e057e00c385878030e05fe00c383128030e137a00c382648030e0452024c8039c139c00e707b50039c0c4c00e703110039c02cc00e707690039c140c00e70add0039c151400e707cf0039c235c00e70a290039c053c00e701bb0039c207400e703e50039c202407ed005382738014e0f6a005381898014e0622005380598014e0ed2005382818014e100a005383d68014e09620053847a8014e156a005381f28014e11ae07ce800ac1d6c002b056b000ac1644002b053d000ac14e4002b0535000ac139c002b07b5000ac0c4c002b0311000ac02cc002b0769000ac140c002b04ed000ac10b4002b0549000ac0204002b0073000ac1544002b03d3000ac2014002b07e1000ac2ad4002b07ad000ac27f4002b08d703e7400060bc6000181a3800060f6a0001856e800060a8a000181888000606260001820980006016a000183ad800060ad6000182c8800060a7a0001829c800060a6a00018298800060a5a00018295800060a52000183e08000609ce00018059800060ed2000182818000609da00018216800060a92000183fa800060982000182a380006094e0001825280006094600018254800060bb60001825780006095a000180008005605c6001580408005600e600158300800560aa2001581e98005605920015840680056158600158443800560e7a05648000c178c000303470000c1ed400030add0000c1514000303110000c0c4c000304130000c02d40003075b0000c15ac000305910000c14f4000305390000c14d4000305310000c14b40003052b0000c14a4000307c10000c1ff4000307f50000c1304000304a70000c1294000304a30000c12a4000305db0000c0004002b0b1f000ac1d1c002b0565000ac0b2413d5000183ad800060ad6000182c8800060a7a0001829c800060a6a00018298800060a5a00018295800060a52000181a3800060f6a000181888000606260001805a8000615ba000182a2800060f820001853e8000605b200018273800060166000183b48000609da00018216800060a92000183fa800060982000182758000609d20001825780006095a0001825480006094e000182528000609460001840780006100a0001821580006027a00018434800060536000181648000600020015806180056002a005383008014e0aa6005384308014e040e005380ac8014e0ee60053802981892053702bb014dc1304053704a7014dc27ac05370681014dc0dec053702cb014dc133c05370593014dc219c05370935014dc092c0537029b02bfc08a40afd05e381a38178e0f6a05e3856e8178e0a8a05e381888178e062605e382098178e016a05e383ad8178e0ad605e382c88178e0a7a05e3829c8178e0a6a05e382988178e0a5a05e382958178e0a5205e383e08178e0ffa05e381758178e0fea05e382528178e094605e383018178e0efa05e380048178e089e05e3803e8178e164e05e380258178e111205e384f58178e0d0205e3816c8178e06f605e381658178e099e05e3858f8178e0bc60759843381d66053607588593c0024164f04e70593c1ed4164f03130593c2c9c0621) (ReplayFast.packedGroup 4 0x18586800060fea00018260800060f6a0001856e800060a8a00018189800060622000183ad800060b7e00018276800061626000180008014e0fae005383b08014e062a005381958014e06460053818e8014e064e005382948014e0a920053805a8014e01620053806e8014e0a56005382968014e0a620053829a8014e0a720053829e8014e0b22005383f18014e0e82005380318014e063e005385758014e14ee005380398014e0186005382a88014e038e0053803a8014e002a005380ad8014e02c2005380298069e13c601a784358069e057601a7816c8069e0bae01a7845a8069e05ce01a7804f8069e049601a7826480c82018707b50061c2b74018705450061c1d84018705290061c14ac0187052d0061c14c4018705350061c0c7c01870a770061c0c44018703130061c02d4018703150061c2bac0187047d0061c1fd4018705470061c1d6c018705bf0061c14fc0187053b0061c14dc018702bf0061c0a8c018700c300d3c21ac034f080500d3c0124034f05d700d3c0c6c034f084100d3c01b4034f007100d3c2234034f067500d3c0c64034f005100d3c1b74064100c383da8030e09de00c381928030e15ba00c382a38030e050200c383b08030e0fea00c381968030e163e00c380298030e093a00c380e28030e0f0a00c380bd8030e034200c380818030e0dbe00c382cd8030e063600c3817f8171200e703270039c1fd400e707b50039c2b7400e705450039c203c00e703310039c0cb400e7))
def a0 : List (Nat × Nat) := [(0,0x1f80e0056028c132090), (10,0x2e00e005181f40e206e030813c05e02d), (36,0x4a01fe0f9078830414609002480bc05a010), (1427,0x9403f01c00a3048018009804901800a4048011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159005dc02ec0187005301b9402ee094a00bb8404802ee159200bb826b81b2200a7039f0029c0fd400a7001304c8400ae094a002b8253800ae0946002b83af800ae09da002b8254800ae07aa002b8492800ae015e0a6c8004c0004001307b50004c2b74001305450004c0c4c001303110004c1294001304a70004c128c0013075f0004c0b6c001304e70004c12a40013035d0004c106c001307710004c246c001304150004c0ddc001304c10004c14f4001301bd0004c04f4001300090015c014c0057002b005dc0bbc01770905005dc02ec018704d30061c06e40187010b0061c030c0293017f00a4c060c02930a1300a4c0fcc0293080900a4c1fdc029303e300a4c0b9c10b5010b83da8042e0626010b817c8042e1452010b8085824c2018706a30061c19f4018703070061c0b9c0187008b0061c1ee407c5002b83b8800ae0a7a002b816d800ae094a002b8253800ae0946002b83af800ae0952002b848d800ae0836002b83da800ae15ba002b82a2800ae0eb6002b83f6800ae005600c3831e8030e037200c383518030e0cfa00c381838030e05ce00c380458030e0f7203e28029c130400a704ed0029c12a400a701030029c041400a704130029c104400a702c50424400ae0f6a002b856e800ae0a8a002b816d800ae094a002b8253800ae0946002b83af800ae0952002b848d800ae0ee2002b829e800ae0eb6002b83f6800ae0836002b8259800ae0962002b8185800ae0302002b80c1800ae0e9e002b81f9800ae0992002b8403800ae1012002b83fb800ae0446002b847d800ae07c6002b8173800ae044e002b816b800ae159e002b800e800ae02da002b833d800ae0352067e8004c10540013013d0004c06f4001307710004c14f40013047d0004c1d6c00130a550004c1064001303a30004c1274001304730004c01fc0013012f0004c21b4001305850004c05f4001301a30004c060400130a610004c24140e9d000183da8000615ba000182a28000606220001825280006094e00018251800060ebe0001816d800060952000183fa8000615ee00018260800061602000185868000600020009817d8002600a60009803e80026061e0009816380026058a0009816080026163e000982f4800260012002b820a800ae0832002b848d800ae06ee002b820d800ae0772002b83b8800ae068a002b820b800ae118a002b809e800ae0102002b83ff800ae093a002b823f800ae001e002b829e800ae12c2002b8335800ae1276002b822e800ae08a2002b8229800ae02fa002b80d1800ae02fe002b80c0800ae120a002b8581800ae1426002b8520820c2001304eb0004c139c001305e50004c0c3c001307b50004c2b74001305450004c151c001303130004c0c440013075b0004c02cc001304ef0004c02c4001300e10004c1e1c001300630004c00240057077f0015c0f14005703bb0015c0f1c005703c30015c0dbc005703bf0015c14c4005702510015c12740057012d0015c11fc005705350015c14e40057053d0015c20a4005707ed0015c1d2c005701810015c03fc005708ab0015c1d0c005701350015c06e400570a4f0015c058c0d45000983da8002615ba000982a28002609ce0009818980026062200098059800260f0e000980318002601c20009805a80026061e0009801580026069a000983ab80026087a000981c1800260872000983a080026025a00098007800260102000982c8800260cda0009829e8002602a20009829c800260a6a00098298800260a5a00098295800260a52000983e0800260d020009816480026001200c383a380eba00fb01fd003ec1ed400fb0545003ec151c00fb0313003ec139c00fb04a3003ec01cc00fb04d3003ec137400fb04db0396401ce0f6a00738189801ce062200738276801ce09520073812881b0200c704ed0031c1ffc00c704350031c10ec00c705490031c15440ff5002b8187800ae09d6002b8273800ae0bca002b83da800ae15ba002b82a2800ae01c2002b8189800ae0622002b8058800ae016a002b82a3800ae094e002b8252800ae0946002b8254800ae0bb6002b8031800ae0a6a002b8298800ae0a5a002b8295800ae0a52002b82b2800ae001e002b8039800ae0692002b821a800ae0876002b821b800ae0f82002b8015801f614ce007d83be801f60012007d8227801f600fa00c384f58030e009608828015c14d4005705310015c14b40057052b0015c14a4005707b50015c2b74005705450015c0c44005703130015c02d4005707c10015c003c005707730015c2c740057002b0061c1ddc018709bd0061c060c018700a70459400ae0ee6002b8298800ae0a5a002b8295800ae0a52002b83da800ae15ba002b82a2800ae0622002b8189800ae016a002b83e0800ae001e002b8059800ae094e002b8252800ae0946002b8254800ae0bb6002b8293800ae100e002b8404800ae0fee002b82b6800ae0eea002b8173800ae005609d28039c14d400e705310039c0c3c00e7047d0039c1ed400e70add0039c151400e700e10039c0c4400e7013d0039c020400e709610039c21dc00e7044f0039c056400e7077d0039c189400e70a670039c1e4c00e709bd0039c090c0fed006383ad8018e0b7e006383da8018e09da0063829c8018e135e006385058018e0a7a006382c88018e1022006384148018e0e82006382a48018e0e96006382a88018e0f9e006383d68018e03020063824e824ea00a700010029c0bec00a70b0d0029c1fd400a707b50029c2b7400a705450029c151c00a703130029c0c4400a7075b0029c13b400a704eb0029c139c00a704a90029c129c00a704a30029c1d8400a7032f0029c0c8c00a7031d0029c14a400a704ef0029c02c400a7047d0029c14ac00a703250029c14b400a702510029c1b0400a70afb0029c292c00a705310029c0c3c00a702c70029c0b1400a703310029c17a400a705350029c179400a703290029c0cb400a701490029c14e400a708c50029c04f400a7049d0029c04b400a7053d0029c22ac00a708290029c06040e95) (ReplayFast.packedGroup 3 0x149823e805260eb6014982df805260a7e0149829d805260a6e01498299805260a5e0149825380526094a01498251805260952014982ed805260a4e014983af805260842014984918052611e601498009826520217013d0085c141402170a2f01e84030e030600c381858030e0f6a00c381888030e062600c381278030e0a1a00c3856e8030e0a8a00c382768030e095200c382538030e005600c3805d8030e052200c3814b8030e052a00c3826c8030e0c5e00c3831d8030e0d9e00c384048030e0fee00c381738030e146e00c3852e8030e0cfe00c3829a8030e0f5a00c380b281dd20177013d005dc11f4017707b5005dc143401770add005dc151401770621005dc187c017702fd005dc21b40177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc382a38030e051200c381888030e062600c381278030e0a8a00c380fc8030e039600c3854a8030e14ae00c383718030e05c600c381058030e03aa00c3813d8030e04ee00c381398030e029200c380158030e01860163805d8058e052a0a2880a4c1ed40293050d00a4c2b740293054500a4c06ac029301b500a4c052402c700bb00b1c0a540215) (ReplayFast.packedGroup 0 0x30e030600c382538030e094600c383da8030e0a1a00c382f58030e15ba))))
def a1 : List (Nat × Nat) := [(0,0x7e028c120018), (4,0x3f81f80f0064030414609c037012005a018), (21,0x5f81fc0f0057028c13c08003f81f40e004f), (41,0x4b01980ba054028c0d803c01d00c005a01d), (49,0xe2a0fe078028c0de04f), (57,0x4001c20cf0668304146099), (62,0x4001c20c8060828c132040), (93,0xfe07e03601a00c906303041700a8051828013c09c04c822010007d03880e806002d), (97,0xfe07e03c01920c105c02b014609c04c824410007f03e81ec0dc02d), (133,0xb803801980ae05182000fa071037013c06002d), (164,0x5fc1fc0fc07803401920c606082e015c0a8051828013c09c04c822010007d03700e806002d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16582b28059603820165818780596058e0165816180596082601658514805960832016580818059603e6016581f980596100e016584048059611f6016581f1805961302016580b28250a03e7081d00f9c06e40dd101c183ad807060b7e01c1829f807060a9a01c1829a807060a6201c18296807060a5601c182948070608fa01c181e780706068a01c18260807060f6a01c182a28070600fa01c18124807060e6201c1820980706145201c182648070605ce01c180df8070607e601c184de807060a4601c180d580706035a0a7880d4c2b7403530b1f00d4c0b0c163501a780fc8069e043a01a783da8069e15ba01a782a38069e051a01a781898069e062201a782758069e09ce01a782868069e049e01a782f88069e152a01a7854d82c7a029f07b500a7c2b74029f054700a7c0004029f028d00a7c0c4c029f031100a7c103c029f036b00a7c1074029f021d00a7c07e4029f04c100a7c1434029f024f00a7c072c029f0a9500a7c2164029f0297058f405360f6a014d82a2805360a8e014d80c080536094a014d8253805360946014d83af8053600c6014d8361805360296014d83e780536143608cc80a5c053c0297014d00a5c052c034f077300d3c293c0a69018183da8060609ce018182a1806060f0e018182c881e3a001300010004c1ed400130add0004c15140013075b0004c16fc001304a50004c129c001304a30004c1d7c001304a90004c00240303040900c0c23f40303077900c0c0d6c0303040300c0c103c0303013d00c0c06f40303047d00c0c20b4030309ef00c0c05b40303037500c0c04140303001300c0c05fc030303a100c0c23c40303044f04b0405fe0396017f83da805fe0a8a017f8257805fe095a017f8461805fe11b6017f8171805fe081a017f8282805fe093a017f80d18166a02db01cb00b6c1ed402db054700b6c0a2402db054500b6c102402db075b00b6c16fc02db077900b6c27bc02db031300b6c12bc02db04ad00b6c07cc02db008b00b6c0e8402db04c500b6c192c02db025b042c4022e05ba008b82278022e00fe008b84b08022e0596008b830d8022e0c2e008b80eb81912001300010004c1ed400130add0004c15140013075b0004c16fc0013053f0004c14ec001305370004c14cc001303110004c129c001304a50004c128c001304a90004c176c001300090045c022c02db036900b6c0d9402db056300b6c0d7402db036b00b6c0d8c02db047d00b6c14ac02db050d00b6c02ec02db013d00b6c06f402db057500b6c0d7c02db016d00bfc113c02ff007f00bfc036402ff018300bfc141402ff096100bfc068c02ff00c9031e4022e03ea008b82678022e0f6a008b856e8022e0a8a008b82a38022e0626008b82528022e094e008b82518022e0ebe008b816d8022e09ce008b82548022e0982008b839a8022e0956008b858f8022e09e6008b81828022e1516008b82698022e0836008b848d8022e082a008b81418022e039a008b84318022e08fa008b809e8022e037a008b82cc8022e0dc6008b82098022e05ee008b81d18022e01c6008b82cd8022e00fe008b80d1819aa001300010004c1ed400130add0004c1514001305470004c00240117050d0045c0a24011700bb0045c022c02ff03af00bfc109c02ff036900bfc10fc02ff038300bfc10e402ff044f00bfc01fc02ff013f00bfc004c02ff00d900bfc07e402ff0a5700bfc11ec02ff096100bfc09ec02ff030f00bfc070402ff072502184022e0f6a008b81888022e0626008b81278022e0002008b856e8022e0a8e008b82768022e0952008b8045805fe061e017f80a4805fe153e017f84ba805fe06ce017f80e180d8a0293014900bfc10ec02ff01bf021540526038e014980de810ca018703a90061c071c074d008b80008022e0176008b82528022e094e008b82518022e0ebe008b80a48022e02fe008b84638022e0186008a80bfc000402ff014900bfc07e402ff07b500bfc2b7402ff054700bfc0a2402ff050d00bfc0c4402ff031300bfc093c02ff0a9500bfc082c02ff02e300bfc11f402ff054500bfc129402ff04a700bfc128c02ff075f00bfc113c02ff017f00c0c030c0303038500c0c10ec030308cd00c0c10a40303072100c0c004c0303015904ca405fe03f2017f83da805fe15ba017f82a3805fe0512017f8286805fe0622017f8189805fe049e017f854a805fe05c6017f823e805fe0116017f81c2805fe0876017f8214805fe027a085280a4c11f40293000100a4c02ec029307b500a4c1434029304a700a4c1294029304a300a4c12a4029305db00a4c0dac0293036300a4c1db40293035f00a4c0d44029300c304ac402ee095a00bb84d5829520117047d0045c129c011704a30045c1ed40117050d0045c17ac01170add0045c151c011702890045c0c44011703130045c093c011702cf0045c15140117075b0045c16fc0117053f0045c14ec011705370045c14cc0117052f0045c1294011704a90045c176c011705270045c1d7c011701f90045c072c01170a950045c295c011706e30045c0b8c0117020b0045c0754011702770045c022c017700bb00a4c10840293092300a4c23cc0293014100a4c113c10a500bb823e802ee0f6a00bb82a2802ee0a8e00bb8252802ee094e00bb8251802ee0ebe00bb84a0802ee0f3a00bb8464802ee12b203708045c1304011707b50045c2b74011705450045c05240117002b0045c02ec011702970045c0a5401170a290045c1a8c0117067d0045c022c02ff02e700bfc1bfc02ff07f701ef4030e0f6a00c382868030e000200c3824d8030e030600c380b68030e098200c280b6c1ed402db0add00b6c151402db075b00b6c16fc02db053f00b6c14ec02db053700b6c0c4c02db031100b6c129c02db04a500b6c128c02db04a900b6c176c02db033300b6c158c02db036300b6c0d7c02db035900b6c14ac02db05c300b6c02e402db00d900b6c201c02db080900b6c1fdc02db052d00b6c0d3c02db035700b6c0b9c02db022700b6c15e402db0acf00b1c01d41345) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c1824e80706037601c180e0807f60baa01fd8163807f60b3a01fd812d825da0383035500e0c1d6c038305bf00e0c14fc0383053b00e0c14dc0383053300e0c129c038304a500e0c128c038304a900e0c176c0383056300e0c14ac0383057500e0c01c40383035f00e0c0da40383047d00e0c00040383036100e0c2b9c0383070100e0c1db40383019900e0c004c0fb50165810e805960f6a0165856e805960a8e0165836180596029a016582a2805960eb6016582df805960a7e0165825380596094a01658251805960952016582ed805960ebe016580fc805961186016580d3805960836016582a680596079e016581d1805960a6a016582278059600e201658298805960a5a01658295805960352) (ReplayFast.packedGroup 2 0x59615ba0165800080596029a0165800480596029e016583da805960a8e0165836180596051a01658189805960622016582768059609d6016582738059609520165810e8059602ca01c181b48070606ba01c1828680706049e01c1854c807060be201c1854d8070606ce))))
def a2 : List (Nat × Nat) := [(4,0xfe07e03c01580a3037012005a018), (69,0x78034019e0c0056028012208804001c40dc06c02800f005a029), (93,0x1e00c906082a4146091), (97,0x3c01c00a805182040fa028), (164,0x1fc0f0070028c10207d), (165,0xae05181fc0de04f), (166,0xfe05182440de040), (167,0x7f03f01e20ac05181f8090018), (177,0x2b810007203881b80c805002680f806e02f016804801c004), (178,0x7f03f01820ac051812005a018), (182,0x1e00c906002b014609d04c824410006e036010007802d), (191,0x3241800a9051826412208003e81c40dc06c02e013408003c), (192,0xe280a3), (211,0x7e03c41920c1056028c132091), (212,0x3f01e20c1058028c13a099), (249,0x8003f81f40f206e02f017007602f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f81b28053e0ac6014f83c18053e06a6014f81ae8053e06c6014f81b08053e0a92014f82958053e0a1a014f805d8053e01c6014f82968053e0aea014f81af8053e0a62014f803f8053e0b86014f829a8053e0a72014f829e8053e0b22014f801f8053e0aba014f81ab8053e10d2014f84358053e15e20366809fc1ed4027f0add009fc151c027f0313009fc0c44027f014f009fc093c027f0289009f4053e01a6014f83da8053e15ba014f82a28053e0eb6014f82df8053e0a7e014f82768053e0836014f82a68053e0772014f83b88053e068a014f820b8053e082a014f82098053e0746014f829a8053e0a7a014f82a48053e029e015f82988057e10d6015f82968057e07c6015f82958057e0a52003e8069c085c1185003f82c8800fe038e003f8071800fe027a003f823e800fe0f6a003f8188800fe0eb6003f8275800fe09d2003f8273800fe089e003f803f800fe08d6003f84cf800fe02ae003f80ac800fe02be003f80d1800fe0e56003f84c8800fe12fa003f8393800fe0fbe003f83f1800fe007e00d383918034e0d1600d382ae8034e142600d382238034e089200d384348034e092a00d280a7c106c029f041500a7c071c029f013d00a7c11f4029f07b500a7c2b74029f054500a7c2954029f0b1f00a7c1064029f03a300a7c0ddc029f049d00a7c04bc029f007f00a7c040c029f059b00a7c068c10d9013f80fc804fe0f6a013f856e804fe0a8a013f82a3804fe094a013f8253804fe0946013f83af804fe09da013f8274804fe09ce013f8254804fe0a1a013f80e5804fe0176013f80a7804fe163e013f82fd804fe14ae013f854a804fe03aa013f80eb804fe04ee013f8171804fe0c42013f8179804fe0522013f826c804fe034e013f80b2804fe078a013f8213804fe0706013f821c804fe075e013f8481804fe08f6013f8009804fe1476013f809f8083615fe020d82278258202cb01f900b2c2c7c02cb0a9500b2c0b8c02cb07b500b2c2b7402cb054500b2c0594041b04210106c0de4041b041f0106c0eec041b07d30106c04f4041b07b30106c038c041b066b0106c040c041b010d0106c05840d2d01a782768069e0faa01a7821a8069e07aa01a782a48069e0aa20a1a80b2c07e402cb0b1f00b2c2a5402cb02e300b2c1ed402cb0add00b2c151402cb04a500b2c129c02cb04a300b2c1d7c02cb04ed00b2c12a402cb016500d3c0ef4034f092100d3c0dec034f03a700d3c11f4034f014100d3c1ecc034f00d900d3c004c034f044f04b04059603f20165858f80596152a01658171805960eb6016582df805960a7e0165829d805960a6e016582998059609da016580b28069e0a5601a782968069e0aee01a782988069e08fa01a7829a8069e0a7201a785558069e0a7a01a782408069e0b2201a782a48069e0e8201a782a88069e0f5a01a7824e824aa02cb07b500b2c2b7402cb054500b2c035c02cb010100b2c0c4402cb031300b2c02dc02cb01f900b2c2c7c02cb0a9500b2c0b8c02cb04a700b2c129402cb04a300b2c12a402cb05db00b2c149c02cb056500b2c11fc02cb016500d3c1d04034f059100d3c2614034f053d00d3c14e4034f053500d3c14c4034f052d00d3c1dfc034f077d00d3c15b4034f014100d3c004c034f044f00d3c00b4034f068900d3c047c0a0d016582768059602ca01a7821a8069e0a92055080a7c072c029f04c100a7c07e4029f04a500a7c2a2c029f086b00a7c0aec029f029700a7c1cd4029f063f00a7c1bf4029f0a5700a7c0ab4029f01d50364400260002000983da8002615ba000982a2800260a8e000983ad800260b7e0009829f800260a760009829b800260a66000981898002606220009825380026094a00098251800260952000982ed80026029a000980048053e076e014f83bf8053e0aee014f81e28053e06a6014f81dc8053e078e014f82988053e0a56014f80fc8053e0a1a014f81278053e0512014f80d38053e0a6a014f81dd8053e077e014f829c8053e138e014f84f78053e0276014f80de8053e0a7a014f82c88053e0e82014f80a7808360ad6020d80b2808361516020d839a808360aca020d852b80836152a020d80ea8083603ae020d8171808360712020d81d8808361312020d80168262a02cb01f900b2c129c02cb04a500b2c128c02cb04a900b2c176c02cb0b1f00b2c1eb402cb056500b2c2a5402cb049d00b2c11fc02cb02e304954053e0176014f80e58053e0f6a014f82a38053e0512014f81888053e0626014f81278053e03f2014f82a28053e09da014f82748053e09ce014f82548053e12ea014f814a8053e058a014f839b8053e0bf6014f852b8053e04ee06208004c2b74001300010004c0534001307b50004c151c0013075b0004c16fc0013053f0004c14ec001304a50004c129c001304a30004c1d7c001304ed0004c12a40013000900a7c0a34029f06c300a7c053c02cb01650106c15cc041b08fd0106c1de4041b035b0106c100c041b03cd0106c14c4041b047d0106c14e4041b09af0106c27c4041b082d0106c1f64041b077d0106c14f4041b01410106c113c041b00710106c0834048701fb0121c1754048709370121c1f240487040d0121c237c048702f70121c1274048704730121c166c048701970121c066404870a6f0121c29c41425020d83ad808360b7e020d83da8083615ba020d83bc8083613ce020d81a1808360a8a020d81e6808360a7e020d829d808360ae6020d8298808360a5a020d8295808360a52020d850f80836138e020d829c808360a7a020d83f6808360efa020d80388083613e2020d825480836094a020d8253808360946020d83af8083611fa020d8203808361392020d856f80836037e01fd83ad807f60b7e01fd83da807f615ba01fd82a2807f60ef201fd8203807f6139201fd8286807f6095201fd8252807f6094e01fd8251807f60ebe01fd847e807f60a8e01fd8573807f606ea01fd84f1807f605b201fd8016807f614ae01fd80ea80e42038304ed00e0c12a4038301fb00e0c175415a9) (ReplayFast.packedGroup 3 0x5450009c1d6c002705bf0009c1294002704a70009c128c0027075f0009c13b4002704eb0009c13a4002704e70009c12a40027013f0009c1024002708fd0009c1de40027040b0009c0d6c002704030009c0edc002704070009c04f4002700e30009c071c002705390009c27c40027082d0009c15240027047d0009c14f4002701010009c16440027055d0009c21a40027016d0009c05fc002703750009c0e84002708f10009c004c029f044f04b0404fe0012013f8000804fe0f6a013f856e804fe0a8a013f83ad804fe0b7e013f829f804fe0a76013f829b804fe0a66013f8253804fe094a013f8251804fe0952013f82ed804fe09da013f8275804fe09d2013f8273804fe027e014f81b48053e0666))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13f8274804fe09ce013f8254804fe0812013f847e804fe0ef2013f8205804fe06b6013f81db804fe1196013f8422804fe0a72013f84f8804fe13de013f82a4804fe03f6013f83e4804fe0396013f82d6804fe08fa013f829e804fe05ee013f8187804fe0b22013f82ae804fe10d2013f80bf804fe011603a08009c0004002707b50009c2b740027) (ReplayFast.packedGroup 1 0x4fe0f6a013f8286804fe0002013f856e804fe0a8e013f8145804fe0a8a013f83ad804fe0b7e013f8252804fe094e013f8251804fe0ebe013f8276804fe09d6))))
def a3 : List (Nat × Nat) := [(4,0x1fc0fc056028c090018), (9,0x3f01e00e0056028c090018), (31,0x3ab1abcb000a303e81c40c204f01b80b4052012), (105,0xc1054828c132091), (159,0xfc07803841bc0c906002b0146018), (211,0xf0057028c0de04f), (224,0x8003841a80d0067828c132091), (254,0x16007e03801a00c906002b81500a304c824410005e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8296800ee0a56003b8294800ee08fa003b81a1800ee094a003b8253800ee0946003b83af800ee0952003b8227800ee00fe003b8098800ee10c2003b8458800ee02ae003b80ac800ee0346003b84c8800ee0fbe003b8001800ee14c6003b8346800ee0c66003b8206800ee08be003b8235800ee0076004380218086e15de021b81f08086e11f2021b85278086e07e2021b81198086e123a021b83de8103a027f07b5009fc0c4c027f0311009fc02cc027f04e7009fc2b74027f0779009fc14e4027f053d009fc1644027f055d009fc1d6c027f05bf009fc14fc027f053b009fc15cc027f0531009fc14b4027f052b009fc14a4027f0547009fc13bc027f04a5009fc129c027f04a3009fc1d7c027f08cb009fc0a0c027f04ed009fc102c027f0549009fc26bc027f03b7009fc0d0c027f04a9009fc23f4027f00b5009fc1514027f06c3009fc0f34027f0a77009fc287c027f0165009fc0e84027f0071009fc04fc0437040f010dc057c0437020d010dc05fc0437030f010dc06fc043701c10203408360eb6020d82df808360a7e020d829d808360ae6020d817380836015e020d851a80e4202ff0a1f00bfc28dc02ff01ad03f74057e00e2015f82278057e015a015f845a8057e00da0916809fc2b74027f0165009fc0e84027f07b5009fc151c027f06c3009fc0f34027f0779009fc14e4027f053d009fc13bc027f04a5009fc129c027f04a3009fc1d7c027f08cb009fc0a0c027f075b009fc16fc027f09af009fc0edc027f04a9009fc23f4027f0311009fc0c4c027f00b5009fc02cc027f02a3009fc05b4027f01c1009fc101c027f017f009fc04fc02bf02ff00afc0aac02bf020d00afc103402bf08e700af40836079a020d803880836089e020d83da808360622020d818980836016a020d81a1808360a8a020d83ad808360b7e020d829f808360a76020d82b9808360a62020d8296808360a56020d829480836143e020d83bc8083614ee020d84d7808360816020d805980836098e020d83f880836041a021b81f08086e116a021b80368245a041b07b50106c1d6c041b05bf0106c1de4041b09af0106c1fc4041b04ed0106c12a4041b05470106c145c041b05450106c29dc041b053f0106c14ec041b05730106c14c4041b052d0106c14ac041b05290106c11f4041b03430106c1ef4041b02af0106c08d4041b06390106c1904041b03f10106c0c2c041b03050106c0144041b084b0106c066c1439017f83da805fe15ba017f82a3805fe0546017f81db805fe079a017f81d0805fe00e2017f8227805fe0686017f82a2805fe0eb6017f82df805fe0a7e017f829d805fe0ae6017f8298805fe0a5a017f8295805fe0a52017f850f805fe0ef2017f853b805fe0952017f8252805fe094e017f8251805fe0ebe017f847e805fe08fa017f84d7805fe0816017f830a805fe0c26017f8558805fe05fe017f817e805fe0fe2017f8009805fe07c2017f83de805fe046a017f81f8805fe00a2017f850e805fe00de068e80b6c1de402db053900b6c14f402db030f00b6c0af402db02b900b6c101c02db015f020640596043608c280afc11f402bf007100afc11cc02bf06df00afc05d41505013f83da804fe0a8e013f8151804fe09da013f8254804fe0eb6013f82df804fe0ef2013f84d7804fe0a2e013f8188804fe0626013f805a804fe0686013f82a2804fe0a7e013f829d804fe0ae6013f8298804fe0a5a013f8295804fe0a52013f81e6804fe143e013f853b804fe09de013f8252804fe094e013f8251804fe0ebe013f8465804fe0816013f8059804fe05d2013f8274804fe09ce013f830a804fe0b8a013f8314804fe05c6013f81d0804fe05fa013f82fb804fe098e013f83f8804fe0026013f81f0804fe0f7a013f8157804fe046a013f831c804fe138a013f81f8804fe09ca013f8271804fe1406013f81658190a002708b50009c01b411c900098000800260f6a0009856e800260a8a000982a3800260eb6000982df800260a7e0009829d8002606260009818880026094a00098253800260946000983af8002609d600098273800260952000980048004e0026013f8146804fe0d86013f8151804fe027e015f82868057e049e015f82f88057e029e015f82b98057e11fa015f83bc8057e0686015f81ad8057e076e015f84658057e079a015f82988057e0a72015f84f38057e13e2015f84e38057e0fb2015f853b8057e0a5a015f83be8057e0a7a015f82958057e00e2015f82948057e143e015f80af8059603820165857980596080e0165814f8059601ae016583f18059611ce0165856f807f202bf075b00afc16fc02bf07b500afc2b7402bf077900afc279c02bf034300afc151402bf054700afc1b0c02bf03cd00afc14fc02bf053b00afc15cc02bf053100afc14b402bf052b00afc14a402bf0a1f00afc1f6402bf077d00afc01c402bf053900afc14f402bf0a7700afc271c02bf09f100afc143402bf04a500afc129c02bf04a300afc1d7c02bf08cb00afc12a402bf08fd00afc0a3402bf030f00afc0af402bf040700afc035c02bf07e300afc2b7c03f9014f81468053e043a0b0e809fc1ed4027f0add009fc151c027f0001009fc004c027f06c3009fc0a34027f0009009fc1514027f0313009fc1294027f04a7009fc128c027f075f009fc13ac027f04e7009fc12a4027f035d009fc100c027f03b9009fc0f3c027f01f9009fc034c027f021d009fc0afc027f03a3009fc2c3c027f0731009fc01c4027f05f1009fc09ac027f0229009fc08c4027f022b009fc2b04027f03f3009fc23ec027f03e3009fc0b24140d001380048004e15ba00138009804fe027e014f81ae8053e0806014f8160801f2027f07b5009fc2b74027f0547009fc0a74027f0001009fc0a2c027f0545009fc0c4c027f0311009fc1434027f024f009fc04fc029f01ff00a7c0b04029f0b0900a7c02ec029f0a3d00a7c2b5c029f036900a7c0d4c029f036300a7c0d7c029f035100a7c0d9c029f01d700a7c0364029f007f00a7c069c15e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3110021c0c4c008700090021c02d4008700b30021c0ba4008700010021c2b74008705450021c151c0087075b0021c16fc0087053f0021c14ec008704a50021c129c008704a30021c1d7c008704ed0021c13ac008704e90021c139c008704b10021c12bc008704ad0021c12a4008705730021c23f4008707790021c102c008703430021c0d6c008703b70021c14c4008705390021c26bc008705490021c14b40087053d0021c14ac008705910021c14a40087055d0021c04fc008704090021c04f4008708690021c00ec008703a10021c230c008704c50021c07240087064b0021c0b8c008702090021c1d1c008702fd0021c2184008703cd0021c06d40087015b0021c287c0087004300efc145c03bf021b00efc0f8403bf08b500efc1f2c03bf02e700efc02ac03bf03f100efc0e4403bf01d500efc07b403bf0a7300efc181403bf01df026c4086e079a021b83ad8086e0b7e021b829f8086e0a76021b82b98086e0a62021b82968086e0a56021b82948086e0686021b83da8086e0a8a021b83de8086e05ce021b811a8086e143a021b841f80fc2008707790021c1ed4008705450021c103c008701bd0021c28dc008700ad0106400ee0f6a003b8189800ee0622003b8059800ee09ce003b83bc800ee0a72003b829e800ee0b22003b82ae800ee09d2003b82a2800ee09d6003b8276800ee0816003b82a4800ee10d2003b809e800ee01be003b83ad800ee0b7e003b829f800ee0a76003b82b9800ee0a62) (ReplayFast.packedGroup 0 0x21c1ed40087))))
def a4 : List (Nat × Nat) := [(4,0xfc056028c090018), (9,0x15c07203701a00c803e01b80c005e02d014804801c004), (29,0x60028c0fa071024810005a029), (33,0xfc06002b0146018), (167,0x1fe0f1076033c182091), (175,0xae03f81c80dc06402480dc05e02d014804801c004), (178,0xf1054828c132091), (182,0x4041fe0f1060028c0fa04902000bc05a029), (191,0x3ab1c5ccba58007f028c10007f03e813c07c03001780a4024004), (262,0x60028c13207f02000fc06c02f), (269,0x9703fc1f20c005b82b81580a30370100060004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e9011ac1ed4046b0545011ac151c046b0313011ac1294046b04a7011ac128c046b075f011ac13b4046b04e7011ac12a4046b04d3011ac2bec046b02350155c0d24055704350155c0ea40557042b0155c1524055702090155c15440557006d0155c05d405570a210155c1b7c0557009f0155c02ac055704370155c0fe4055709250155c0aec0db9023583da808d615ba023582a3808d6000202358251808d609ce02358004808d605d202358189808d609a602358141808d600860235814b808d603f2023582ef808d60a8a023583ad808d60b7e0235829f808d60a7602358253808d6094a02358254808d60bb602358293808d6043a0235815f808d6054602358553808d6154202358398808d60c2602358166808d605ce02358114808d605fa0235814d808d60ada02358150808d6046a02ab802880e7a0543044f0150c0824054309b50150c01b4054309bd0150c29dc1119029b829b80a6e0a66029b82ba80a6e08d609be814bc1ed4052f0311014bc0c4c052f00b5014bc13bc052f0545014bc151c052f04a7014bc1294052f04a3014bc12a4052f05db014bc0ccc052f0563014bc1e0c052f0363014bc0d7c052f0351014bc14ac052f0a1f014bc0944052f0209014bc14b4052f0aa7014bc01b4052f0531014bc0d3c052f088d014bc29dc0a690177809f805de048601778021805de0f6a01778188805de062601778004805de016a01778277805de016601778000805de15ba017782a2805de0a8e01778253805de094a01778251805de0952017782ed805de09da0177810b805de11860177825f805de142e01778199805de06ca017782b1805de0f06017781b1805de06be0177817e805de054201778295805de143e01778146805de054601778128805de06ce01778296805de154e0177828b805de093a01778237805de0a62017781a7805de0a6a01778055805de0a720177853b805de0a7a0177845a805de0b22017780bb80a5e0e82029782a580a5e0fe60297843980a5e038a0297807981a1a048700430121c1ed4048703130121c0c44048700090121c02c4048704ef0121c000404870add0121c1514048705470121c1d6c048705bf0121c14fc0487053b0121c14dc048705330121c14bc048704a70121c1294048704a30121c12a4048705db0121c13b4048702e30121c08cc0487047d0121c0174048700710121c08d4048708c30121c12fc04870a170121c0d94048705630121c0d8c0487035f0121c0bf4048702a10121c14ac0487028d0121c0afc048702a30121c0944048703670121c14b404870aa70121c145c0487049d0121c11bc048705310121c0d3c048705350121c14e40487053d0121c1644048707410121c152c048707f30121c21cc0487078b0121c0374048701c50121c03cc048708a90121c0b640487002d0121c27cc048704cf0467408d6008602358004808d605d202358000808d60f6a0235856e808d60a8a023582a3808d60eb6023582df808d60a7e0235829d808d60a6e02358299808d6094e02358252808d6094602358254808d60bb602358293808d6062602358188808d606a202358479808d60aea023583be808d60fd2023580fc808d6051a0235815f808d6029e023580d4808d60a5602358298808d604a20235832d808d6149a02358398808d60aca02358553808d6059a023581d3808d605ce02358114808d60ada02358086808d60ae202358016808d608aa02358010808d611260235804c8025a046700430119c1ed4046703130119c0c44046700090119c02c4046700b50119c13bc046700010119c2b74046705450119c151c0467075b0119c16fc0467053f0119c14ec046705370119c14cc046704a70119c1294046704a30119c12a4046705db0119c149c0467077f0119c15dc0467033b0119c0d4c046703bf0119c0eec046705310119c14ac046701f90119c1304046700d30119c0a34046702bf0119c053c046702a30119c06a4046702510119c14d4046705290119c29340467076b0119c1cc4046702490119c09ac046706130119c159404670aa70119c14e404670a1f0119c0ef40467046b0119c00e4046702e70119c08a4046702e50119c2b04046702fd0119c15b40467053d0119c1f8c046701030119c0ed4046702c90119c00b4046700210119c224c046700270119c013c0467065d0119c11940d21013f8021804fe0012013f8000804fe0f6a013f856e804fe0a8a013f82a3804fe01be013f83ea804fe027e02338061808ce05c6023383ca808ce00ea0233846180d4a018703030061c0ba40187075b0061c16fc0187053f0061c14ec018705370061c14cc018707b50061c0c4c018703110061c244c018702fd0061c04c401870a170061c1dac018707e90061c0d440187013d0061c09440187066b0061c2bec0185013f83da804fe15ba013f82a2804fe0faa013f8021804fe0622013f8189804fe0012013f805a804fe0166013f8000804fe0eb6013f82df804fe0a7e013f829d804fe0a6e013f8299804fe02ae013f80ad804fe027e023380e4808ce01a6023383ca808ce03be023382bb808ce0676023383b5808ce0a560233842b808ce0a520a1e80efc1f5403bf07b500efc0c4403bf031300efc02d403bf075b00efc16fc03bf053f00efc14ec03bf053700efc14cc03bf020900efc15d403bf033900efc14ac03bf01df0119c14a4143d020982278245a03bf07b500efc0c4403bf031300efc02d403bf00b300efc215c03bf03ab045a407260faa01c981998072606ca01c983c18072606a601c9850f8072600ea08b4809fc010c027f0009009fc0004027f0add009fc1294027f04a7009fc128c027f075f009fc0b9c027f009f009fc02ac027f013f00e4c0d4c0393035900e4c234c0393007500e4c07bc0393071900e4c0d440393044f048b404fe013e013f8173804fe0f6a013f856e804fe0a8e013f8189804fe0982013f8069804fe0f2a013f809f80726099201c98279807260b1201c985298072605760b1e809fc0ed4027f039f009fc113c122d) (ReplayFast.packedGroup 3 0x4a70032c129400cb04a30032c12a400cb05db0032c07e400cb00d30032c2bec00cb01a90032c2a8400cb07310032c0b3400cb02e70032c08a400cb022b0032c0f7c00cb03e50032c1bac00cb039d0032c0e3400cb00510032c043400cb002d0032c113c00cb00710032c1a3c00cb00650449405de057e0177810e805de06a6017781d9805de03f20177811581cc2027f0043009fc1ed4027f0009009fc13bc027f0001009fc0c4c027f0311009fc04fc02ef023500bbc094402ef01770119c0efc0467021d0119408d60f6a0235856e808d60a8e02358275808d609ce023582f8808d6029e042080bbc2b7402ef000100bbc002402ef004300bbc04fc02ef024300bbc05dc046b0297011ac11f4046b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x177856e805de0a8e01778553805de02ee0233823e808ce00ca023381ab808ce097a02338115808ce0f7202338397808ce056204fc8032c1ed400cb0add0032c151c00cb014f0032c0bfc00cb03130032c0c4400cb02510032c2a9c00cb02bf0032c087400cb05450032c1d6c00cb05bf0032c14fc00cb053b0032c14dc00cb05330032c14bc00cb) (ReplayFast.packedGroup 0 0x17783da805de062601778188805de04a201778021805de0002))))
def a5 : List (Nat × Nat) := [(50,0x7f83f01e20cd060828c13209101e00d805e02d), (97,0x2e00ff06783041580a304881f40e206e0280124060018), (159,0xff07e02b81580a303e80dc05e018), (187,0x1fe0fc07883341580a303e80d805e018), (228,0x12e05702b0146098038819009e03e01b80bc030004), (239,0x12e09402b81500a3038813c09203e01b80c005e02d), (260,0x4a009203701800bc05a029), (282,0xff07e03301820ac05182440e004c), (333,0x32f17441740b605702b015006801b80c005e00e), (336,0x2e815c0ac05181a009e04901f00dc06002f01680a403e00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b8296805ae0a62016b829a805ae0a72016b829e805ae0b22016b83a0805ae09da016b81b2805ae0a92016b80de805ae0376016b82a8805ae159a0366802ec2b7400bb014d002ec0ba400bb07b5002ec151c00bb04a5002ec129c00bb04a3002ec1d7c00bb075b002ec07e400bb00d3002ec05ac00bb08c7002ec1df400bb07e9002ec14c400bb0283002ec14d400bb0539002ec14f400bb0591002ec0174035f030f00d7c06fc035f007d02b5401760efa005d8298801760a6a005d829c801760a7a005d82c8801760f6a005d8188801760626005d805a801760672005d856e801760a8a005d83ad801760b7e005d829f801760a76005d829b801760a66005d82ba801760a56005d829480176143e005d81d58017605d2005d83f480176094a005d8253801760946005d83af80176118e005d83b5801760982005d8056801760166005d8254801760bb6005d827680176146e005d80d680176036e005d80dc80176116a005d846b8017605c6005d83ca8017600ba01af81d6806be075201af833b806be058601af8423806be035201af8022806be049201af82b5806be0aca01af8527806be099201af8081806be027201af83d2815c202d701f900b5c02b402d70add00b5c053402d707b500b5c0c4402d7031300b5c02d402d704ef00b5c02cc02d702e900b5c151402d7054700b5c1d6c02d705bf00b5c14fc02d7053b00b5c14dc02d7053300b5c05dc02d7077f00b5c15dc02d7033b00b5c0f1c02d703bb00b5c14c402d7052b00b5c0a0c02d7053500b5c14a402d70a1f00b5c070c02d70a3700b5c06dc02d701b900b5c235c02d703c300b5c06bc02d701ad00b5c1dfc02d7053100b5c14d402d7053900b5c14f402d7059100b5c1d0402d704ed00b5c0f0402d7054900b5c1d6c02d705bf00b5c14fc02d7053b00b5c14dc02d7053300b5c15dc02d7052b00b5c0eec02d7003900b5c11ac02d704c100b5c1ed402d705df00b5c2b7402d704a700b5c129402d704a300b5c12a402d705db00b5c0b6c02d7069b00b5c19dc02d7085700b5c0b8c02d7055100b5c06a402d7056500b5c0b0c02d7084700b5c092402d703bd00b5c132402d7010300b5c0ed402d707a500b5c016402d7083d00b5c05ac140101c381878070e037e01c3803e80ef202ef00ad00bbc1ed402ef031100bbc0c4c02ef00b500bbc01c402ef020900bbc01b402ef008f009f402b605ce00ad804f802b6015a017783fb81002027f0071009fc00e4027f046b009fc1ed4027f05df009fc2b74027f0545009fc1d6c027f05bf009fc14fc027f053b009fc14dc027f0533009fc14bc027f069b009fc204c027f0819009fc2b3c027f0a1f009fc14a4027f052b009fc15bc027f052d009fc201c027f05710298403ce008600f38004803ce000200f383da803ce15ba00f382a2803ce069a00f383ab803ce078a00f381b4803ce087e00f38069803ce015a00f381d7803ce00e200f38104803ce00da0a208032c010c00cb07b50032c0c4400cb03130032c002400cb00b50032c13bc00cb02e90032c000400cb0add0032c151400cb05470032c129400cb04a70032c128c00cb075f0032c12a400cb013f0032c0d3400cb07570032c0f1400cb07e50032c0da400cb07410032c286c00cb02510032c034c00cb05910032c0ebc00cb053d0032c01c400cb044f0032c14e400cb05350032c14c400cb052d0032c14ac00cb05290032c287c00cb00650079c177c01e709c30079c0b9c01e7009f0079c02ac01e703ff0079c240401e70a450529401960f6a0065856e801960a8a0065818980196062200658058801960eae006583a08019609520065825280196094e00658251801960ebe006582a38019605d2006583f28019604a20065857d801961206006584c28019601ba0065806980196075e00658038801960ef6006582208019609820065850d801960966006584388019607da0065858f80196087a00658115801960706006580998019601e6006583dc8019613ca006583978019608f600658183801960ace006581698019600ca0177805e805de08720177838681422027f0043009fc0024027f0001009fc1ed4027f0add009fc1514027f0547009fc04fc02ef017700e1c0c0c038700df00e1c1f540387023300e1c0d4c0387035700e1c01d4038704bd00e1c21ac0387022b00e1c030c03870a5500e1c0d9c038707b900e1c05f40387035100e1c1274038701c3011ac04b4046b0473011ac0c1c0d09023383da808ce15ba023382a2808ce027e023380bb808ce0faa02338004808ce01be02338021808ce09de02338000808ce0a8e023383ad808ce0b7e0233829f808ce0a760233829b808ce062602338188808ce094a02338253808ce0946023383af808ce095202338260808ce01a6023383ca808ce0186023380ac808ce02fa02338119808d6076602358487808d60eea023581ce808d60e3602358128808d60ae202358264808d6045202358529808d60b120235815d82c7a046700d30119c1304046702e90119c1ed404670add0119c151c046703130119c0c440467086b0119c08ac04670b1f0119c1ee4046703070119c08cc046b0251011ac22ec046b07e9011ac070c046b012d011ac11cc0b9d02338069808ce05d2023383da808ce062602338273808ce094602338269808ce15f6023383d9808ce0466023581d3808d6075a02358079808d6025a06308119c04c404670233011ac11cc0b9d023381e1808ce0e360233852980ff202ef004300bbc1ed402ef000900bbc13bc02ef000100bbc2b7402ef054500bbc151c02ef075b00bbc16fc02ef053f00bbc14ec02ef053700bbc14cc02ef052f00bbc0c4c02ef031100bbc129402ef04a700bbc128c02ef075f00bbc13b402ef04a900bbc08d402ef025100bbc05dc046703630119c0f9c046700d30119c2bec0467086b0119c26dc046703a90119c10ac04670b1f0119c10dc046709250119c11cc046700dd0119c0434046701c50119c03cc046709230119c1274046701330119c00b41151) (ReplayFast.packedGroup 3 0xf382c8803ce0a2a00f3804a803ce114200f383a0803ce08ae00f38376803ce0aa200f38244803ce159a00f383a7803ce14c20366802ec2b7400bb0001002ec019400bb014d002ec010c00bb07b5002ec0c4400bb0313002ec002400bb00b5002ec02cc00bb0545002ec129c00bb04a5002ec128c00bb04a9002ec176c00bb04ed002ec03cc00bb00ad002ec017402ef036500bbc158c02ef035300bbc0dac02ef054900bbc14ac02ef017700d7c14b4035f035100d7c14c4035f053500d7c14e4035f053d00d7c1644035f074100d7c05ac035f0a3700d7c06b4035f01b700d7c0724035f08d700d7c1544035f0acd01b3405ae094e016b8252805ae0946016b8254805ae0bb6016b82b1805ae0a56))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf38252803ce094600f38254803ce0bb600f383ad803ce09da00f381b2803ce0ac600f381a9803ce06ae00f381a8803ce0a9200f38295803ce08fa00f38404803ce142e00f380b5803ce0a5a00f381ac803ce05fa00f38298803ce030600f38053803ce00a200f3829a803ce0a7200f3851b803ce0a7a00f380d5803ce036200f380db803ce0372) (ReplayFast.packedGroup 1 0xf38021803ce0f6a00f38189803ce062200f38004803ce016200f38000803ce15ba00f382a2803ce094e))))
def a6 : List (Nat × Nat) := [(46,0x3f015c0ac05180dc05e018), (50,0x3fc1f80ae056028c05e018), (86,0x3f81f80c105180fc06e02f), (121,0x3f81f80ac05182600fe07d01b00bc050018), (159,0x26c12e07f03f01820ae05181b807c03701780b4052004), (225,0x1900c1056028c13208103f81f408002c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d80db801b600ba006d81ea801b6043a006d80d4801b606e2006d8032801b607a6006d836f801b60206006d81ec801b60586006d8124801b60972006d806e801b612fe006d834b801b6005a006d8075801b60716006d84dc815a200cb02c7003e4017601be005d83ca80176026209128023c0c3c008f01bf0023c01f407a5000380218000e0f6a000381898000e0622000380048000e0162000380008000e15ba000382a28000e0302000382528000e094e000382518000e0ebe000382758000e09d2000382548000e00ca000380a68000e00ba000380798000e02d6000380018011e069a004783ab8011e078a004781b48011e07da004783a08011e00e2004782278011e015e004784db8011e1012004785108011e1202004781ff8011e00de0047804e8011e08ee004780288011e0d1e00478023801b60ac2006d809b801b61252006d821c801b60042006d810e801b6035203828023c0274008f006d0023c02fc008f003d0023c04ac008f07110023c1c5c008f01690023c115c008f05c10023c1e34008f048b004a4000e02d6000380328000e00ba000380798000e15ba000380008000e029a000380218000e0f6a000381888000e0626000380048000e016a000382a28000e094e000382528000e0946000382548000e0bb6000380018011e0666004782b18011e0f06004781a98011e06ae004782958011e143e0047823e8011e00e2004782278011e1012004782968011e06b2004782988011e0306004780538011e00a20047829a8011e0cd20047829c8011e00da004780378011e013a0047829e8011e10fe0047804a8011e08ae0a808001c1ed4000703110001c0c4c000700b50001c02cc000702e90001c2b74000705450001c1d6c000705bf0001c14fc0007053b0001c14dc000705330001c13b4000704e70001c12cc000704af0001c12a4000704a70001c1294000704a30001c1304000700af0001c05dc0007077f0001c15dc0007033b0001c0f04000703b30001c070c000705310001c14ac000705490001c2024000705350001c15c4000705290001c14e400070a370001c287c0007053d0001c06b4000705910001c1574000707ef0001c011c000706770001c015c000700590001c154c00070a4f0001c000c018300c100d5c1c240357012b00d5c1c2c035702d300d5c0c1c043d00af8173802be014e00af8057806ae0fee01ab81ef806ae136e038e80bbc113c02ef007100bbc0b7402ef07b500bbc0c4402ef031300bbc02d402ef04ef00bbc02cc02ef02e900bbc2b7402ef054500bbc1d6c02ef05bf00bbc14fc02ef053b00bbc14dc02ef04ed00bbc139c02ef017700d5c201c0357080900d5c1dd40357057b00d5c0cfc035703e900d5c0e340357053500d5c14b40357054900d5c2b3c0357052b00d5c270c0357052900d5c16440357055d00d5c05fc0357030f00d5c06fc0357007d01f2405de00e2017783da805de062201778189805de016a01778059805de05d2017782a2805de0eb6017782df805de0a7e0177829d805de09da01778273805de02ee01ab81a0806ae0ae201ab83bb806ae07f601ab8298806ae0a7201ab82a4806ae0a5a01ab829e806ae0a5601ab82c8806ae0a5201ab82ae806ae02fe01ab8187806ae037e01ab803e80fda02ef044f00bbc01c402ef047d00bbc1ed402ef04ef00bbc0ba402ef054500bbc014402ef01af00bbc26dc02ef01ab00bbc2b3c02ef01770119c19a4046707810119c01b40467006f0119c027404670a710119c260c046704570540406be00a201af8227806be00e201af823e806be0f6a01af8188806be062601af805a806be0eb601af82df806be0a7e01af829d806be0a6e01af83ba806be0af601af819f806be0a6a01af8296806be0a7201af8295806be0a7a01af8294806be143a01af8036806be00de01af804e806be14e201af84c1806be08ae0a8080d5c01440357044f00d5c01c40357047d00d5c1ed40357031100d5c0c4c035700b500d5c1d6c035705bf00d5c14fc0357053b00d5c14dc0357053300d5c14bc035704a700d5c1294035704a300d5c12a4035705db00d5c149c0357033700d5c15b40357056f00d5c14b40357052900d5c14c403570a1d00d5c14d40357006d00d5c01bc0357009d00d5c14e403570a7100d5c260c0357053d00d5c115c150101778028805de03060177823e805de0f6a017782a2805de062601778089805de159e01778334805de035a0177804e805de0cfa01778496805de0a2a01778187805de037e0177816b805de00fa0177858a80dea02d7006500b5c017402d700f300b5c2b7402d7000100b5c053402d7004300b5c1ed402d7000900b5c13bc02d7054500b5c151c02d7018100b5c129402d704a700b5c128c02d7075f00b5c13ac02d704e900b5c12a402d7043f00b5c0dac02d708ff00b5c1f3c02d7042900b5c0fbc02d701f900b5c11f402d7007100b5c113c02d7028300b5c26dc02d7080900b5c0e6402d7040100b5c2b3c02d7005100b5c029402d70a0300b5c19a402d702cb00b5c01b402d7006f00b5c1c6c02d70a7100b5c10ec02d7056100b5c2b0402d7003d00b5c04ac02d702c90319403ce008600f38000803ce094a00f38253803ce094600f383af803ce02d600f38079805de06d6017780698231a02d7000100b5c0da402d700d301d7403ce008600f383da803ce062600f38188803ce001200f38059803ce05d200f38000803ce15ba00f382a2803ce0eb600f382df803ce0a7e00f3829d803ce0a6e00f38299803ce094e00f38252803ce094600f38254803ce0bb600f38293803ce09da00f38079805ae01a6016b82ba805ae0ed6016b83be805ae0fd2016b81d5805ae073a016b8298805ae0a92016b84db805ae1012016b829a805ae0ada016b82b8805ae0a72016b8057805ae0a7a016b82c8805ae02d6017780d8805de144e01778187805de037e0177803e815aa02d7005100b5c060c02d700af00b5c11f402d707b500b5c0c4c02d7051500b5c24b402d702d700b5c2c5406d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d84db801b6154e006d81e4801b6007e05508023c13b4008f03d70023c1524008f07730023c14d4008f03db0023c1ed4008f03130023c0c44008f00b30023c0ba4008f0add0023c1514008f075b0023c16fc008f053f0023c14ec008f05370023c0f74008f00470036c01b400df0a270037c0b9c00df07f70037c0f2c00df00a90037c028c00df038b0037c26dc0f11006d856e801b605d2006d81ed801b607ba006d8023801b60f6a006d82a2801b60ee6006d829a801b60a72006d829e801b60626006d8188801b60162006d83ad801b60fda006d80a6801b60b7e006d829f801b60a76006d829b801b60af2006d8069801b60efa006d8260801b603f2006d845e801b60a82006d80d9801b6036a) (ReplayFast.packedGroup 2 0x1b60ee6006d829a801b60a72006d829e801b60b22006d83a0801b60eb6006d82df801b60a7e006d829d801b60a6e006d82bc801b60a5a006d8295801b60a52006d8069801b60efa006d8276801b607ae006d82a4801b6067a006d845e801b60f6a006d82a2801b60a8e))))
def a7 : List (Nat × Nat) := [(1,0x1f80ae056028c05e018), (35,0x1fc0fc06082b81580a304c824409202e), (46,0x5c015c0ac054028c0fa071037013c092029), (50,0x3c41c20c8060828c132040), (54,0x7f830415c0a304f826412207d030810005c02d), (215,0x1740b605181fc0fa06e027812407c03b01b00bc05a029)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f80ad8017e0cd2005f802b829ea001307b50004c13bc001304a50004c129c001304a30004c1d7c001308cb0004c073c001305470004c0c4c001304b10004c12b4001308330004c191c001304b50004c12e4001304d10004c0bfc001303750004c002400bf0391002fc075400bf01ed032d4011e0f6a004783ad8011e0b7e004783bc8011e135e004782a38011e061e004780e38011e038204068004c1024001308c30004c0e84001301310004c1d6c001307b50004c1514001303130004c0c44001300b10004c1de4001305390004c14f4001300430004c13a4001304eb0004c13b40013040b0004c1524001300b30004c139c001305910004c1574001308690004c037c001306710004c05540011004380878010e0222074e8004c0084001304090004c230c001303a10004c04c4001304a50004c129c001304a90004c128c0013075b0004c16fc0013053f0004c14ec001305730004c14c40013052d0004c14ac001305290004c1ed4001303110004c0c4c001300b50004c1514001303430004c1ccc001304e90004c13ac001304ed0004c102c001305490004c02cc001304e70004c1de4001305390004c14f4001305910004c1574001308690004c151c001304ef0004c1d7c001308cb0004c0a0c001300df0004c02c4001305410004c224c0013067b0004c0b640013002d0004c0b4c001306190004c185c001304070004c1764001301d70004c0b24001302f30004c20ec001307990004c02f41351000380008000e0f6a0003856e8000e0a8a000382a38000e0eb6000382df8000e0a7e0003829d8000e0a6e000382998000e094e000382528000e0946000382548000e0bb6000382588000e095e000380048000e0086000380018011e0d86004780eb8011e0416004782d28011e0c56004781738011e045e004781168011e044e004781808011e008e005f81b48017e0ac6005f81a98017e06d6005f81b18017e069e005f81ac8017e0a56005f80c18017e01be005f80de8017e027a005f80898017e0ba6005f817e8017e0262005f850b815d2008f04eb0023c000c008f00430023c12c4008f04af0023c1ed4008f0add0023c151c008f00010023c082c008f05a50023c08bc008f02270023c1b44008f05450023c075c008f062b0023c09b4008f02710023c09e4008f03010023c08b4008f02e70023c1774008f06c30023c0c4c008f03110023c0024008f00b10023c0ba4008f04a70023c128c008f01f90023c1304008f00d30023c1864008f061d0023c0b24008f00970023c17ac008f06cf0023c0944008f02690023c18ec008f077b0023c011c00bf0383002fc1d5c00bf03c5002fc10fc00bf03ed002fc0ebc00bf0439002fc0ffc00bf0741002fc113c00bf0455002fc11ac00bf0131002fc01fc00bf0559002fc1a3400bf009b035c4011e05d2004782608011e012e004780698011e0f6a004782a28011e00de004780238017e073e005f81ef8017e08d600928023c0b2c008f02e90023c11e4008f00990023c011c00bf005f0036c11ac00d9009981d98026607ce009981ce80266089e0099806f80266027a0099803f8258200bf02e9002fc017c008d009783da8025e0626009782738025e0946009782678025e039a009782798134a012703b50049c0fe40127013104b3401b6094a006d8253801b60946006d83af801b60952006d847f801b60876006d80988259a00bf0455002fc11e400bf046b002fc060c00bf005f0036c01b4012701130049c0084012705250049c06c40125006f8187801be00fa01488036c129400db04a70036c128c00db075f0036c13b400db04a90036c0e2400db09250036c04c400db01bd04b34017e06de005f81be8017e0262005f80de8259a008f075b0023c16fc008f053f0023c14ec008f05370023c14cc008f04a70023c1294008f04a30023c12a4008f05db0023c149c008f075f0023c231c008f08f30023c0e1c008f039f0023c1fa4008f07030023c11e4008f04550023c0734008f01b10534400fe0596003f8253800fe094a003f8251800fe0952003f82ed800fe0a4e003f83da800fe0a7a003f83c0800fe0a72003f80e6800fe0a6a003f83bb800fe0a62003f8296800fe0a56003f82b6800fe0aca003f8081800fe005a003f8548800fe023609148001c010c000707b50001c0c4c000703110001c0024000700b10001c13bc000700010001c2b74000705450001c151c0007075b0001c16fc0007053f0001c14ec000705370001c13b400070003001fc0f6c007f0355001fc0ec4007f0579001fc22f4007f0773001fc0f5c007f03d1001fc07e4007f04c1001fc034c007f047d001fc14d4007f0283001fc1df4007f0539001fc113c007f053d001fc1644007f0741001fc011c007f030d001fc2bec007f03d3001fc1f8c007f006d001fc0e2c007f0acf001fc00fc00bf03d5002fc163400bf006f002fc087400bf02a3002fc06a400bf0ab9002fc092400bf0107002fc1cc400bf0613002fc0dc400bf02c9002fc132400bf02e7002fc08ac00bf02fd002fc00b400bf03cb002fc0f2400bf09ff002fc115400bf0893002fc008400bf046b002fc013c00bf0099002fc025c00bf005f0346400fe0f6a003f82a2800fe0a8e003f81aa800fe09de003f81e8800fe117a003f857d800fe07a6003f806e800fe0ee6003f829a800fe0a72003f829e800fe0eb6003f82df800fe0a7e003f829d800fe0a6e003f82bc800fe0a5a003f8295800fe0a52003f8069800fe0efa003f8276800fe07ae003f82a4800fe067a003f81d8800fe0faa003f83ca800fe0186003f801f8028e02fa00a383c48028e0dbe00a3843580f6200df07b50037c2b7400df05450037c2b3c00df030d0037c1dcc00df05350037c14e400df053d0037c164400df07410037c130400df01f90037c0f5c00df03db0037c151c00df04ed0037c0f5400df058d0037c087400df014f0037c06a400df02490037c1cc400df02ff0037c0dc400df04c90037c0b9c00df01030037c00b400df03cb0037c21441125) (ReplayFast.packedGroup 3 0x3f1002dc132c00b70843002dc28b400b706e5002dc0f3400b70799002dc21dc00b703a1002dc287c00b7015b002dc22bc00b70669002dc29ec00b7003d002dc016c149d00098204800260f6a000982a38002609de0009825280026094e00098251800260ebe00098465800260506000980238002609d2000982a28002609d600098276800260816000982a48002606260009818880026016600098273800260ef20009829c800260a7a000982c8800260aba00098434800260eb6000982df800260a7e0009829d800260ae600098298800260a5a00098295800260a520009806f8002606860009805a800260012005f81718017e041e005f81028017e0742005f81e68017e0262005f850f8017e1226))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e90004c1514001304eb0004c13b40013040b0004c1524001303130004c0c44001300b30004c139c001307790004c14e40013053d0004c16440013055d0004c21a40013075b0004c16fc0013053f0004c14ec001305730004c14c40013052d0004c14ac001305290004c073c001300df0004c0d0c001300b50004c12c4001304ad0004c002400b7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xadd0004c0004001300030004c23b4001304090004c0d6c001307b50004c151c001304ef0004c1294001304a70004c128c0013075f0004c232c001302830004c011c0013) (ReplayFast.packedGroup 0 0x13))))))
def a8 : List (Nat × Nat) := [(1,0x7e02b0146018), (4,0x3f01e00a303e812407c018), (31,0x1ab81740a304f024411a08003e818409e04c), (33,0xe046af02f815009e01f), (35,0xd0060028c13209104081f40e2040), (75,0x3201820b8051827412208d), (76,0xf005b02b01500a304001f40dc04f02480f006c00c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d80e0801b603f6006d814a801b60552006d852b801b604ee0620802dc12b400b70001002dc000c00b70047002dc085400b704b1002dc2b7400b70057002dc0fc400b704cb002dc17b400b702ff002dc1e8c00b702cb002dc01b400b707b5002dc1d6c00b705bf002dc1de400b709af002dc271c00b70539002dc14f400b70557002dc2b4400b70405002dc12a400b704a5002dc129c00b704a3002dc1d7c00b708fd002dc2a3c00b70375002dc041400b7047f002dc002400b70403002dc0d6c00b707d9002dc151c00b706c3002dc0a3400b70545002dc12cc00b70407002dc035c00b707e3002dc07f400b7011b002dc048c00b701a1002dc1a0c00b7063d002dc2a4c00b700c5002dc0c2c00b7002d002dc156c00b70223002dc078c0721005780368015e0006005780008015e008e005785688015e15ba005782028015e0952005782528015e094e005782518015e0ebe0057847e8015e151e005781ba8015e020a0057823f8015e0012005782018015e06b60057802b8016e05fe005a8036c1ed400db075b0036c16fc00db0add0036c1de400db09af0036c002400db04030036c0d6c00db04a90036c129400db04a70036c128c00db075f0036c23f400db05470036c000400db00470036c0a3400db00030036c0c3c00db01c10036c101c00db08e70036c06fc00db029f0036c103c00db02a3037a4015e042a005782588015e095a005782f68015e0c8e0057825a8015a00b70add002dc0d6c00b707b5002dc151c00b70001002dc011c00b706c3002dc0f3400b7005f002dc1d6c00b705bf002dc1de400b709e7002dc0d0c00b70545002dc14fc00b7053b002dc15cc00b70531002dc14b400b7052b002dc14a400b70a1f002dc14e400b7053d002dc164400b70741002dc29dc00b70003002dc2b4400b70405002dc12a400b704a5002dc129c00b704a3002dc1d7c00b708fd002dc2a3c00b70375002dc041400b7047f002dc002400b70403002dc072c00b709c7002dc26bc00b70215002dc0a3400b7005b0036c295c00db06170036c075400db02cb0036c0e4400db00430036c27fc00db002d0036c101c00db09370036c070400db040d0036c0af4157d005b83da8016e0a8a005b816c8016e03f6005b80f68016e080e005b81c88016e021a005b84288224a00af04b9002bc1ed400af0547002bc1b0c00af03cd002bc017c00af075b002bc16fc00af0779002bc279c00af0343002bc151400af053f002bc14ec00af0573002bc14c400af052d002bc14ac00af0529002bc287c00af01cb002bc2a3c00af0375002bc085400af028d002bc0c4c00af02cb002bc080400af0057002dc295c00b7060d002dc09f400b7025b03134015e0f6a005782a28015e05b2005780fd8015e03da005782038015e072200578086827fa008f00090023c000c008f00010023c1ed4008f0add0023c1514008f05470023c1d6c008f05bf0023c14fc008f053b0023c129c008f04a50023c128c008f04a90023c176c008f075f0023c13ac008f04e70023c12c4008f04af0023c12b4008f08ed0023c1024008f05730023c23f4008f07790023c0d6c008f04030023c14c4008f082d0023c072c008f050d0023c0a24008f052d0023c04ec008f05f30023c011c00af052b002bc016c00af04b5002bc0b9400af04cb002bc134400af06e7002bc0fc400af0565002bc0e8400af00570036c191c00db02cb0036c01b400df01d70037c169400df065f0037c18ac00df02e70037c0b6400df02a50037c2b2c146d006d81d0801b60812006d8274801b60f6a006d82a2801b609d6006d8276801b60816006d82a4801b60eb6006d82df801b60ef2006d84f8801b609ce006d829c801b60a7a006d82c8801b60aba006d8434801b60a7e006d829d801b60ae6006d8298801b60a5a006d8295801b60a52006d84f3801b613de006d81a1801b6079a006d83cc801b6143e006d802f801b60a0a006d8457801b602b6006d801e801b6111e0a4e802bc13a400af07b5002bc151400af04eb002bc13b400af040b002bc152400af075b002bc16fc00af0779002bc27c400af04e7002bc14e400af053d002bc164400af055d002bc21a400af053f002bc14ec00af0573002bc14c400af052d002bc14ac00af0529002bc279c00af0343002bc0b8c00af0205002bc141400af03cd002bc056c00af0a1f002bc017c00af0669002bc015c14f5005b82758016e09ce005b83da8016e15ba005b80048016e0002005b80018016e11da005b82018016e0a1a005b82f98016e0962005b82568016e0e92005b80e981b52001300030004c000400130add0004c1294001304a70004c128c0013075f0004c12a40013005b0004c160c00130ad10004c002411f9005b83da8016e09de005b81748016e0626005b82738016e0966005b82568016e0946005b82698016e0b7a005b845f8016e06be005b826f8016e099a005b8260812ea001300030004c0004001307b50004c2b74001305470004c1294001304a70004c128c0013075f0004c12c4001304af0004c12a4001308ed0004c0d6c00130009002dc0b9c00b7005b0036c017c00db08f90036c08140b49005f81738017e0eb6005f82df8017e0a7e005f829d8017e0ae6005f80528017e013e005f851a80e4200b70009002dc0b9c00b70add002dc000400b70003002dc23b400b70409002dc0d6c00b707b5002dc151c00b704ef002dc129400b704a7002dc128c00b7075f002dc232c00b70283002dc011c00b704e9002dc151400b704eb002dc13b400b7040b002dc152400b70313002dc0c4400b700b3002dc139c00b70779002dc14e400b7053d002dc164400b7055d002dc21a400b7075b002dc16fc00b709af002dc02c400b70557002dc073c00b7053f002dc14ec00b70573002dc14c400b704b3002dc12c400b704ad002dc0fc400b704cb002dc210c00b70a2d002dc1b9400b706d5002dc21e400b70225002dc1e6400b70877002dc099c00b7055b002dc0c2c00b701a3002dc166400b7063d002dc03fc06e9) (ReplayFast.packedGroup 3 0x6d8293801b60ada006d8259801b60586006d827a801b60976006d8168801b605fe006d82d0801b60596006d823f801b60e3a006d80c9801b60b36006d824e801b60e76006d8212801b601ae006d8086801b6005a081a802dc1ed400b70add002dc151400b7075b002dc16fc00b70539002dc271c00b7082d002dc14f400b70591002dc1d0400b7056b002dc1d5c00b700d7002dc040400b707e3002dc1a5c00b701b3051b4015e0002005780018015e008e0057810a8015e151e005783da8015e15ba005782a38015e051a005780048015e0a8a005783ad8015e0b7e005782588015e095a005783bc8015e06b6005782018015e135e005780e58015e00ae005b81f88016e0996005b82f68016e00b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d810a801b603f2006d8124801b6061e006d8163801b6057e006d83da801b60a8e006d8146801b609ce006d8568801b60626006d8279801b609a6006d8256801b60962006d82f6801b60552006d80e5801b60a8a006d852b801b604ee006d8310801b605e6006d802d801b60a6a006d8298801b60a5a006d8295801b60aca006d8153801b615a6) (ReplayFast.packedGroup 1 0x6d8253801b6094a006d8251801b60952006d82ed801b60002006d8001801b6008e006d8547801b60012006d802b801b615ba006d846c801b605ce006d8260801b6099a))))
def a9 : List (Nat × Nat) := [(4,0x7e028c092018), (35,0x7e03c0146018), (43,0x7e0300146018), (45,0x65d07f03f01c00a3040016009003e), (47,0x30014609902000fc07602f), (54,0x1f80a304c81f40b8018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4782e78011e01ee004781838011e0c72004783058011e13be004781188011e064e004782b58011e07a6004781ca8011e074e004782c8827da005b07b50016c2b74005b05470016c0a8c005b02bf0016c0694005b01a10016c0c24005b00010016c1514005b03130016c0c44005b075b0016c13a4005b04e70016c17dc005b002d0023c0bbc008f02510023c2854008f06f70023c2bcc008f07fd0023c0bb4008f07e30571400b60f6a002d856e800b60a8e002d8151800b6057e002d8000800b608ea002d8184800b605aa002d8189800b609da002d8273800b60952002d8251800b609a6002d828b800b609ea002d82dd800b60c26002d8314800b604ce002d8135800b60012002d800e800b6060e002d838a800b60d4a002d807b8104a003b07b5000ec2b74003b0547000ec0a8c003b02bf000ec0004003b02d5000ec13ac003b0639000ec182c003b023d000ec08e4003b0241000ec08a4003b07b7000ec1b5c0b4d0009832a800260b6e0009831b8002609c2000981208182a000707b50001c2b74000705470001c0a8c000702bf0001c0004000704750001c0c4c000703110001c0a340007021d0001c184c000702fd0001c276c000705cf0001c0bcc000704830001c03e4000700f70001c0c1c000700030004c104c001306f70004c07fc0d65000383da8000e15ba000382a38000e029e0003810e8000e05460003815f8000e0002000382a28000e0626000381888000e0eb6000382768000e09d6000382738000e0962000382568000e0952000382868000e049e000382f88000e0a2e000385538000e0ef6000382668000e151e000383058000e12ee000382d08000e1222000381148000e0ad6000381f28000e072a000381bd8000e0596000381fb8000e0b1605a28000c1ed400030add0000c1514000305470000c0c4c000303110000c129c000304a50000c128c000304a90000c176c000304ed0000c12c4000304ad0000c0004000700030004c0024003b0047000ec0a34003b0a8f000ec0854003b0ad1000ec015c003b04cd000ec17b4003b02ff000ec0074005b03690016c0d74005b035f0016c1db4005b047f0016c093c005b01050016c01bc005b03670016c1274005b006d0016c145c005b02bf0016c0a8c005b0aa70016c2bcc005b034f0016c096c005b09770016c0d84005b01c50016c00b400ff059b003fc06840a21006d800e801b606d2006d8037801b606ce006d824e801b600da007f81ab801fe094e007f8252801fe0946007f8254801fe0bb6007f82b1801fe0a56007f8296801fe0a62007f829a801fe0002007f8001801fe008e007f8547801fe0eda007f8568801fe06be007f8082801fe08fe007f83da801fe15ba007f82a3801fe0d86007f81aa801fe095a007f810a801fe0962007f802b801fe099a007f82f6801fe05fe007f82a2801fe06d6007f8056801fe0376007f851b801fe0372059a8037c129c00df04a50037c128c00df04a90037c176c00df001d0037c158c00df052b0037c14b400df05310037c14d400df07b50037c0c4400df03130037c002400df035d0037c093c00df03690037c12b400df04b10037c000400df00030037c011c00df02150037c015c00df04cd0037c168400df0a8f0037c2b7400df05470037c0a3400df05450037c130c00df02c30037c0a7c00df0a9f0037c092400df05890037c1bd400df03610037c076c00df02e70037c0a8c00df02750037c0dac00df06210037c06fc00df02f3002d401b6094e006d8252801b60946006d8254801b60bb6006d800e801b60ac6006d8295801b60a5a006d8298801b60a6a006d829c801b60a7a006d83da801b615ba006d82a2801b60a8e006d8000801b6008e006d8361801b606aa006d853b801b60622006d8189801b60006006d8568801b606be006d805b801b60012006d81ae801b6049e006d81b4801b600ae006d8266801b6042a006d8547801b60eb6006d82df801b60a7e006d829d801b609ce006d825e801b61222006d83db801b606d6006d8404801b6060a006d8362801b60fda006d82b8801b60586006d854f801b6014e006d84c9801b6037e0360800ec12b4003b0001000ec000c003b0047000ec0854003b04b1000ec015c003b04cd000ec17b4003b0ad1000ec2a3c003b07b5000ec2b74003b0547000ec0a34003b0545000ec0c4c003b04e9000ec139c003b04b3000ec12bc003b04a3000ec07e4003b04c1000ec0924003b04f3000ec0b0c003b02bf000ec0a9c003b02a9000ec134c003b04f5000ec2b4c003b01cb000ec295c003b04bb000ec09dc003b0621000ec1d4c003b0739000ec01b4003b001d0037c177c043d006d8253801b6094a006d8251801b60952006d82ed801b60002006d8001801b6008e006d8547801b60012006d802b801b615ba006d846c801b605ce006d8260801b6099a006d810a801b603f2006d8124801b6061e006d8163801b6057e006d83da801b60a8e006d8146801b609ce006d8568801b60626006d8279801b609a6006d8256801b60962006d82f6801b60552006d80e5801b60a8a006d852b801b604ee006d8310801b605e6006d802d801b60a6a006d8298801b60a5a006d8295801b60aca006d8036801be020a006f839f8107a003b0009000ec015c003b0003000ec2b74003b0001000ec2364003b02e7000ec1304003b04cd000ec011c003b0215000ec07e4003b0249000ec0c3c003b02c7000ec0afc003b07b5000ec151c003b028d000ec128c003b04e7000ec2b44003b0313000ec13cc003b04d3000ec12b4003b04b1000ec17b4003b02a9000ec072c003b0545000ec2a3c003b0a57000ec09dc003b0621000ec0bcc003b005b000ec14d4003b0775000ec0a9c003b0ad3000ec129c003b04a5000ec12a4003b05db000ec149c003b0531000ec14b4003b056d000ec13b4003b0291000ec1364003b02f5000ec0b0c003b00d3000ec1b0c003b0311000ec1d5c003b0427000ec10fc003b043d000ec1d04003b00b7000ec044c003b0a09000ec00740f19) (ReplayFast.packedGroup 3 0x4a90023c1ed4008f0add0023c151c008f05170023c0004008f04750023c0c24008f05450023c0c4c008f04a50023c129c008f04a30023c1d7c008f04e90023c139c008f04af0023c12b4008f02fd0023c17f4008f05fb0023c096c008f09db0023c173c008f050d0023c12fc008f09d90023c299c008f00f70023c0c1c008f02e30023c069c008f06390023c19bc008f09df0490400b6034a002d80c7800b60002002d823a800b60612002d816a800b60f6a002d856e800b60a8a002d82a3800b60626002d8188800b60eb6002d8276800b60952002d855a800b6057e002d8151800b60006002d8475800b6005a004782868011e049e004781438011e0a2e004785798011e05fa004782808011e13b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5782168015e08560057820f8015e0a92005782e18015e01b2005783b48015e10d2005783388015e0a0a005780978015e05c6005781d38015e097e09d88023c13b4008f) (ReplayFast.packedGroup 0 0x5783da8015e0626005782768015e09d6005782748015e09ce005782578015e095a))))
def a10 : List (Nat × Nat) := [(0,0x3f0146018), (1,0x2f00ff07e03c41820a304882000fa079), (4,0x10007f83e01dc0e106f03701a80d00640304162098), (14,0x3fc1f80f607a03c41bc0dc06082c414608c), (22,0x5f41fe0fc078830414608003e81e40e805c), (35,0x5e02e010007f83f01e00ee07483501820a304001f40f206c), (43,0xb803c01c00cc064830414608003c81b00c004f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93002cc026400b302d9002cc07c400b301f7002cc026c00b300590051c0bcc014709df0051c146c014706070051c135c014706d30051c16d4014705df0051c12f40e5d005982518016609ce005983da801660626005982698016609da005982548016615ba005982a3801660a2e005982cd80166034a005980d1801660326005980008016608ea005982a2801660622005983528016613b60059818380166091a00598248801660c0e005981858016613be005983a680166056a0059805180166064a0059850880166063e0059819080166018e0059802c81c1a014700010051c1ed401470add0051c15140147075b0051c16fc0147053f0051c14ec014705370051c14cc0147052f0051c1294014704a70051c128c0147075f0051c12a4014700a30052c0de4014b09230052c0dc4014b007b02824028e089a00a3848c8028e0b66065c804dc08fc0137023b03db402660f6a0099856e802660a8e0099804980266094600998273802660626009982698026609da00998254802660a2e009980008026608ea0099816a802660eb6009982df802660a7e0099829d802660a6e00998299802660a5e009983fc802660cae009983e38026605e6009983a6802660d4a009982718026615b20099824c80266060e009983038026605ce009981158026604520099804c8026e140a009b804d8028e072600a3847b8234201370001004dc2084013707b5004dc2b7401370545004dc202c013702f5004dc0b6c01370895004dc1bc401370aab004dc14d401370777004dc1dcc01370775004dc115401370017004dc1d440137089f004dc21740af9009983ad802660b7e0099829f802660a760099829b802660a66009982978026611aa009985438175a012701ff056b401b60946006d8273801b60f6a006d8189801b609a6006d8016801b6034a006d80d0801b60346006d8000801b608ea006d8184801b615ba006d82a2801b60eb6006d82df801b60a7e006d829d801b60a6e006d8299801b60a5e006d8252801b6094e006d83af801b60952006d802b801b601ee006d8352801b613b6006d8183801b600fe006d801a801b600da0093852a8024e15ce009381b68024e025e0922803fc1a4c00ff00d5034a401b609da006d8254801b60f6a006d856e801b60a8e006d828b801b60002006d83ad801b60b7e006d829f801b60a76006d829b801b60a66006d8297801b609d6006d816c801b6006e006d8018801b6006a006d846a801b6062e006d8118801b6125e006d8522801b60dae06068023c13b4008f04a90023c1ed4008f0add0023c151c008f05170023c166c008f002d0023c0694008f01a10023c068c008f00010023c11d4008f05450023c1d6c008f05bf0023c14fc008f053b0023c14dc008f05330023c14bc008f03130023c139c008f04a30023c011c00db02ed0036c22e400db006d003fc134c00ff0289003fc015c00ff00f7003fc2b8c00ff0693003fc1a9400ff010d003fc00dc00ff0307003fc235400ff02310305401b605da006d80d2801b60342006d8000801b60f6a006d856e801b60a8a006d82a3801b6094a006d8253801b60946006d83af801b609da006d8275801b60952006d8175801b60a1a006d8141801b600da007f8037801fe060e007f8305801fe0452007f8118801fe0d96007f817a801fe00fe009380428024e0b0e009381948024e124a009384908024e006e05b88042c0004010b07b50042c2b74010b05450042c1d6c010b082b0042c104c010b03230042c00dc130d007f83da801fe0eb6007f807c801fe0f56082a8023c13b4008f04a90023c1ed4008f0add0023c151c008f05170023c166c008f002d0023c0694008f01990023c0644008f00010023c11d4008f03130023c13ac008f04a70023c011c00ff050d003fc01b400ff007f0042c182c010b03070042c1a94010b006f0042c0bcc010b08810042c1954010b01f10042c07dc010b02990042c1be4010b06cd0042c1744162d007f83da801fe0a1a007f8184801fe0002007f856e801fe0a8a007f82a3801fe0eb6007f82df801fe0a7e007f829d801fe0a6e007f8299801fe0a5e007f8252801fe094e007f8251801fe0ebe007f8276801fe09d6007f8274801fe09ce007f8254801fe045e007f8115801fe0452007f8118801fe034e007f8365801fe0dae007f826b801fe04c2007f8271801fe0a3a007f813f801fe0c9e007f8476801fe14aa007f8370801fe0bca007f8321801fe0596007f803f8021601f2008582c3802160132008584928021611c20922803fc1ed400ff050d003fc0bac00ff03cf003fc0fcc00ff03b9003fc1b640f89006f823a801be0e2a006f8352801be01ee04128036c069400db019d0036c11d400db04a50036c129c00db04a30036c1d7c00db04a90036c18e400db06090036c0c1c00db02e70036c08ac00db02290036c08c400db07150036c0f8c00db03f30036c23ec00db00170036c11540109004780d18011e034a004780168011e008e006d8276801b60952006d83da801b615ba006d82a3801b60a2e006d8184801b60a8a006d8189801b609d2006d8273801b60946006d8269801b600da006f802b801be00de007f831c801fe0c12007f8115801fe0da6007f827f801fe09ae051a8037c128c00df04e70037c1ed400df03130037c134c00df04ed0037c12a400df0add0037c151c00df05170037c000400df04750037c129c00df04a50037c277c00df02f30037c094c00df074d0037c1a9400df04e30037c139400df03070037c27ec00df09dd0037c09fc00df060b0037c07fc00df022f0327401b6005a006d80d2801b60342006d8000801b608ea006d83da801b615ba006d82a2801b60a8e006d8275801b601ee006d8352801b613b6006d8183801b60c72006d8305801b6045e006d8114801b60462006d8365801b609ca006d8036801be0e8a006f8018801be021a06948036c1ed400db03130036c12bc00db04ad0036c129c00db04a50036c12fc00db0a170036c192c00db064f0036c095c04fd) (ReplayFast.packedGroup 3 0x4a50051c128c014704a90051c176c014705270051c024c014705870051c04cc014708f30051c12fc0f35009980008026608ea009983da8026615ba009982a28026606220099816c8026603fe009980498026601f2009982c38026613b6009981be80266089a06b68049c1054012703230049c0f3c012708c50049c01ec14a1006d826b801b60532006d831b813c200b307b5002cc2b7400b30547002cc151400b30047002cc09b400b3027d002cc0a9400b30301002cc0c2400b304f5002cc13b400b304a9002cc145c00b3059b002cc00b400b301a5002cc067c00b30195002cc064400b30193002cc000400b302d5002cc0c4c00b304e9002cc139c00b304a5002cc128c00b304d3002cc01b400b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa5828680296000200a5823a80296061200a5816a8029615ba00a582a380296062600a5825280296094600a583fc802960b6e00a581798029604d200a584ed80296014600a5852a802960b92061a8051c0c24014700010051c0b54014707b50051c2b74014705450051c1d6c014705bf0051c14fc0147053b0051c14dc014705330051c129c0147) (ReplayFast.packedGroup 0 0x2960f6a))))
def a11 : List (Nat × Nat) := [(35,0x2000ff07e03b81a80c105182000fa07903a01b00b803c), (44,0x2000ff07e03501980c105182000fa07903a01b00b803c), (54,0x1f00e106f036c1a80d00668320182098), (55,0x178070032014608003c81d80e8019), (63,0x58010006102e016009e020), (66,0x5801f80e0064028c12008003e8140098048), (73,0xb803c01900ae051824010007d03c81b809e048), (76,0xbc05c02300fc07803841900c1057028c14209c04001f40f206e), (77,0x3d01820bf0518284138098), (81,0x2f017007e03c01900c1057028c12008003e81e40dc069), (82,0x2f017008003f01e00e106a034019a0c1057028c14008e04001f40f206e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb83c8803ae100200eb81d4803ae0f2e03d4806ac1ed401ab08c5006ac154401ab0329006ac1d0401ab0591052f4031e0f6a00c7856e8031e0a8a00c780d38031e000200c780c08031e09d600c782748031e018200c782a88031e075200c781948031e07aa00c782108031e0ac200c780028031e0a1a00c7820a8031e01f209c08060c1d6c018305bf0060c1ed40183088b0060c20b40183082b0060c1f14018305350060c284c01830a3f0060c04bc018305310060c1dcc0183003d0060c055c018307670319400b6008e002d817f800b60612002d8000800b605aa002d83da800b615ba002d82a2800b60a8e002d8189800b60622002d855a800b6057e002d8151800b6005a00c180a78030611d600c1802b803060d3e00c1818580306092600c1805b80306018200c780a08031e018600c781278031e04a200c7837b8031e15d207fc8061c053c018702a30061c0afc01870ab50061c1ed4018703130061c13b4018704eb0061c13a4018704e70061c12a4018704a70061c1294018704a30061c145c018705bb0061c18e4018706090061c18a40187022b0061c08c4018705f70061c0954018706d30061c193c0187050d0061c09fc018704d702c040306000200c1823a803060f6a00c1856e803060a8e00c183ad803060b7e00c1829f803060a7600c1829b803060a6600c1827680306095200c183b5803060efe00c181d880306063a00c183cb803060a6200c18002803060a6a00c184d780306149e00c1828b80306007a00c18094803060c7200c1831980306060e00c180ba81a12016f04b1005bc12b4016f04cd005bc084c0bd900af8264802ba00af0001002bc0b5400af08eb002bc1ed400af0add002bc151400af0547002bc1d6c00af05bf002bc14fc00af053b002bc14dc00af0533002bc0c4c00af04e7002bc128c00af02e5002bc118400af0479002bc11fc00af047d002bc015c016f076b005bc1dfc016f03b1005bc0ed4016f036f005bc0c74016f0797005bc14c4016f0a45005bc202c016f0535005bc0e24016f09af005bc27b4016f002f005bc16ec016f0965005bc0bf40c51005782588015e095a00578109817b2008f00010023c0b54008f07b50023c2b74008f05470023c1d6c008f05bf0023c011c00af02e5002bc118400af0479002bc11fc00af047d002bc015c016f0ab5005bc0afc016f002d005bc18f4016f030b005bc02bc016f0777005bc0dcc016f03b5005bc26bc016f0a8f005bc200c016f0213005bc23ac016f0aed005bc2a8c016f0ac501fb4015e0612005780008015e0f6a0057856e8015e0a8a005782528015e094e005782518015e0ebe005782768015e09520057802b802de086a00b781be802de07f200b781df802de0a9200b78522802de015e00b78476802de11de00b78400802de134a00b782a8802de124a00b78185802de065200b781d4802de05c600b783a0802de159e00b78017802de0c7a00b78002802de0b2200b780c7802de14be0666802bc000400af0475002bc0c2400af07b5002bc2b7400af0545002bc1d6c00af05bf002bc14fc00af053b002bc015c016f00a3005bc18f4016f030b005bc02bc016f03b5005bc15c4016f099d005bc23b4016f08ef005bc14c4016f012f005bc1d9c016f06b1005bc055c0d1900af8259802be096200af811480892014703090051c0004014707b50051c2b74014705450051c068c014701a50051c161c014706b10051c04bc014700990051c069c0147066b0051c1414014708c50051c29540f89009983ad802660b7e0099829f802660a760099829b802660a66009984d28026614ce076a802bc0b8c00af00a9002bc200400af022901da4011e0612004780008011e0f6a0047856e8011e0a8a004782a38011e0b36004780d18011e0342004780d28011e005a0047802c8011e008e005781608015e046e0057804c8015e0a1a0057802b8028e01ee00a3803f8028e006e00a380188028e006a00a38051802be01c600af8571802be0d6a00a983da802a615ba00a982a3802a605c600a98400802a6135a00a983ca802a6097e07928051c1ed401470add0051c151c014704a50051c129c014704a30051c1d7c014704ed0051c12a4014703290051c24940147037d0051c2954014707bb05734026600020099823a802660612009983da8026615ba009982a2802660eb6009982df802660a7e0099829d802660a6e0099829980266094e0099825280266094600998254802660bb60099829380266014a009980538026613b60099803f80266006e00998049802660b0e009980998026606520099852a823ca012703090049c1054012703230049c04bc01270a5501d1401660612005980008016605aa005983da8016615ba005982a280166062600598188801660eb6005982768016609d6005982748016609ce0059812780166142a005982fe801660b2200598408801660e82005982a4801660aa2005982c3801661472005982e18016601b2005982ae8016610d20059833880166025e005981d180166097e0059850b81e6a008f059b0023c00b4008f01a50023c0684008f01a30023c0644008f01930023c0c24008f00010023c0b54008f07b50023c2b74008f05450023c151c008f075b0023c16fc008f053f0023c14ec008f05370023c14cc008f052f0023c1294008f04a70023c128c008f075f0023c12a4008f0047002cc0c0400b302a5002cc09f400b3026d002cc01640127050d0049c0264012700930051c2954014705c90051c0294014700a30054c186c015301cd0054c029c0153007f0054c00d4015303770054c161c124500a782098029e0b0e042a8051c0c2401470a550051c0b64014701ef0051c07740147062d0051c0b2c014701f500514029601f200a5807b8104a014700010051c11d4014707b50051c2b74014705450051c276c0147007f0051c1d140147071f01bd4024e00020093823a8024e0f6a0093856e8024e0a8a009380498028e014600a5807c8276a013307b5004cc1434013300a5004cc07dc0131) (ReplayFast.packedGroup 3 0xf384d2803ce0f7600f38152803ce045e00f382d8803ce04f600f38304803ce058200f38065803ce01e600f7809e803de013200f7818e803de071200f781de803de025e00f78002803de005e00f780868257a01e704a50079c129c01e704a30079c1d7c01e707b50079c13b401e704a90079c0ca401e704210079c248401e7050d057e4032e028200cb809d80efa018f07b50063c2b74018f05450063c13b4018f049b0063c1524018f00d50063c124c018f03110063c123c018f00010063c0604018f04eb0063c13a4018f00eb0063c031c0197013b0065c032c01e705510079c0ea401e703290079c0f5401e705610079c202c01e700050079c00f401e701290079c1a0401e7004b0319403ae05c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf7829d803de0a6e00f78299803de027a00f783ca803de0ed600f781d8803de076600f781c4803de14b600f78567803de02b6088c8079c12c401e704af0079c0a9401e7022f0079c075c0b6100c782768031e093600c782a48031e000200c7823a8031e061200c783da8031e15ba00c782a28031e0a8e00c782588031e095e00c7806a8031e018e) (ReplayFast.packedGroup 0 0x3de0eb600f782df803de0a7e))))
def a12 : List (Nat × Nat) := [(22,0x1fe0fc078830414608003e81e40e805c), (35,0x1fe0fc060828c10007d03c81d00d805c), (43,0x4001f80f107703b01820ae05182400fa03d), (44,0x5e02e00fc07803541820a304001f40f206c), (73,0x7803201820a303c81a4090010), (76,0x7e03e01e00c1057828c058028), (81,0xbe83f01e00c105182000fa07903881b006002c), (82,0x1c00c805181e40b2019), (83,0x17807803801900a303e81e40c0019), (84,0x7e03e01e00c105f028c0e2031), (87,0x1fe0fa06082ec14603a), (91,0xf1076030415a0a3), (96,0x2b81500a304802000fa07903881b80d40640280130060019), (97,0x1fe0fa07c03c41d80d406783041500a3), (99,0xff07e03e81e00c1054028c12008003e81ec0f206d), (101,0x1e00ac05181f40da04d), (106,0xeac0f005182400a204f), (117,0x7e03c01820ae054028c120031), (121,0x1fe0cf06082bc146091), (123,0x5b02b81580a8051827810007d03881b80da04f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10020c0604008307b50020c13b4008304eb0020c13a4008300690020c10d4008303a90020c0444008303e70020c1524008304710020c032c008303bf0020c1544008304210020c113c008305610020c1434008300410046c1054011b000b0046c04ac0d21004780168011e008e008d817f802360002008d80c0802360f6a008d82768023609d6008d8274802360bc2008d834f802360a92008d8185802360926008d8034802360752008d821b802360aa2008d82388023610d6008d83a0802360ac2008d81f3802360b22008d8020802360a7a008d84fc802360a72008d829a80236021e008d829880236030e008d822a802360f1a008d800d8023602de008d804180236011a008f8047803e6022200f98065803e60efe00f98415803e6089e00f98005803e6025606908034c1ed400d303110034c123c00d302ff0034c000400d302d50034c2b7400d305450034c12c400d304ad0034c04f400d3013b0034c01a401f308ed007cc133401f309a5007cc17bc01f308c1007cc069c01f300f90089c177c022704bd0089c2a240227022b0089c1f44022704f50089c07440f6d00f983da803e615ba00f982a2803e6118a00f983c8803e6000200f9807c8044e074a011383c08044e064a0113801e8044e1426011380028044e024e00c6807cc0b2c01f307b5007cc2b7401f30545007cc231401f30791007cc000401f30311007cc143401f301d1007cc03e40227031b0089c0e8c0227036d0089c0e740227080b0089c001c0227044d0089c00cc0227046d0089c208c0d0100f983c8803e60f6a00f983b2803e6007a00f98063803e6024e00f98098803e61426082a8063c244c018f01570319400f61302003d829a800f6149e003d801e8031e008203c88034c000400d307b50034c2b7400d305450034c151c00d3075b0034c16fc00d3053f0034c14ec00d305370034c14cc00d3076b0034c1dfc00d303bb0034c0f0c00d305310034c143400d3086b0034c14d400d303b90034c0ecc00d30a4f0034c04c400d3000b0034c010400d301470034c241c00d3031d0034c03cc00d307950034c017400d3015703194011e05fe004780008011e0f6a0047856e8011e0a8a004783ad8011e0b7e0047829f8011e0a760047829b8011e0a66004782548011e094e004782528011e0946004781728011e08b6004782308011e08f20047823f8011e08fa00478023801a60276006980348031e0ed600c783bf8031e0aee00c7819d8031e077600c781da8031e06de00c781e18031e0a6200c782958031e0a1a00c781148031e110a00c785228031e098600c7815d8031e0a6a00c782948031e077200c781268031e077a00c781c48031e0b1200c784f38031e0ec200c780988031e05c600c783998251a00d30add0034c12c400d304ad0034c23b400d305ef0034c031c00d30069007cc109401f301d101c04031e07ea00c780e880dca00d302bb0034c130c00d302cb0034c1ed400d304a70034c128c00d302290034c2c5c00d3024b0034c0b6400d301e70034c16bc00d303170034c0db400d3050d0034c226c06ed004782588011e095a0047821b8011e07f2004781be8011e077e004782618011e0576004781148011e162e004782f78011e03ce024a8016c1ed4005b0add0016c1514005b04a70016c1294005b04a30016c12a4005b05db0016c1d7c005b04ed0016c12c4005b04ad0016c0c24005b00470016c0bfc005b002d0034c03fc00d300c10034c10d400d303a90034c152400d305510034c1d0400d305910034c14f400d30a150034c14e400d304f50034c14d400d305310034c14b400d3052b0034c03e400d300c70034c1d0c00d302e50034c11e400d3047f0034c11f400d307770034c159400d303bf0034c2c5c00d30a450034c200400d309a50034c17bc00d301110034c07a400d309250034c0b8c00d308390034c069c00d300690089c142c02270acf0089c223407cd00c781848031e01fe00c781858031a01f300c1007cc13b401f30435007cc152401f30551007cc1d0401f30591007cc0c2401f300ff007cc0ea401f302ff007cc000401f30475007cc1ed401f3018f007cc069401f30111007cc032c01f3082b007cc03e40227013304ed4044609da0111821a804460a92011182a8804460e82011182c8804460a7a0111829c804460a6a01118298804460002011183da8044615ba011182a2804460962011182568044611da01118266804461002011184d2804460bde011181948044601aa011183b38044605c60111816580446101606808087c02bc0eed00c181848030601fe00c183da80306062200c1824780306000200c1856e803060a8a00c1809e80306027600c1809a80306021e00c1847680306134a00c183c880306118a00c180d380302021f00010087c1ed4021f0add0087c1514021f075b0087c16fc021f053f0087c14ec021f05370087c14cc021f076b0087c1dfc021f03bb0087c04bc021f05310087c1434021f05350087c0ee4021f09ef0087c293c021f00f90087c161c021f000b0087c02fc021f01790353403fe000200ff816a803fe0f6a00ff84cc803fe097e00ff852a803fe019600ff83cd803fe0a1a00ff8210803fe027a03ba8063c13b4018f049b0063c1524018f04930063c0c24018f00010063c1ed4018f0add0063c1514018f05470063c1d6c018f05bf0063c14fc018f053b0063c14dc018f05330063c031c01ff08ed007fc032c01ff00f3007fc069c01ff00ff0087c043c0223013d0088c02a40223076b0088c0eec02230a5b0088c14340223017d0088c161c0771010f80c08043e09d6010f82748043e0aa2010f81d48043e07aa010f81df8043e0ac2010f80388043e089e010f801e8043e0252010f844c8043e1292010f81f38043e060e010f825e81ee201ff01a7007fc13b401ff049b007fc152401ff0493007fc062c01ff0181007fc13ac01ff04e9007fc0b9c01ff022b007fc08c401ff00f7007fc154401ff03a9007fc0f5401ff03bf007fc158401ff0071007fc04a41431) (ReplayFast.packedGroup 4 0x2460f6a0091856e802460a8e0091802080246011e0091807f8024610d60091815d80246133200918065802460a8a009180c0802460626009181888024609da009182758024609d2009182548024606920091821a80246077e00918210802460a920091823e802460a1a00918128802460aa20091820a802460a2e009183a0802460ac20091805a802460162009182c8802460ef60091829e802460a720091829a802460a6200918296802460a56009182948024607aa0091850f80246010e009182e880246008e0091808780246031e0091818581a7a010f03e70043c0f54010f00450043c13b4010f04350043c1524010f05510043c1d04010f05910043c14f4010f05390043c0efc010f047d0043c0004010f046d0043c1ed4010f0add0043c1514010f01a70043c13ac010f03f90043c1154010f09bd0043c027c010f06770043c0244010f009d0043c021c01f3016f00464023e0962008f82578023e045e008f810381692011b04410046c159c011b078d0046c26ec011b01870046c0b9c01290047825f8011e0002004783da8011e15ba004782a28011e0992004781148011e0db6004781268011e0b12004781258011e07aa004781718011e06520047816c8217a0083002d0020c011c0083018f0020c065c0083008d0020c01a4008300410047c21ac086d008d817f802360272008d809a80236022203be8020c0bfc0083))
def a13 : List (Nat × Nat) := [(22,0xff07e030414608003e81e40e805c), (30,0x2d815c0a805181a8052027), (32,0x3fc1f80f006082a014608003e81d00da05c), (35,0x4402000ff07e03c01820bb054828c0e0049), (52,0x7f83f01e00c1054028c10007d03c01c40da06a), (67,0x6c308003fc1f80f907803781740b605702b014607d038019c0a800e), (70,0x6ec36184e82000ff07e03e41d40de05d01f40ac05401e00ec06402a), (71,0x1fe0cf06082bc1520a3), (72,0x7f83f01e00c105182000fa07403801b40d405c), (96,0xfc078030414608003e81e40e206d), (99,0x7d03881b80d005001800a404c008), (127,0x7e03e01e00c1054828c0fa06d), (135,0xcb80ff07d030414603a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf98273803e6095200f98251803e6118a00f9806c803e601be00f98071803e614aa00f9805d803e6147200f9815d803e609a600f98209803e60a2e086e802ac11f400ab02df002ac1ed400ab0311002ac1d6c00ab05bf002ac1e5400ab086d002ac19ac00ab0877002ac263400ab0505002ac290c00ab09ef002ac1f1400ab0535002ac25f400ab0127002ac1dcc00ab0055050940316000200c583da8031615ba00c582a2803160a8e00c5825380316094a00c5825180316095200c582ed803160a4e00c5818880316096200c58257803160f7600c5815280316045e00c582d88031601e600c582d280316011e00c5816680316118a00c5817180316131e00c5833580316028e00c580a280316142200c58527803160a6a00c58298803160a5a00c583be80316139e056c803cc011c00f30023003cc00b400f30001003cc1ed400f30add003cc151400f30547003cc12c400f304af003cc01e4018b09a50062c1eec018b02a50062c08bc018b05b10062c03cc018b008f0062c0f0c018b039b0062c0e24018b02cd0062c09ec018b08c50062c0c74018b02bb0062c273c018b06090062c063c018b030b031e401e6008e00798011801e60f6a0079856e801e60a8a007983ad801e60b7e00798257801e6095a007980d3801e600f200c580d180316017e00c584cc80316097e00c583bf803160a6200c5829a8031613de00c58338803160cd600c5817e8031605c605fe805fc1ed4017f0add005fc1514017f01a7005fc1d6c017f05bf005fc0274017f08ed005fc1dfc017f039b005fc1e54017f0531005fc0174017f0505005fc20b40a69009d83c880276118a066a803cc1ed400f30add003cc151400f301a7003cc011c00f30023003cc00b400f30001003cc1d6c00f305bf003cc14fc00f3053b003cc18f400f3059b003cc0c2c00f3045b003cc118400f30479003cc02bc00f3010f003cc0ff400f303b5003cc15c400f3099d003cc0f2c00f309ef003cc21ac00f308ed003cc266400f30531003cc1dd400f30039003cc01e4013b066b004ec1d9c013b015703454011e0046004780168011e0002004783da8011e15ba004782a28011e09da0047821a8011e086e004782a48011e10d6004782a88011e07ce004783a08011e08da004782c88011e0a7a0047829c8011e0a6a004782988011e008e009d816f8027611da009d8400802761332009d84d2802760652009d806a8027601d6009d841c802760752009d84c0802760ece009d840580276010e009d802580276031e009d83458027608c2059a8043c14f4010f05390043c14d4010f05310043c14b4010f052b0043c1ed4010f0a150043c0004010f02d50043c2b74010f05450043c129c010f04a50043c128c010f04a90043c176c010f05270043c27dc010f06670043c27ac010f056d0043c0b64010f0a4702b24011e09da0047821a8011e0a92004782a88011e0e82004782c88011e0a7a0047829c8011e0a6a004782988011e0a5a004782958011e0a52004782548011e0f6a0047856e8011e0a8e0047850a8011e0a2e004784fc8011e0ef6004784d88011e005a0047821b8011e10d6004781f38011e0576004782618011e0692004780118011e0002004782a28011e0302004782758011e09d2004781df8011e08fa004782cd8011e031e004780238021e0ac20087804e8021e07aa0087850f8021e010e00bf8264802fe045200bf8125802fe049a00bf82c4802fe05b200bf8194802fe01aa00bf8326802fe0ec60968804ec13b4013b0435004ec1524013b0551004ec1d04013b0591004ec14f4013b0539004ec14d4013b0531004ec0004013b07b5004ec2b74013b0545004ec151c013b04a5004ec129c013b04a3004ec1d7c013b04b1004ec12bc013b04a9004ec1eec013b02a5004ec08bc013b05b1004ec03cc013b008f004ec2494013b02cd004ec0ca4013b00d5004ec1d9c013b002f04434011e0332004780c78011e09da0047821a8011e0a92004782a88011e0e82004782c88011e0a7a0047829c8011e0a6a004782988011e0002004783da8011e15ba004782a28011e0a8e004782528011e094e004782518011e0ebe004782588011e095e004782548011e008e009d81d4802760122009d83b9802760f76009d815280276045e009d82d88027601e6009d849280276059a009d81948027601aa009d83b380276005e08868048c113c0123047d0048c01c414e1004780cf8011e031e0047823e8011e0f6a004782768011e086a004782a48011e0aa2004783a08011e0b220047850a8011e13f2004783bd8011e0a7a0047829c8011e15ba004782a28011e0a8e004780478011e034e004781ea8011e00aa004780208011e021e004781fc8011e06160047815a8011e008e00918383802460ab200918062820aa008305d10020c0614008304550020c027c0129002380208008e1332002380118024602720091809a80efa004707b50011c2b74004705450011c151c004700410011c023c004701a70011c03fc0047086b0011c0aec004709990011c032c004704bf0011c0b74004700010011c1d6c004705bf0011c14fc0047053b0011c14dc004705330011c0c4c004703110011c1504004704ed0011c13ac004704a90011c02440047013d0011c1dfc004705770011c0eec0047099b0011c0cec004703b30011c14c40047052b0011c1434004702510011c14d4004705290011c0ee4004705170011c14e4004709e70011c271c00470a4f0011c287c004701250011c02fc0047053d0011c01140047009d0011c0ed4004704790011c11540047009f0011c0224004705690011c1d3c004709bb0011c061c004702310011c1a7c004703890011c0654004700430011c005c00470023033d4022608da0089800d8022602de0089838980222013b07b5004ec2b74013b0545004ec1d6c013b05bf004ec1dfc013b0531004ec14d4013b09ef004ec0004013b04c9004ec08a4013b024d004ec1624013b024b004ec0b8c013b031d004ec0b64013b066d004ec054410bd) (ReplayFast.packedGroup 3 0xadd002ac151c00ab0023002ac0a8c00ab02bf002ac00b400ab0001002ac0b5400ab0545002ac0c4c00ab04ed002ac139c00ab04a9002ac128c00ab08eb002ac2b3400ab014f002ac1bbc00ab08bb002ac0bfc00ab04d3002ac106400ab0517002ac2a9c00ab0803002ac099c00ab0397002ac0f0c00ab047d002ac166c00ab01a1002ac011c00ab042f002ac03d400ab003102dc4011e03fe05c68011c1ed400470add0011c1514004704af0011c12b4004700230023c011c00ab0079002ac11f400ab059b002ac063c00ab01a3002ac066400ab00c5002ac069c00ab00550088c12fc022300f90088c19c40223066b0088c0bf4022302e302ff403e60f6a00f982a2803e60a8e00f98189803e609da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x798276801e609d200798273801e6096200798256801e609520079845d801e60f5a0079845b801e61562007982fb801e60a020079828b801e6154e007983a0801e60ef600798266801e6151e00798568801e60b42007984bb801e6072e007982c5801e6070200798212801e6059600798217801e6089a0079801a801e601ae06be802ac1ed400ab) (ReplayFast.packedGroup 1 0x1e6057e007983da801e615ba007982a3801e6051a00798151801e6043a00798309801e60002007982a2801e60626))))
def a14 : List (Nat × Nat) := [(17,0xff07e03c01820a304001f40e805c), (32,0x1c509d01f40d603c01d80dc05e02a), (35,0x7f83c41c20de06e0334182091), (42,0xff07e03041520a304001f40e805c), (60,0x3fc1f80f807883041500a304882000fa078), (67,0xd5c11007f83f01f20c1051814006002f014804401c008), (68,0x2d80dc068033815c08c03e01b80c804c019), (72,0x25807d03580bc05a029), (78,0x2e00ae054028c12008003881b80d804f), (95,0xb803f01e00c105702a014608003e81c40d802c), (98,0x2e011007f83f01820af05182000e206c), (124,0x7f83c01820a905181c40a2040)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4190061c1d04018700370061c261413ad006f83da801be0a1a006f8000801be08ea006f8052801be00de00c380b98030e02ea00c380668030e063600c381918030e026600c28066c05ec019b01710066c1ed4019b0add0066c1514019b080b00974030e0eca00c383468030e08ca00c382278030e0cc600c3801b80c7200af0001002bc1ed400af0add002bc151400af0313002bc0c4400af075b002bc139c00af0327002bc0ef400af03a7002bc15ac00af03d3002bc104c00af080b002bc2c2c00af0005002bc113c00af0471002bc164400af00b3002bc038400af0b27002bc1da400af004b002bc05d400af0503002bc021c00af07ad002bc029400af013304ed400b60002002d816a800b611d6002d83da800b615ba002d82a3800b60546002d815f800b6156a002d817b800b60626002d8188800b609da002d8275800b609ce002d8254800b6094e002d8251800b60be2002d82f3800b600ae002d80168030e00aa00c381278030e050e00c385548030e0a2e00c3806d8030e15e600c381848030e08ea00c3817e8030e04b600c3827a8030e018600cd832a80336003a00cd818580336083e00cd818380336019a0aa4802ac1ed400ab0313002ac139c00ab04a3002ac134c00ab06f703fe400b60002002d83da800b615ba002d82a2800b602020ae88011c0004004707b50011c2b74004705450011c151c004703130011c0c440047075b0011c16fc0047002d0011c008c00ab0ab5002ac015401af0125006bc04a401af00e9006bc0bbc01af024f006bc094401af09af006bc285401af06f7006bc22f401af08bb006bc1ff401af07e9006bc14d401af07e3006bc21ac01af0ae9006bc035c022307650088c14c4022307750088c2b8c0223077f0088c047411b900e98016803a6004600e9802a803a6024a00e98094803a60f6a00e9856e803a60a8e00e98151803a6057e00e9855a803a6000200e982a2803a60eb600e982df803a60a7e00e9829d803a6062600e98188803a601b600e98286803a6025600e98435803a6028200e9817e803a601d20111818e804460ec20111818a8044606360111818f804460bae011181918044600920111823e8044600e2011182948044608e20111805a80446032e0111834f804460a5601118575804460616011184df8044612ba00ae8074c050401d302fd0074c04ac01d3086b0074c1ed401d3002d0074c008c01d30ab50074c0afc01d30add0074c151c01d302a30074c015401d301250074c04a401d300db0074c143401d304e70074c128c01d303130074c16ec01d304ed0074c12a401d305170074c000401d305450074c202c01d30b0b0074c03a4022308a70088c2ab402230abd0088c0b64022301450088c20540223018f0088c0444028f02ff00a3c015c028f0b0f00a3c1a7c028f024100a3c0c2c0c11014581d1805160772014581e78051607c6014581bb8051608e201458002805160072095a8074c2c2c01d307b50074c2b7401d305450074c202c01d3086b0074c143401d302eb0074c000401d3075b0074c03a4028b004b00a2c0474028b012f00a2c0e9c028b056b00a2c0f4c028b041300a2c0014028b059100a2c0384010d00e98585803a6022600e9809b803a6000e00e980748051601ea0145801b805160cce0145808b81a4a0283012b00a0c21ac028307b500a0c00b40283002300a0c2ad4028302bf00a0c2b740283054700a0c0a8c0283005500a0c04940283012900a0c036c0283050d00a0c139c028304a300a0c0c4c028305bb00a0c00040283054500a0c184c0283062900a0c0b8c028302ff00a0c099c0283026300a0c04440283018f00a0c065c028301a100a0c04e40283004900a0c202c0283012f009b40126156a0049818e80126063e0049802480c8a027304e7009cc128c027307b5009cc0c4c027305bb009cc13b4027304a9009cc145c027302a3009cc0afc02730ab5009cc13a4027304a7009cc129402730aad009cc13c40273064f009cc0a3c0273051d013f404de077a013781d3804de07a60137848f80f92025f07b50097c1434025f02eb0097c0004025f0add0097c1514025f02fb0097c00dc025f00e50097c20540109012b83da804ae005a012b8011804ae156a012b815f804ae15ba012b82a3804ae0546012b802a804ae024a012b8094804ae01b6012b8286804ae09ce012b8251804ae0626012b82dd804ae09da012b8254804ae0a2e012b8000804ae05aa012b82a2804ae09d2012b8196804ae1562012b82fb804ae0832012b8405804ae1616012b8314804ae05fe012b8133804ae0222012b8004804ae031e012b8217804ae006e0814806dc1ed401b70add006dc151c01b704e7006dc128c01b70313006dc16ec01b70001006dc0b5401b70545006dc13ac01b705f1006dc134c01b70af3006dc015c01b7029f006dc0cb401b703ad006dc109401b703c3006dc202c01b707a9006dc036c025700110095c0504103d012983da804a615ba012982a3804a605460129815f804a6156a01298000804a6062601298273804a6094601298266804a6100601298109804a6155e01298460804a6154601298576804a60b7601298269804a6158a0129837a804a6053e042e8092c008c024b002d0092c1ed4024b0add0092c151c024b03130092c0c44024b04eb0092c139c024b014f0092c0494025302510094c2304025304cd02f84049600aa012580008049605aa0125825180496094a0125801180496043a012583da8049615ba012582a38049605460125814680496005a0125803c804960fd6012582e48049610d60125815f804960c260125817e80496029e0125817f80496156a012582a28049606260125827380496154e012585468049609a60125855c8049605d60125816c8049603fe0125808880496032e012580d08049602260125809180496077a012581d38049607a60125847280f92024700f5003f4044e0f8a011381dc8044e07c60113847280f3a0223063d0088c166c0223030b0088c11e40223047d0088c02bc0769) (ReplayFast.packedGroup 3 0x80b0037c2c2c00df00e50037c01bc018703a30061c0ee4018703cf0061c0214018703e30061c1d940187011d046e401be01ca006f801b801be102a006f8025801be022e006f84c3801be0a7a006f829c801be0a6a006f8298801be0ee6006f83ba801be0efe006f810481df2003b0ab5000ec0004003b02d5000ec23ac003b0023000ec00b4003b02eb000ec1ed4003b050d000ec015c003b04ed000ec12a4003b0add000ec151c003b0313000ec0c44003b0251000ec145c003b0281000ec0a8c003b02bf000ec1214003b02f7000ec1514003b04e9000ec139c003b04f5000ec2ac4003b05f7000ec0b8c003b0629000ec09ac003b001d0037c0c1c00df006f0061c1eb40187032d0061c0f640187))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d8175800760002001d816a8007611d6001d855a8007615ba001d82a28007600ae001d800e8030e10d600c380378030e0fae00c3818e8030e063600c3818f8030e064600c380248030e08fa00c382278030e00e200c383b28030e01ea00c3806e8030e00ce00c385388030e13820a108037c000400df07b50037c2b7400df05450037c1d6c00df) (ReplayFast.packedGroup 0 0x1d83da800760046001d8016800760a1a))))
def a15 : List (Nat × Nat) := [(14,0x3fc1f80f107003041580a304802000fa074), (17,0x7f83f01820a304001f40e805c), (22,0x3fc1f80f106603041580a304802000fa05d), (36,0x2500ff07c83c41900c1056028c120010), (42,0x3fc1e20cf0660320146060), (43,0x1fe0fc07003201820ae05602a014609004001f40c004c), (55,0x1f80e006402d815c0ac054028c12008003e8184098011), (109,0x2000fc07883b81a80cc06082b81580a805182400fa078), (137,0x2500c805b02b81580a805181a0098048), (145,0xb002000c205c0278124040019), (148,0x3fc1f80f106082b41500a304802000fa078), (151,0xb004401f80cd051824010007d03080c002200e), (155,0x2500e005b02b81580a80518180032011), (156,0x7f83e41e20e106e035019e0ca0640304146090)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd781888035e01c600d784368035e027a00d784558035e02a200d780ac8035e02b600d780b08035e10ea00d7824d8035e061600d780428035e016600d7805a8035e101600d7818a8035e15d6031e805ac12cc016b04b1005ac04bc016b0315005ac0c7c016b05d7005ac22d4016b02e7005ac027c016b02250190402060002008183da8020615ba008182a28020606f20081818b8020606fa008181b7802060a1a008184058020601ce00818040802d6006e00b581bb802d61632097a800ac000c002b0023000ac0bdc002b07b5000ac2b74002b0545000ac151c002b075b000ac16fc002b053f000ac14ec002b0537000ac14cc002b052f000ac0c4c002b0311000ac129c002b04a5000ac128c002b04a9000ac176c002b00f3000ac069c002b00d7000ac0bec002b0101000ac040c002b00e9000ac285c002b0a55000ac02ec002b02fd000ac0aec002b086b000ac0444002b0565000ac0ddc002b037d000ac1e14002b036f000ac0dfc002b0335000ac0dc4002b06eb000ac14ac002b00b3000ac02d4002b00dd000ac0054024b0a1f0092c11f4024b013d0092c01d4024b052d0092c056c024b08b50092c22ac024b05310092c0b9c024b009f0092c0c2c024b0a6502b840446099e011180fa827ca01d307b50074c2b7401d305450074c069c01d304eb0074c139c01d305e50074c000401d302d50074c151c01d304a50074c128c01d300e10074c143401d302830074c172401d300e90088c07d4022301cd0088c186c022302730321403a606da00e981bb803a606fa00e9806680dba01c302fb0070c2b9c06f100d783da8035e15ba00d782a38035e01e600d782768035e095200d7828b8035e000600d780118035e05ee00d782a28035e01ae00e1828680386051200e1805d8038601b200e181608038603fe0656806cc069c01b307b5006cc0c4401b304a5006cc129c01b304a3006cc1d7c01b304ed006cc12a401b30921006cc107c01b303bd006cc0e9c01b30795006cc036401c3013b0070c032401c3047d0070c113c12c100d783da8035e15ba00d782a28035e000600d782a38035e01e600d780d38035e09da00d782548035e0a2e00d780118035e05ee00d780008035e05aa00d781898035e062200d782528035e094e00d782518035e0ebe00d783ad8035e09ce00d782698035e050600d7800e8035e124200d781de8035e0ad600d781e98035e068e00d782098035e01be00d7823e8035e027a00d782c88035e016a00d7829e8035e019a00d7803a8035e0a7200d781d38035e0cd600d7829a8035e14aa00d780ad8035e034600d782988035e10d600d783508035e0a5a00d781f28035e061600d782958035e021e00d782948035e107e00d7804f82872019b01310066c11c4019b000b04b3400760946001d8273800760f6a001d81898007609a6001d8276800760952001d81608007610de001d80ff816da000700230001c0bdc000700010001c0b54000707b50001c2b74000705450001c151c0007075b0001c16fc0007053f0001c14ec000705370001c14cc0007052f0001c0c4c000703110001c13b4000704eb0001c139c000704a90001c1294000704a30001c2ad4000702bf0001c0a8c0007001d0001c0a340007021d0001c053c000706130001c0bfc000705f10001c09ac000702fd0001c0bac0007050d0001c0944000705170001c2a9c000700470001c000c019b04c30066c2b34019b086b0066c167c019b05c90066c0b64019b01f50066c18b4019b02cd0066c00b4019b00cd006bc0acc01af009b006bc1edc01af0609006bc0b9401af030b006bc1a8401af0197006bc068401af0113006bc033c01af08a301ca4033e020600cf835d8033e021a08d08066c1d6c019b05bf0066c14fc019b053b0066c14dc019b05330066c14bc019b04a70066c1294019b04a30066c12a4019b05db0066c18e4019b060b0066c0ad4019b02e70066c0334019f01030067c0db4019f06eb0067c2344019f03770067c0dbc019f03710067c01c4054100cd81de80336074e00cd81e980336082600cd81ca8033607ca00cd803880a82005b04ed0016c12a4005b07b50016c2b74005b05470016c145c005b02a30016c0afc005b04eb0016c1364005b0a750016c0ab4005b02290016c1b2c0c71000380118000e05ee000382738000e09d6000383da8000e15ba000382a38000e003a000380a78000e0be2000382768000e0952000381898000e0622000381288000e0a2e000380238000e090a000383bd8000e154e000382868000e05d60003815f8000e051a000381518000e043a000383098000e05fa000381318000e05fe000380008000e0eb6000385588000e0006002d826b800b6005a00cd823a80336014a00cd84ed80336034a00cd80668033e077a00cf82b58033e08fa00cf82ac8033e090e06a08066c0004019b04750066c276c019b01790066c12fc019b07b50066c0c44019b04850066c2b74019b05450066c151c019b04a70066c1294019b04a30066c12a4019b05db0066c149c019b075b0066c03ec019b074b0066c14f4019b082b0066c2834019b05390066c2c44019b05350066c033c019b05310066c22a4019b052d0066c00c40ad9002d8217800b60f5a002d807d800b60e8205588001c12fc000707dd0001c1ed400070add0001c151c0007014f0001c0bfc0007021d0001c0a34000702a30001c0afc000700230001c13a4000704a50001c14740007027f0001c0764000707310001c27cc0007022b0001c0b94000704cf0001c1b4c000706390001c0c2c000706a10001c0694000700030016c10bc005b010301c0400760f6a001d856e800760a8e001d815180076057e001d80118007605ee001d80008007605aa001d8189800760622001d8276800760952001d847580076005a001d82868007604a2001d8140800760a2e001d800e80336018600cd800482ac2018704ed0061c12a4018707b50061c0c4c018703110061c0944018705170061c0a04018704f10061c1434018701390061c09840a31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x370085c042c0257016104c34035e000600d7800a8035e004600d780808035e020600d783da8035e15ba00d782a38035e011e00d780408035e099e00d782a28035e034e00d7825f8035e062200d782428035e000200d7816a8035e062600d782738035e095e00d782568035e094a00d782518035e0c1e00d782698035e0f3600d783008035e0c9600d784358035e05c600d7817e8035e024a00d780718035e122600d7806b804ae02a2012b80b0804ae063a012b8405804ba024b00010092c1ed4024b0add0092c1514024b04ed0092c10d4024b03d50092c1054024b03290092c1524024b00370092c1544024b09d70092c1d04130900d7823e8035e05f600d783da8035e15ba00d782a28035e0626) (ReplayFast.packedGroup 2 0x6bc008c01af0101006bc0bec01af0015006bc000c01af0001006bc1ed401af0add006bc151401af0547006bc0c4c01af075b006bc12bc01af04ad006bc12fc01af008f006bc069c01af00d70073c0ba401cf050d0073c276401cf082b0073c0c9401cf04210073c0eec01cf02e30073c039c0217))))
def a16 : List (Nat × Nat) := [(1,0xff07e03c41820ac05182000fa074), (10,0x1fe0fc06a03041580a304882000fa074), (14,0x7f83841bc0dc06a03401900c10518260122060), (22,0x7f83f01f20f106d03501820a3), (64,0x7e03c01820ae056028c13809003e818409801c), (90,0x16009704401f80fa06682f016c0ae051824010007d03901b80c806101800b401c004), (97,0x1fe0f907883841b80cf0668304146090), (102,0xf004001f40e206e02480b4052019), (103,0x2e9058013c09c04001f40c205d0278124040019), (107,0x3fc1f80d406082b01520a304001f40e8061), (108,0x7803801980ae05602a014608003e81800ba04f), (112,0x3f01980ae054028c12208003e818409801c), (116,0x1f80f006e030415c0ac054028c12208003e818409801c), (136,0x2000c10548274122040), (146,0x3f01e00c8057028c12008003801840a8030)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1584d780056142a0015829a800560b2200158408800560a62001583a0800560a92001583bf800560aa20015809e80056002a005d82b5801760202005d80818017601c6005d851c8017606f2005d805980176099e005d82ae801761182005d8434801760b0e005d80968017602fa0670800ac1ed4002b075b000ac16fc002b0007000ac26bc002b0535000ac14c4002b052d000ac14ac002b0529000ac000c002b0a15000ac1644002b0741000ac13b4002b0811000ac1524002b0551000ac1dfc002b0313000ac137c002b04db000ac1354002b0023000ac0bdc002b0001000ac0b54002b0add000ac1514002b0547000ac12c4002b04af000ac12a4002b02c1000ac172c002b029d000ac188c002b0979000ac0bb4002b028b000ac09bc002b026d000ac026c002b0761000ac16c4002b0609000ac069c002b030b049d4001e09d6000782738001e0006000782f28001e00460007817b8001e002a0007802e8001e016a000780858001e064e0007802e8001e00460007817b8001e09d6000782738001e0006000782f28001e002a0007805a8001e0216000780008001e094a000782538001e0946000783af8001e0952000782768001e1242000782098001e077a000782748001e0f6a0007856e8001e0a8a000782168001e0a92000781898001e0622000780598001e0ed2000784348001e019a000781d38001e027a000784628001e0eb6000782b58001e05aa000783078001e090a000782a38001e095e000782568001e01ce00078003803be127e00ef8217803be098600ef849d803be090e00ef83c6803be0c9600ef8077804ce017a0133817e826a2021704a30085c139c021707b50085c0c4c021704d30085c13b4021704a90085c2b74021705470085c145c021704a70085c22e4021702c10085c1484021704f10085c042c026701f70099c1464026705e90099c09840c85012b8258804ae095e012b811781692021704f50085c128c021704e70085c1ed4021703130085c134c021704ed0085c12a402170add0085c151c021705170085c0004021702d50085c1514021704a70085c22e4021702c10085c16dc021704f10085c07dc0217009b0085c18dc021705e90085c1384021706430085c09c40c1500e781718039e14d60b20805ac13b4016b04a9005ac1ed4016b0add005ac151c016b0517005ac0004016b02d5005ac035c016b00b50073c0b8c01cf0b210073c23a401cf04bf03c94035e0f6a00d782868035e05ee00d783b08035e064a00d781938035e020a00d781428035e058200d7832b8035e03ee0784805ac1ed4016b0add005ac151c016b04ed005ac12a4016b0517005ac0344016b00c9005a403460f6a00d182868034605ee00d183ad803460b7e00d1829f803460a7600d1829b803460a6600d1829780346094a00d1825380346094600d183af80346095200d1821580346084200d1814280346058200d1832b80346020a00d180fb8248a019307b50064c1514019305470064c12c4019304af0064c0b340193080b0064c0a940193022f02d8402d60f6a00b5856e802d60a8a00b58462802d60a1a00b58276802d6095200b582a3802d60a2e00b5817b802d6000200b5816a802d6062600b58188802d6095e00b58256802d6016a00c9814280326058200c9832b8032609e200c980408032605b200c980fb8032604ba00c9812d80326052600c983248032609ea00c9804d80326135a00c980d380326160a00c9841280326106a00c980648034602a200d1828f80dc2016b00b5020f402060f6a0081856e802060a8e0081814280202016b013b005ac1ed4016b05c3005ac0004016b0add005ac1514016b075b005ac13b4016b04eb005ac13a4016b04e7005ac0ef4016b042d005ac15ac016b0769005ac11f4016b0549005ac1644016b0869005ac02d401a30a430068c0f4c01a301510068c27d401a3000d04d0402d6000200b583da802d615ba00b582a3802d60f7600b58047802d6072a00b581d3802d6005e00b5800282552010304ed0040c12a4010307b50040c2b74010305470040c145c010300010040c0b54010302c10040c195c010304f10040c07dc010302470040c0914010302930040c13d40f6d005d800a801760006005d80118017605ee005d8000801760f6a005d856e801760a8a005d82a3801760622005d8276801760962005d8257801760202005d806b8017600ba008183dd80206054a00818117802060b62008182d280206059a008181378020604e60081817180206010200b58174802d60a1a00b58415802d60f8a00b583e9802d6064a00b58210802d6077600b58211802d60b2200b58002802d6005e00b5809e802d60a9200b5844b802d602a2099e8040c13ac010304e70040c1794010300010040c1ed4010303130040c128c010304d30040c190c010302cb0040c0204016b00b50068c0ca401a3031b0068c0c8c01a304710068c1d9401a3013104a6402d605f600b58000802d60f6a00b5856e802d60a8a00b582a3802d6094a00b58253802d6094600b583af802d60eb600b58276802d6095200b5801b802d601ca00b58332802d6022e00b580a8802d6010a00b584c3802d60d7600b58068802d6021a00b5852c82492010303bf0040c0e6c0103031d0040c0ee40103013104a3401760046005d8081801760202005d8001801760f6a005d818880176090a005d80008017615ba005d82a280176034e005d80758017615d2005d8040801760a1a005d826780176024a005d805a801760736005d818e801760772005d802e8039e101600e7801b8039e02a20888805ac1ed4016b0add005ac1514016b0311005ac008c016b0485005ac03ac016b0101005ac0004016b0ae9005ac1434016b0125005ac038c016b01a7005ac0bec016b0313005ac11f4016b013d005ac0274016b0151005ac0564016b015b005ac0584016b017d005ac068c016b0875005ac0214016b0587005ac209c016b06ad005ac02cc016b00cd005ac0eb4016b030b005ac0c6c016b086b005ac202c0169) (ReplayFast.packedGroup 3 0x15829f800560a760015829b80056094a00158253800560946001583af8005609520015825e80056097e0015848780056074a001584a7800560ec20015807982b9a000f02fb0003c0004000f07b50003c2b74000f05450003c1d6c000f05bf0003c14fc000f053b0003c14dc000f03130003c0c44000f04a50003c129c000f04a30003c1d7c000f04a90003c093c000f02510003c2854000f08c10003c13cc000f0a390003c1f8c000f074f0003c0294000f04bd0003c02f4000f090f0003c2424000f001b0003c059c0e1d000380118000e0002000383da8000e15ba000382a28000e0626000381888000e0eb6000382df8000e09da000382758000e09d2000382738000e0006000780038005604a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5bf002ec14fc00bb053b002ec14dc00bb04a5002ec129c00bb04a3002ec1d7c00bb04a9002ec243c00bb06c7002ec254c00bb06af002ec0e4c00bb02d9002ec08c400bb01e1027d400560eb6001582df800560aaa0015829c800560a6a00158298800560a5a00158295800560a52001583c08005605f600158000800560f6a0015856e800560a8e) (ReplayFast.packedGroup 0 0x2ec1e0400bb02d5002ec1d6c00bb))))
def a17 : List (Nat × Nat) := [(1,0x7f83f01820ac05182000fa074), (3,0x3f01aa0c105e028c10007d03081680a804c), (10,0x11807f83f01980c105c828c13a08003e81840b404c), (46,0x8c03fc1bc0db06b03301820b605182740c205a02b8130032014), (64,0xff07e03841b80d406483041620a3), (90,0xff07e03c01a80c906082b014609004001f40c005d), (100,0x1fe0c1051810002200f), (104,0x3fc1e00de06783241820a303e81c00c005d), (107,0x3fc1bc0cf064830414609003e81800ba010), (133,0x3fc1f80ec07083701a80c806082b0146090), (149,0x1fe0cf06082c015e0a3)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x781c08001e0832000780238001e0b16000782648001e0052000782178001e07fa0007835d8001e0206000780108001e0236065c8001c0004000702d50001c1ed4000703130001c139c000704af0001c12b4000700030003c1334000f00070005c2664001704bf0005c0864001708030005c23ac001704f304d94001e000e000b80018002e099a000b83da8002e0622000b80118002e090a000b817b8002e0002000b856e8002e0a8e000b81898002e0eb6000b82768002e0952000b80058029e057e00a781518029e100600a781098029e00aa00a784888029e049e00a781438029e0a2e00a7837a8029e0fd600a7817e8029e04b600a782788029e0ad600a7820f8029e074e00a782178029e07ca00a780828029e01fa00a782388029e06f600a783c68029e151e00a785518029e01e200a785308029e003600a7806b8029e072a00a780b981d52001700070005c000c001700230005c0bdc001700010005c1ed400170add0005c1514001705470005c1d6c001705bf0005c14fc0017053b0005c14dc001705330005c14bc001704a50005c129c001704a30005c1d7c001704ed0005c12a4001708ed0005c2694001700eb0005c002c014f04350053c10ac014f03290053c0ea4014f05490053c0b04014f029d0053c0324014f05510053c0344014f07410053c1054014f05910053c13bc014f0a150053c1e04014f08b90053c1484014f06550053c0b64014f01f70053c0bcc014f08890053c248c014f001f0053c113413d1000b80018002e134a000b84768002e01d6000b83da8002e15ba000b82a28002e034e000b80038002e05be000b80118002e05ee000b80008002e05aa000b82a38002e0626000b81888002e118a000b80348002e017e000b80a88002e02fa000b80058029e061200a784458029e017a00a781758029e0a1a00a781288029e0f8a00a780538039e064600e7845c8039e0eca00e781608039e019200e782db8039e05b20666805ec2694017b08ed005ec03ac017b04cd005ec1ed4017b0add005ec151c017b0313005ec13ac017b04e7005ec12c4017b04ad005ec129c017b04a3005ec17cc017b05ef005ec0b2c017b05af005ec0034017b02c1005ec0a74017b01f7005ec195c017b0623005ec136c1171000d80008003615ba000d819380036074e000d806480036000a06808005c000c001709a50005c0b7c001700690005c02fc001701510005c1ed400170add0005c1514001708ed0005c2314001700eb0005c2004001700070005c1334001700230005c0bdc001700010005c151c001703130005c1d6c001704ed0005c139c001704a90005c128c001708c10005c145c0017000b0006c134c001b00d70006c0204001b00c90006c15ac001b03a70006c0f4c001b042f0006c1644001b000500434002e09da000b82548002e0f6a000b856e8002e0a8e000b80018002e099a000b84608002e0a2e000b84d28002e05be000b80348002e017e000b80d18002e02a2000b82a28002e11da000b84628002e01d6000b80d38002e000e000b81888002e0046000b82428002e05ee000b80008002e05aa000b81898002e05d6000b82868002e0016000d80648003601c2000d816c800360066000d801780036001a00bd8340802f6017a00e781658039e088a00e7823c8039e0daa00e784138039e0d4200e781328039e090e00e7834e8039e021200e7834c8039e088600e782cb8039e05e200e7826c8039e01ce00ef8261803be057600ef84b8803be049600ef811880e5201cf07b50073c143401cf006d0217402f615ba00bd805e8039e072e00e781c08039e148a03fc8070c273401c3097b01d1402f6057600bd8261802f60f6a00bd82a3802f60a4200bd8125802f6045203f68005c0c8c0017031b0005c0c7c0017032d0005c002c017b0131005ec031c017b086b005ec00e40bad00698060801a2000f00030003c0b7c000f07b50003c0c44000f00230003c1214000f01010003c001c017b050d005ec200c017b0583005ec2664017b09a5005ec03ac017b0125005ec0214017b00bf005ec030400d301350034402160f6a0085856e802160a8a008580718021601d6008580d3802160a1a0085817d802160002008580b080216010a00bd8059802f6063600bd818f802f615f200bd8005802f6026200bd8063802f610d600bd801c8175a016701610059c054401670add0059c0324025d005d80e881732002b0973000ac1904002b02ad031a4001e0f6a000781888001e0046000782428001e0006000782668001e02020007807d8001e000e001580818005600020015856e800560a8a001583ad800560b7e0015829f800560a760015829b800560626001582a080056094a00158253800560946001583af8005609ce001582548005609a6001583c0800560aaa001581bc800560e96001582b4800560fc60015829c8005601da0015829a80056002a005d8212801760986005d815d8017610d6005d84878017600ba00b38173802ce045e00b38118802ce134e00b381c9802ce159e00b38018822b200bb04cd002ec000400bb0add002ec272c00bb0589002ec093400bb02030576400560002001583ad800560f6a00158188800560046001582428005601f600158080800560f02001583a58005600060015826680056000e001582a0800560ad200158076800560aae001582ad8005609da001582548005615ba001582a3800560a2e00158081800560b7e0015829f800560a760015829b80056094a00158253800560946001583af8005606120015823a8005609ea0015800a8017602e6005d83528017610fa005d818380176121e005d825e80176045607b8800ac1d6c002b05bf000ac1554002b0539000ac14d4002b0531000ac0004002b00ed000ac0de4002b04cd000ac0b54002b07b5000ac2b74002b0547000ac12cc002b04af000ac12b4002b04a5000ac005400bb04bb002ec0b4400bb005d0059c177c0167022b0059c0884016709330059c0b4c016705b50059c1aa4016707bb0059c03840ecd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x36e8005c1dec001704ed0005c12a4001707b50005c2b74001705470005c145c001700010005c1514001704eb0005c1644001709850005c14f40017082b0005c283400170ae30005c14e4001700f50005c0464001701210005c14d4001709bd0005c1ddc001706a90005c1dd40017001b00464001e097e000780018001e0942000783bd8001e09da000782548001e0f6a0007856e8001e0a8e0007828b8001e093a000782348001e08c6000780008001e05aa000782a28001e0626000782738001e095e000782568001e09460007815f8001e0546000784028001e11d6000782dd8001e0432000782e28001e0f5a000785538001e02220007854c8001e1366000781338001e0e82000781cb8001e158e) (ReplayFast.packedGroup 2 0x218000800860f6a0021856e800860a8a0021807a80086004201228011c0b64004700310011c00d4004707310011c08c411a1002183da8008615ba002182a28008601c6002180008008609d600218274800860232002180b0800860cc60021841b800860ce20021801a8008600c2))))
def a18 : List (Nat × Nat) := [(1,0x3fc1f80c105182000fa074), (3,0xff07e03c41a80c1054828c10007d), (5,0xdd810007f83f01f20d405d02d815c0ac05182000fa06102e015009803c01c00c8028008), (6,0x8803fc1f80e006082a0146090030014006000c), (10,0x10007f83e41e80f007403801a80c806282e0150098), (16,0xeac71707e02b014609c04001f40e206e03401840b804901c0080028008), (17,0xba410007f830416009c0308100042019), (46,0x1ea0dc06682b414009d), (52,0x1fe0fc07803041500a304001f40e206d), (66,0x5c41fe0fc07803341820ae054028c12008003e81c40c204c), (89,0xb883fc1f80cd060828c12008003e8184060011), (112,0x4401900a805181c40a0030010006402200e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76f0008c00c4002301010008c1bcc002303190008c1eec0109000b82518002e094a000b80008002e05aa000b82fa8002e10d6000b817d8002e0006000b824f8002e08ce000b82348002e08be000b83da8002e15ba000b82a28002e006e000b80648002e00160011808c80046022e001180b0800460b56001184e680046018a0011828781e82001700010005c1ed400170add0005c1514001705470005c129c001704a50005c128c001704a90005c176c001705270005c28ac001705350005c14c4001707750005c14b4001707670005c1df4001706670005c25ac001709650005c05440017056d0005c049c001701310005c1eec1461000583da8001615ba000582a28001609da0005800180016092e000582a48001601aa000582508001608d200058000800160752000582a8800160652000581f3800160e820005801b800160192000580028002e130a000b83338002e109a000b808b8002e0f1a000b807d82b8a000f04ed0003c000c000f04970003c1524000f04a10003c0c14000f00010003c0b54000f07b50003c2b74000f05450003c151c000f03130003c12bc000f04ad0003c12fc000f008f0003c001c001709990005c069c0017000b0008c0354002300210008c0144002300110030c23a400c302e30030c0184011b01250046c236c011b025d037d4018605f6006180018018608d20061822f801860002006183da8018615ba006182a2801860eb6006182df8018600c2008d83bf80236063a008d829880236006e008d829a802361456008d808c8023602c2008d82d580236104a082c8030c21ac00c300030030c127c00c303050030c125c00c304670030c118c00c300010030c0b5400c307b50030c2b7400c305450030c0c4400c3013d0030c19ac00c309610030c054400c301590030c056c00c304450030c1a3c00c3044b0030c0184011b03150046c0c7c011b05d70046c213c011b0aeb0046c22d4011b03210046c0b9c011b00ab0046c1324011b0b170046c0c64011b07b70046c07940495006180008018615ba0061801b801860192006183cf8199a002307b50008c2b74002305450008c13b4002300030008c125c002305490008c0354002305470008c023c002301a70008c2664002304bf0008c1274002304670008c118c002304370008c1e4c002300ff0008c0cb4002303c30008c0b8c0023066b0008c2584002300b30008c00440849005183da8014615ba005182a28014609da0051800180146092e005182a48014601aa005182a380146011e005180d38014613320051824e8014608ce0051823180146046e0051815d80146086e0051807f80146065a005181e1801460152005183358014612c20051805980146002204248010c000c0043049d0010c008400a302c10028c0aec085d0021800580086000e0021825f800860006002183da8008615ba002182a38008609d20021827380086095e00218256800860042005182678014600a200618300801860c96006181718018600c2008d845c8023603ee008d853f80236153a05fc8030c1ed400c30add0030c151400c304ed0030c000c00c304970030c152400c300d50030c151c00c3008f0030c069c00c309990030c127400c304670030c11a400c300010030c129400c304a70030c128c00c3075f0030c1d6c00c304a90030c248400c303bd0030c15ac00c303d30030c10bc00c303270030c28cc00c305910030c21ac00c301590030c14f400c303e50030c213c00c307630030c255c00c303f70030c29140729005181828014600020051816a801460f6a0051818980146094a00518251801460c1e0051812e801460a1a0051812c801460df60051857a81cea004307b50010c2b74004305450010c001c004304ed0010c000c004304970010c15240043000b0010c0354004309990010c151c0043008f0010c12fc0043049d0010c0c14004304670010c11a4004304630010c0004004302d50010c0c4c004304af0010c12b4004304a50010c128c004307b70010c0144004300210030c0bf400c305ff0030c192c00c302e30030c091400c3060f0030c097400c3050d0030c1fe4160d005180008014605aa005183da8014615ba005182a38014608560051821b8014611720051854e80146048a08e88010c1ed400430add0010c1514004301a70010c2664004304bf0010c008400a307930028c03fc00a3032d0028c0f0c00a303810028c0b8c00a3000f04b0400860992002180008008605aa002183da8008615ba002182a38008611d20021817180086048a00218489800861446002180ac80086077a002181e980086109e03f68005c1ed400170add0005c1514001705470005c023c001700070005c069c001709990005c12fc001704ed0005c12a4001705170005c000c001703050005c119c001704630005c0004001702d50005c0c4c001704a50005c129c001704a30005c1d7c001704e70005c02ec00170a550005c1d74001704d30005c0aec001702fd0005c0444001707b70005c13240017000b0010c21bc004303f70010c2484004303bd0010c0f4c004300f90010c04f4004300510010c01d41161000b80008002e05aa000b825f8002e0006000b81828002e15ba000b80038002e14aa000b815d8002e0222000b83db8002e0992000b805d8002e042e000b85358002e0592000b83ae8002e05fa000b84358002e0f6a000b82a28002e0a8e000b80478002e034e000b84cc8002e09da000b824b8002e0a92000b82508002e093e000b822c8002e08ce000b82348002e08be000b82318002e0eb6000b82df8002e0a7e000b829d8002e0a6e000b82998002e0a5e000b80118002e0016002180c6800860312002180818008606de002181bb8008606fa002181b88008606e6002182ca8008601be06708005c128c001704e70005c1ed4001703130005c134c001702eb0005c2b74001705450005c069c0017000b0010c1d040043055d0010c1544004300e30010c008400c303b90030c0f3c00c303f30030c04f400c300510030c01d41161) (ReplayFast.packedGroup 3 0x6f0005c01240017031b0005c0c7c0017031d0005c0c8c001700670005c1d94001707970005c0244001700f50005c0374001709c10508400160f6a0005856e800160a8e000580028002e05c6000b8095803aa000b07b50002c2b74000b05450002c13b4000b00030002c125c000b05490002c0354000b086b0002c0bec000b04a10002c119c000b00010002c151c000b03110002c1d6c000b05bf0002c12a4000b04a70002c1294000b04a30002c0014001700690005c002c002307610008c0c540023031b0008c175c002305290008c14ac0023052d0008c14c4002305350008c14e4002309e70008c14f4002305910008c1f8c0023099f0008c055c002301610008c249c00230a2b0008c2b8c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb83ad8002e0b7e000b829f8002e0a76000b829b8002e0a66000b82978002e023a000b80cb8002e130e000b831e8002e019e082a8002c21ac000b02bb0002c0bec000b00070002c000c000b049f0002c1274000b00010002c1ed4000b0add0002c1514000b05470002c001400170ab50005c0a8c001701290005c036c001702eb0005c14340017) (ReplayFast.packedGroup 0 0xb80008002e0f6a000b856e8002e0a8a))))
def a19 : List (Nat × Nat) := [(2,0x1fe0fc07c83501820a304802000fa061), (3,0x7f83f01a80c1054828c10007d), (5,0x12907e028c13c09c04001f40f406c0308140098020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5650028c1fe400a30a0f032b400de00060037824e800de000e003781d6800de001600378196800de07b20037803b800de0002003783d6800de0e82003782c8800de0a7a0037829c800de0a6a00378298800de0ece003783da800de15ba003782a3800de000a0037839d800de117200378160800de09da00378254800de0a2e0037816a800de062600378274800de09ce0037816f800de006e005181518014601b600518558801460a1a005182fb801460012005181338238a006f0003001bc1274006f07ad001bc1ed4006f0add001bc1514006f0a1b001bc1d04006f0591001bc0eb4006f045f001bc10dc006f0967001bc01a4006f0a43001bc1ec4006f015900484002e0006000b824e8002e0f5a000b83a08002e0b22000b829e8002e0a72000b80028002e0e76000b81608002e000e000b81d68002e09da000b82548002e0f6a000b856e8002e0a8e000b828b8002e0a8a000b81898002e01e6000b803c8002e03fe000b81ec8002e11da000b80d38002e086e000b827b8002e0786000b80348002e0f2a000b85218002e05ee000b80ac8002e0346000b838d8002e0c7a000b81858043a000b00070002c000c000b04a10002c1274000b04690002c117c000b00010002c1ed4000b0add0002c1514000b05470002c0c4c000b04e70002c128c000b00050005c0eb4001707ad0005c1d04001705910005c26140017053d0005c14e4001705350005c14c40017052d0005c14ac001705290005c002c006f0419001bc134c006f0011001bc1d84006f00f3001bc01e4006f0583001bc069c006f0437001bc033407850011807a80046006e0011840b80046023208648005c000c0017049d0005c0014001707ad0005c1d04001705910005c14f4001705390005c14d4001705310005c14b40017052b0005c1ed400170add0005c151400170a0d0005c1284001709850005c001c001700010005c151c001704a70005c1294001704a30005c12a4001705db0005c12c4001704af0005c0ba40017050d0005c20ac001701010005c2b8c001701170005c002c002305650008c004400a3032d0028c1d9c00a30aed0028c00dc00a300c90028c221c00a302e10028c08bc00a3083902d240046094e0011825280046094600118254800460bb60011800180046093a00118002800460f5a001183a0800460b220011829e800460a720011829a800460a6200118296800460a5600118003800460016001182b28004605f600118000800460f6a0011856e800460a8e001180798004600f20ae48005c1ed400170add0005c1514001700030005c1274001707ad0005c1d04001705910005c2834001700010005c1284001709850005c040400170ae30005c046c0017053d0005c14e4001705350005c14c40017052d0005c14ac001705290005c11a4001704630005c2754001700350005c242c001707610005c1dfc0017007904764001605f6000580038001609da00058254800160f6a0005856e800160a8e0005828b8001600060005824e80016060a0005822c8001608c6000580008001605aa000582a280016062600058253800160946000582618001605760005843580016000a000b80798002e00160011847680046034e00118010800460a1a00118144800460cb20011857380046055a001182f5800460f6e001183178004609b2001182648004600de001183088004604be001180338004603aa00118139800460d9e0011831d8004606160011815b800460022005180308014600a200858076802160196008580808021615560085831e802160a6a008584de802160eee008580cf802160eea008583b980216013e00948037c000400df02d50037c130c00df00030037c0c1400df02fb0037c001c00df00050037c1ed400df0add0037c151c00df00f30037c0aec00df000b0037c008400df050d0037c2b9c00df07b70037c132400df04ed0037c12a400df06590037c0ab400df04d90037c18bc00df04a70037c128c00df08ed0037c17ac00df02890037c21ac00df05170037c151400df03130037c0bcc00df025d0037c019c00df01d50037c09cc00df06cf0037c018400df030b031d4019e0c5a006780ee8186a00c304c90030c0bec00c307b50030c2b7400c305470030c03cc00c30ae70030c151400c301a70030c23b400c300030030c127400c300010030c129c00c304a30030c004400c300610033c0b8c00cf01dd0033c08e400cf05a90033c014400cf02cd0033c032c00cf0ae10033c040400cf053d0033c18f400cf05390033c066c00cf05350033c26f400cf07730033c26040ce90061825380186094600618476801860bd6006183da8018615ba006182a2801860a8e0061807980186034e0061800180186093a006181828018600020061816a801860eb6006182df801860a7e0061829d801860a6e00618299801860a5e00618011801860c2e0061804d8018600a2006180658018602020061831e801860342007e8028c129400a304a70028c128c00a3075f0028c0eec00a308c90028c1f4400a304210028c0fd400a3013d043d400860f6a002181898008609d200218273800860bf200148005c1ed400170add0005c151c001700050005c03cc0017086b0005c0aec001704c30005c001c001704ed0005c12a4001705170005c000c001703050005c11a4001700010005c0b54001705450005c1d6c001705bf0005c14fc0017053b0005c14dc001705330005c14bc001703130005c13ac001704e70005c1294001704a30005c0a8c001705bb0005c2a9c0017021d0005c053c001706130005c1fac00170a8d0005c0bfc001705f10005c0bf4001705c90005c0bac00170ab70005c2aec001702d90005c026c001707b70005c1824001704c90005c0c2c001700110005c002c004301130010c03d4004309e90010c0464004300cf00914002e0f6a000b856e8002e0a8a000b80cb8002e00160021831e8008601ba0021808180dda002300010008c1ed400230add0008c15140023036d0008c0e74002303870008c1af4073d) (ReplayFast.packedGroup 3 0x378064800de14be0037801b80146156a005183dd80146045e005182d280146086e005181cb8014605c600518034801460f9a005184e78014602a2066a801bc1ed4006f0add001bc1514006f0003001bc1274006f07ad001bc1d04006f0591001bc002c006f032d001bc297c006f00c9001bc0004006f0007001bc14f4006f0539001bc14d4006f0531001bc1d9c006f052d001bc14ac006f0547001bc0014006f073b001bc22e4006f02c1001bc0eb4006f04ed001bc12a4006f0517001bc129c006f04a5001bc128c006f05db001bc0f64006f0a1b001bc01dc006f00370028c1dfc00a301290028c10dc00a300690028c290c00a301510028c273400a309f70028c27ac00a302d90028c0e5c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xadd001bc1514006f04a7001bc1294006f04a3001bc12a4006f05db001bc149c006f0531001bc1dd4006f052d001bc1d9c006f052b001bc15b4006f0529001bc25ac0ec1000b80038002e0006000b824e8002e0002000b83da8002e15ba000b82a28002e0a8e000b82588002e095e000b81d68002e0f5a000b83a08002e0b22000b8005800de065a) (ReplayFast.packedGroup 0 0x6f0469001bc117c006f0001001bc1ed4006f))))
def a20 : List (Nat × Nat) := [(2,0x7f83f01a80c105182000fa061), (5,0x7f83f01f00d4060828c10007d), (8,0x4001840bc04901c0064028011), (16,0x8003fc1f20f407803801a80c805c02a0146098), (27,0xc680fc05b02a014609e04801d40a0030), (51,0x1a00c10488238118088)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a3000cc12a4003305db000cc141c0033011b000cc0064006f0565001bc133c006f0111001bc07d4006f0035001bc1dd4006f0981001bc02ac1159003581158144a00370729000dc198400370775000dc0b4c003704bd000dc08ac0e5d00198226800660e0a0019832e800660eee0019816b82c5a001f07b50007c2b74001f05470007c03cc001f030f0007c0004001f02d50007c1514001f075b0007c16fc001f053f0007c14ec001f05370007c0c4c001f03110007c13b4001f04eb0007c139c001f04a50007c128c001f05910007c2044001f07410007c1524001f07ad0007c1544001f086b0007c0a8c001f08050007c0a34001f021d0007c053c001f06130007c1fac001f05f10007c09ac001f02fd0007c1724001f02eb0007c0944001f0ac10007c019c001f0abb0007c00b4001f0aa70007c0b64001f02cd0007c135c001f001b0007c003c00330019001ac15ec006b0579001ac0e6c006b0389001ac0ee4006b0039001ac0434006b00ab001ac03d41159001b80008006e0f6a001b856e8006e0a8a001b82528006e094e001b82518006e0ebe001b82548006e01ba001b808a8006e06ee001b80898006e07c6001b847d8006e009a08e0800cc135c003302f5000cc0004003307b5000cc2b7400330545000cc1d6c003305bf000cc14fc0033053b000cc14dc0033000f000cc14c40033057b000cc15e400330535000cc271c00330aab000cc1f8c003300ed000cc006c00330507000cc04640033011d000cc252c003308e501b64003e0002000f83da8003e15ba000f82a28003e094e000f82528003e0946000f82548003e0bb6000f82938003e0626000f81888003e0eb6000f82a08003e0a5a000f83be8003e0a56000f82b68003e08e2000f82b28003e021a000f82268003e000a000f82b48003e0906000f80588003e0a0e000f808e8044a000b00ed0002c0064000b05070002c04640cc1000380008000e0f6a0003856e8000e0a8a000382a38000e0626000381888000e0eb6000382df8000e094e000382528000e0946000382548000e0bb6000382768000e09d6000382738000e00060005823380016092e0005818280016093a00058250800160a92000580028003e04a2000f84d78003e142a000f84608003e1176000f829a8003e0b22000f82668003e0992000f82678003e0a62000f83a08003e0be2000f83bb8003e0a5a000f83bf8003e0a56000f82948003e0aca000f80038003e0ad6000f83f18003e006a000f80058003e0ec2000f80798003e029e000f845e8003e0aa2000f84278003e01c6000f808f820ba001700e50005c003c11210007815d8001e096a000783da8001e06260007826d8001e09ba000781888001e049e000780008001e05aa0007856e8001e0a8e0007837b8001e053a000782e58001e0c46000784b98001e051600078122823a2000b07b50002c2b74000b05470002c0014000f000b0003c0aec000f00370003c001c008b01ff05114001e0f6a0007856e8001e0a8a000782a38001e006e000780798001e0006000781828001e000e004580028011600160045802280146034e005184768014610d60051815d8014609860051827680146092e005182a480146093e005182338014600020051816a80146094a00518253801460946005183af801460eb6005182748014609ce00518254801461242005181de801460ad6005181d38014607a6005183b4801460042005181f28014600d2005183ca80146145e0051842a80146019a0051843d801460b2200518286801460346005180938014607ee005184158014601b2005182af8014613c200ae8022c1ed4008b0add0022c151c008b00f30022c0aec008b04c30022c13b4008b04a90022c145c008b00010022c0b54008b03130022c139c008b04a50022c128c008b02a30022c16ec008b0aa70022c0874008b07eb0022c2a34008b0ab30022c1724008b086f0022c2ae4008b0abb0022c0e54008b009b0451400de00160037815d800de000a00378003800de00060037824e800de0f6a0037856e800de0a8e00378028800de006e00458151801160252004580168011601b600458175801160a1a0045802b80116053200c2801bc000c006f0007001bc0014006f000b001bc0144006f086b001bc13b4006f0497001bc1524006f0467001bc117c006f0001001bc0b54006f07b5001bc2b74006f0545001bc129c006f04a5001bc128c006f04a9001bc176c006f00d5001bc03ac006f0045001bc14c4006f00370030c260400c3052d0030c1df400c307670030c14ac00c3068b0030c14a400c3004b0030c1d8400c300c90030c27ac00c306670030c159400c302d9052340116000e0045800180116000a004580058011600a200458075801160f6a0045856e801160a8a004580d38011609da0045824b801160a920045806a8011610d60045815d80116098600458254801160a8e0045828b8011609420045824f80116060a0045822c8011608d20045822f8011600020045816a801160eb6004582df801160a7e0045829d801160a6e00458189801160a82004582758011609ce004582538011609460045829a801160a720045829e801160b22004583a0801160ad6004582a8801161446004580348011605b2004580fb80116013600458335801160f6e004580a98011602ba004580d180116099a00458264801160bca004582f4801161376004582b88011610520045826c801160ad2004582698011605ea0045805a801160cb2004583df801160f5e00458183801160ece00458509801160af6004582bc80116008a0061800d8020a00a3086b0028c0aec00a304ed0028c12a400a307b50028c2b7400a305470028c145c00a304970028c152400a305450028c1d6c00a304eb0028c139c00a304b10028c12bc00a30ab50028c1eec00a302a50028c08bc00a305a50028c265c00a300d50028c269400a305e50028c182400a302e30028c1b2c00a304e30028c00dc00a305350028c14e400a3053d0028c164400a3056b0028c02040215) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4a9001bc1ed4006f0add001bc151c006f0517001bc0004006f02d5001bc13ac006f0231001bc2a9c006f089d001bc10dc006f04c3001bc21ac006f0589001bc13e4006f04c904dd400660a720019829a800660a62001983bf800660f6a0019856e800660a8e00198079800660ee600198000800660a8a001982758006609ce0019856780066021a0019800c800de01ea003783b8800de0a1a003782f8800de029e0037805d800de086e003780d3800de075200378435800de00e2003783ba800de13020037800b800de01560962800cc1ed400330add000cc15140033010d000cc151c003300f3000cc2b3c00330535000cc14c40033052d000cc14ac00330773000cc0004003304a7000cc12940033) (ReplayFast.packedGroup 2 0xf80018003e020e000f80e28003e038e000f81878003e0002000f83da8003e15ba000f82a28003e094e000f82528003e0946000f82548003e0bb6000f82938003e001e0019829e80066142a00198506800660a720019829a800660a6200198296800660efe0019823e80066006e001982b68006600620018801bc13b4006f))))
def a21 : List (Nat × Nat) := [(1,0x1fe0fc060828c10007d), (2,0xc205e02e015c0a0038010007c032014), (3,0xff07e03e41e80e106a830417a0a3), (5,0x8003e81840bc04f0168074032011), (7,0x7f83f01820ac05182440fa061), (13,0x18d02300ff060828c0b0038010007c032014), (26,0x4001fe0c105e02dc140040)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab5000cc14f400330539000cc14d400330531000cc14b40033052b000cc27e40033077b000cc110400330001000cc129c003304a5000cc12a4003305db000cc007c0033004b000cc0064004705df0011c12f40047022b0011c1ee4004702b10011c1cbc004705670011c0b4c004700f10011c194c004702d90011c00cc0047058f0011c133c0ac9001981e980066074e0019803b800660eb6001982b5800660b220019829e800660a720019829a8006613020019809b800660c660019817e81bd2002f075b000bc15ac002f0591000bc14f4002f0539000bc14d4002f0531000bc1ed4002f0a15000bc2b74002f0545000bc003c002f0327000bc297c002f00c9000bc000c002f030f000bc0004002f02d5000bc151c002f0313000bc139c002f04a3000bc21ac002f0017000cc10ac00330ab5000cc0a8c003308eb000cc16ec003303d3000cc1d9c003303a7000cc260400330077000cc021c0033004b000cc18cc00330137000cc0bf40de9001784358005e07ca001783ad8005e0ad6001782c88005e0a7a0017829c8005e0a6a001783da8005e142a001784fc8005e0ef60017856e8005e0a8a001780078005e064e0017852f8005e0192001780018005e061e001780008005e0a8e001782768005e09520017800b80066072a001982c580066005e0019800c8008e0ee6002381528008e011e002384cb8008e074e002383bb8008e014209d0800cc000400330327000cc00bc003304e7000cc1ed40033075b000cc15ac00330591000cc1e3c00330769000cc13a400330add000cc1514003304eb000cc13b40033042d000cc152400330869000cc14f400330539000cc14d400330531000cc14b40033052b000cc14a400330a15000cc27e40033077b000cc26c400330a5f000cc0d1c0033007b000cc02ac0033096f000cc2a5c003303a7000cc00940033076303e14005e0006001780a18005e09ce001783da8005e0eb6001782b58005e0b22001783c78005e0ed2001782748005e15ba001782a28005e09d6001782768005e085a001782a48005e10d2001780008005e10d6001781f28005e08da001782618005e001e001781938005e14be001780648005e061e001782a38005e0622001781188005e0f76001781e98005e00f60017800b8006604960019816c8006603d6001981bd80066089a001984a88006610560019840a80066003e001980a8800660d6e0672800bc1d6c002f056b000bc1644002f053d000bc14e4002f0327000bc1334002f04c9000bc133c002f03bd000bc1ddc002f037b000bc027c002f003304b64003e0006000f81878003e0002000f816a8003e0f6a000f856e8003e0a8e000f82528003e094e000f82518003e0ebe000f83ad8003e09da000f82758003e0952000f80078005e0ad6001782c88005e142a0017828b8005e002e001981ca8006604620019855380066113a00198490800660f66001982618006610d6001982c48006609f200198264826ea002f07b5000bc1d6c002f000f000bc15ac002f0591000bc26c4002f0347000bc2b74002f0545000bc151c002f00f3000bc0f4c002f053d000bc14e4002f0535000bc14c4002f052d000bc14ac002f0529000bc287c002f0a15000bc27e4002f077b000bc000c002f030f000bc0004002f04b1000bc12b4002f058b000bc005c003307b3000cc10ac0033021d000cc0064004704cd0011c160c00470a8f0011c1684004709110011c0dec004702cb0011c0f940047044d0011c11fc004700290011c2b6c004700ab0011c009c0fcd0019810e800660f6a0019856e800660a8e00198146800660546001983ad800660ad6001982a2800660b220019850a8006613f2001983bd800660b160019829e800660a72001980798006607a6001980008006615620019855980066097e0019808880066158e001983778006606f60019849e800660992001983b880066005200198173800660456001983bb80066128a03e4800bc1d6c002f000f000bc15ac002f07b5000bc2b74002f0545000bc1644002f0a15000bc27e4002f077b000bc162c002f09b1000bc0d1c002f0547000bc03cc002f03d3000bc14f4002f0539000bc14d4002f0531000bc14b4002f052b000bc14a4002f0a1f000bc000c002f030f000bc0004002f04a7000bc1294002f04a3000bc12a4002f05db000bc1d7c002f04ed000bc130c002f086b000bc0f94002f0017000cc02ac003300190011c0ef4004700230018c19e4006302d90018c00a4006305650018c133c006301110018c1624006302490018c0e9c006309810018c08a40063021d0018c1ddc006309210018c069c1149002384358008e07ca002383da8008e0eb6002382b58008e0b22002384d88008e068e002382a28008e0a8e002380798008e07a60023829e8008e0a720023829a8008e0a62002382968008e0a56002382948008e143e002383c78008e085a002382528008e094e002382518008e0ebe002382768008e0952002380278008e00d600238011800c61242003180d3800c600ea08b48011c21ac004703e50011c1d6c0047056b0011c16440047053d0011c03cc004703d30011c0a8c0047028d0011c0874004708050011c1fac004703a70011c1dc4004700710104400660f6a0019856e800660a8e001981898006609ce00198251800660b0600198476800660422001982698006605460019814681faa001f07b50007c2b74001f05470007c03cc001f00030007c0c3c001f00010007c1514001f075b0007c16fc001f053f0007c14ec001f05370007c14cc001f052f0007c0c4c001f03110007c139c001f04b10007c12b4001f04a30007c0714001f000f000cc133400330583000cc23b400330211000cc2a3c003308c1000cc134c003302a3000cc0a3400330aa7000cc1fac003305a1000cc244400330023000cc22dc003307ad000cc0d2c003303d9000cc0e5c00330381000cc0fac00330425000cc0b2c0033077b000cc1d0400330acf000cc1134003300ab000cc02e4003306ab000cc009c1449) (ReplayFast.packedGroup 2 0xd800c80036001a001f83e18007e13d6001f84fb8007e0596001f816c8007e0aca001f81ca8007e099e001f85248007e03c2001f83288007e0462001f825b8163a003307b5000cc2b7400330547000cc139c0033075b000cc15ac00330591000cc2854003304a3000cc0c4c003305bb000cc0a8c0033))
def a22 : List (Nat × Nat) := [(6,0x6ae2d41600afe1c508003fc1f80f107703801bc0c1054028c120079030014009e04001800bc052019009004401c008), (7,0x3fc1f80e0060828c12207d), (11,0x7f83f01f20e0060828c0fa060)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1428 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1428 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1428 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1428 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1428 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1428 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1428 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1428 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1428 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1428 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1428 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1428 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1428 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1428 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1428 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1428 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1428 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1428 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1428 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1428 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1428 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1428 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1428 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1428 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1428 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1428 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1428 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1428 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1428 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1428 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1428 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1428 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1428 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1428 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1428 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1428 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1428 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1428 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1428 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1428 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1428 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1428 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1428 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1428 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1428 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1428 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1428 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1428 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1428 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1428 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1428 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1428 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1428 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1428 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1428 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1428 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1428 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1428 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1428 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1428 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1428 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1428 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1428 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1428 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1428 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1428 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1428 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1428 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1428 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1428 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1428 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1428 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1428 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1428 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1428 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1428 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1428 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1428 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1428 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1428 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1428 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1428 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1428 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1428 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1428 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1428 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1428 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1428 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1428 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1428 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1428 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1428 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1428 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1428 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1428 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1428 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1428 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1428 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1428 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1428 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1428 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1428 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1428 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1428 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1428 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1428 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1428 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1428 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1428 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1428 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1428 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1428 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1428 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1428 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1428 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1428 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1428 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1428 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1428 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1428 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1428 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1428 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1428 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1428 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1428 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1428 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1428 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1428 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1428 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1428 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1428 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1428 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1428 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1428 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1428 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1428 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1428 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1428 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1428 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1428 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1428 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1428 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1428 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1428 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1428 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1428 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1428 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 52, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1428 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9460) : outRef i%2≠0 → outRef i/2<1428 ∧ newAt (outRef i/2)=i := by
  by_cases he0_74 : i<4736
  · by_cases he0_37 : i<2368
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
        · by_cases he27_32 : i<2048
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
              · by_cases he30_31 : i<1984
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
          · by_cases he32_34 : i<2176
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
    · by_cases he37_55 : i<3520
      · by_cases he37_46 : i<2944
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases he41_43 : i<2752
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
            · by_cases he43_44 : i<2816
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
        · by_cases he46_50 : i<3200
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
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
          · by_cases he50_52 : i<3328
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
            · by_cases he52_53 : i<3392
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
      · by_cases he55_64 : i<4096
        · by_cases he55_59 : i<3776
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
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
            · by_cases he61_62 : i<3968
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
        · by_cases he64_69 : i<4416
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
              · by_cases he72_73 : i<4672
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
  · by_cases he74_111 : i<7104
    · by_cases he74_92 : i<5888
      · by_cases he74_83 : i<5312
        · by_cases he74_78 : i<4992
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
              · by_cases he81_82 : i<5248
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
        · by_cases he83_87 : i<5568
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
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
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
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
      · by_cases he92_101 : i<6464
        · by_cases he92_96 : i<6144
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
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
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
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
        · by_cases he101_106 : i<6784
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
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
    · by_cases he111_129 : i<8256
      · by_cases he111_120 : i<7680
        · by_cases he111_115 : i<7360
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
        · by_cases he120_124 : i<7936
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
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
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
      · by_cases he129_138 : i<8832
        · by_cases he129_133 : i<8512
          · by_cases he129_131 : i<8384
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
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
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
        · by_cases he138_143 : i<9152
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
          · by_cases he143_145 : i<9280
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9460 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9460 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9460 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9460 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9460 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9460 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9460 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9460 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9460 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9460 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9460 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9460 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9460 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9460 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9460 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9460 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9460 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9460 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9460 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9460 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9460 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9460 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 20, newAt (1408+i.val)<9460 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1428) : newAt i<9460 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
