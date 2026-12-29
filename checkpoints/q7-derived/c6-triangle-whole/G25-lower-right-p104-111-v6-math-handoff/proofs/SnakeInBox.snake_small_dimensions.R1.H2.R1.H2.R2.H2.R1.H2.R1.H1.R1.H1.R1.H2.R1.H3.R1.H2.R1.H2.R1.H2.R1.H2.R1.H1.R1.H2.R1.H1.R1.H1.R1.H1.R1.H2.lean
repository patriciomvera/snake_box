import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x156ca9c15f057b2330b9f1620587238854b29e8570883e1f4101c3fe261c401883a1f30cb032b25f89860a2c28a260898025fc28787c87181c5c78b059c1661e001641df477c058c405054026c0fe03f10fc014b09a03260c8431c0c6c0d0033825b096820d0884215083c20e030c140 else 0x4bd4bb5421d1fe89ae25188da21487e495d3bf499389aa25088d621387e074c1d34dc41d8c79837c07901e5cec91704fc81734ea941d0eb41720fad897a24f88d2227884a1f7379624e889a1f60a6cf1c0a68f173c4e232889621087d4de905ccde205c4de005c0ddf326c5a1243c55c) else (if page < 3 then 0x57914cb8a2433b52914a30a982a50a9153289b5519527949b52694c708b21d905ed4ce05e21e704194ac04114a7040549f527627e89da26c898625288de22a88561fa301cc084324c303028c8c498cc8f4438c92322539732511144d58baf2ecd1ff2ec507f2ef50902eb92142ec9082 else 0x87fd63c58ed0a542f0fdb3f68fe75638fd93b8cee23bad5285cc0ee8549a28b88b621887f96348a54bce57d0be12f30be257dcab32ad8abd2ac95842ad566a55fcabc2ac558124cc94024c952024ed66724f4931547c5f717bc5ee54685f217c557d17d151555e226e88ea1fd0f994bf)) else (if page < 6 then (if page < 5 then 0x67359966605988660d98261f587963c58f063b98ec5119447512d448513144951354505e854545e8a2dd8b722da8b4228f89ce25988722028b662cf8a3a27288c22014c4131b5ab530f4c7e2d88a36271895e22f886a2005a6d69e5f1921f4885228489d68448aa2cd8a32270899a256 else 0x69d1e717c2d9fe67f1f037c09ee079bd9986669e917a6d92464899216481e907a3db8a6d69d3774d9b5177c9d486d55dac6d95d2a7631d8476359f067bdd8867b5d8676159ec664dd016441d026435cfa643190b73ddcf66429bc46e219896949ae76b69acc6b21ac76225a6162159d1) else (if page < 7 then 0x7d71e0c7d91dfc7f01e017d760117811f617ef601275f92cd4b4d2ce4ca132b4c9532d4c9d32a4c9932973b51dc47611d748c922f48c52347a8923048ddf986f0dba27b7dba06ec1f2f6ebdec86ee1f5a6edded36e71ed27c99f5b7d61add7d65ae57a69ade7a65ae269cde7369c9a71 else 0x832e0ca6f460f383c9ac357495c2570d5c957195c483e9a7b69ea09b8269a798266098680e0df83799a4668d9a28252093823a08d82a192a64a60b364a20ac52f14b878814795201474790547d521147651f948551dd47f7e5de407e4d4837e55dfd7809f5f77e9e057d89dfb7ef9e00))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x85ba16d86ae1be80ba16480c216686a21597f19fc87f3e14b7f1dfce8529fd28665f717db9f6f7dc1f797d05f407d29f45862e1097d221a37bc1ef8836def47bde0da7bd9e497931e4d793e1687865e16785e1177741dcd83fddd67739d70834e0d075cdd6e8349bd08335bd383e5bce else 0x125442b11a8451822949060317ff5fdd7e45f217c35edd7a95e017715d997595d3d70f5b4d6be5ac169f59cd641563d5294ee1274459d151430cfea3cb0eec37e4dac32ecbe52af8998251079e1cb86be17fc4260d042a708d410881f207d820207e820617e820e07f82121b386d205f) else (if page < 11 then 0x3524d4234ecd0d2de0b732dc0b6b2d80b542d28b412c58b072bd8a622978a5a2944a4528f0a3428989ff27c89e2228489e2264891222487d21d086c20e881a1fd07c3148852613ac482120448411f047711d44611170459112444010f8525148c5201474516143450313ec4f313104b6 else 0x34a8cfa2dd4b6c2cbcaf7296ca4c288ca1e285c9c0267499b22708291f447c61e9d7d35e316f15bb16e456cd5b056b55aa569559855c556f55b155b552d50a54194f050046974a5d1ba46e11b546b91a3465d18f4189052412503a40b50253fe8fa23e6cf943e306713e08f7a3d38f3d)) else (if page < 14 then (if page < 13 then 0x4ba0aa94b9891e498892b3b551fc2498ed247e8dab1c907293698727369116345891613684d9d03d8d9b33900e91c8471b03987190a7828c09b826a098425e05a8168051814405040f803a00d703500c903181478c6e3125f5101d3e28f883e34f863e14f723da8f683d7cf553cd8e06 else 0x625dcd07251c30706dc1a677d9dc674d9cb64018f263bd8ea622d87f61e19e764198f5625988261d566c59c166f5f017633ca15415d84df4535cdf65d30df55d2574752bd4ae5d9174d5cd4997265079d534c79b59fd4d159f472a52ad66852a86aa59b9669599549502c535c2aacfcf) else (if page < 15 then 0x8299e7a86320a486261a78662195863618a8619d9d7672162766e1608579d118525d0f851a0b585121367045cb072adcaa851dca961b948d772603f7721f368039dc27cce00d759dd587fe5d667ee9d5f7b85fb97315ce179edcd78111cdb7ff9cda7fd9fa662c9e7462c18af79b9898 else (if page < 16 then 0x726dab672bd1ce573c7913260ca75181fdf51b5c2f72b145d841e0d871d9f725170e883061c4c6a61c8c7159cb14861a967141e808324c6e6fbcdbd4e0955343d5ce84c05b41639551484f218f863a1bd86de1b67c4df1783adf16869a0e986921a27a8dea682ea1977a921948649e78 else 0x1be86f71bfd1ed4194fa73a294314b79704593167b59f15d829b08a85d1972c598957510a062d002175a5d78031013150d5f497d95ead7ac50d20634f50000802d2e17edd1f25ff57f48c463108c3e30d8c3230b8c2a3098c223078c1630400d994b78c5ab56391fd86fc5c102585b93))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x52f826661cce9329b88aa661dd167d79abc6ad18213fac03214cd819184e05759d21ba2a29a315715e812e212032791a0d0b6da3c7df983c67017cf86e605641718a7431910042c13435c716032a84fb268adc368c4c07950916045e0460d01d4c7963fdde530adda877999c666ec6fe else 0x115846e8c71226057c8ec32de08651b88a614a971772b904b29a4b8744a48655e717d75c55c42371dc397b5894170c44126be45a214a0d7b798d23a72d10af131dd3d30020335741fac4cb925741b8ec060409637e113593288c8446883c3687de58562458c84c495f4eb171b8c55152) else (if page < 20 then 0x7e2dde777ac30a78d996e65c5947654193864b5a0e64c9e387e31f8d7fad80e6529afd813a04f8145aa46a79a9f6aad80f6399959794deb46035b0f6c2e0ef7c79a4268fde5e608d8206089f1d6551b276ccdb3881e9a41859d7fc43298bf0751fe801a57ee046cb866bcdac472cc2dc else 0x6841860ac01b606cda8a0b306e20b5018f6a4202c7f89f3c653194d6a89ccc72f9a2568918cb7779ddc7d31e3a06e5a28688df4f7d52038777d8cc6325b06656d9657a29e6a6c21ea76c29b05530dff57fb204d815203c80e5d1e82f9d1d65141e35a31da283b5aa164b9e827e4a124)) else (if page < 23 then (if page < 22 then 0x81d5d7c7ed18de7a318e066f99c263858677ecd9ba801a13480a4c061c71c6115b98d52a59c1e4bac57d49500f2055caaa0a5a0f609f9c8d78b42d66a80b4d043c1f849496c44e313450f0404331b562a31c8c6b07741da49392560c501894e0d3850df83830e590f443dd0f80df03cd else 0xf30b375948b647194177542d79a7099f570aa007c0d1d8926308e91626d48624d4d747265cec4cf81bf235c1c04c0c2dd4311319038c24f04d00ba1db413002e070f1b94bb94c01eed7ba1ff378e41596e8d8c86479314751dbb2645dab9678a01d06fa01665116a10c19b2c7b15eca) else (if page < 24 then 0x7ca4034167d653018406c590dd336f9d9c972fda516a9631d302453c2fa1ed50abdf850e9418e071c18274b01ee09c973e84c8bc83ff8fa83a2d06654395d955d95773ea4e8c57696645c0d6a547bd067543c7c7384d6a055381c60a855c714e5e5d79a503c70f90843fe57fa25a5700 else 0x7061ded6d18c873218abf36fd71a0f2631635817437064c78064dec34ce5b1c31d9bd84c741fb6410f2514b1ce33d041ed5c081ff57bde5c5c9857707f9a297d81cb253a14e91829fdd6f6c35916a45d90764558047090c8c69ebb62ad2044bb405f019059076cc20001bc2d10b402c8))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x3bd90c80b841b10f7438b060c1c31594c3807bcdb10c085352fd82c372d858d09f121214d0a990dd039d2eac3db04485380e09e2c3b4c0e109ecd838125229165cbbe29a12674741bb143685402efdb7177041e864dd1de6e6da2d167819c437ddf81c241d00371bd7484193a5e780d5 else 0x6dd322169c75105b057e170cd6e0bb92ff09d027514dd0f61d902824b8d1f8068124622fc38f2541b666d81b676e41b206da4bd967d5d447a15a4549a530b6210e9c2ae08be2529ce4079991322b409474b979511b5d2b12144541f9088b26bc7c92b9964577457eb5e6dfa33588063) else (if page < 28 then 0x3b1cdfa6b09aae6e0435842b9e1f6afd59d50e60c4717d0ad1549fde021deae23e57185c7c35d03ad2f106ad5cd078436f0b00361073c19a36d03ca14e811d173106c0219a923b688fe41a834e3b64d6823d01c436d41a60e882f82e9c1170831be8605417e1d648fd6aa920003a81c8 else 0x47443a80e9dc386bd11ca59d43a00e702bf2a9c42546f924205887cf2dd01a707b143751a9c2566c9e21516135f7115c3a51903df5ce8ebf62458775e1004d75fd9eb72e810a75197288501fda1521b8e5258c222f8d4945ca446f2f511a401edebc6a3c6ec35e43087b701d83091ec6)) else (if page < 31 then (if page < 30 then 0x424b35630c3712e0d3a94e7cbc14cd92fa44e124f44cdf5644d5a877968ecc4504dc63b29e5244bcece449dc8965a110820b5c8a6991b4044d1796516536044c5c7144a1c9e70712c515e85ea719daf8151dc46710c0680b080726c90b960259c917239ca344e8bd83b09af10d41c7f else 0x50e81c1219cba92fbc4710270348432cee55c852c737152f626492ca714cca32e84ca82174a1d727545a50d917e600dac551a48e62edcfff01a806b56fdfae59d87527151c97115cfe87241b395cf15e64b2db2e3b0ca676a18deb17d50c186455a42f00ac0176819b4b2107272606d5) else (if page < 32 then 0x1b6ddb45e35a2c0d89d651b99d293a65cc03b15b49508c1a50de513d2fb5b8c04b8722748cc4016545323188e977495cbb24e513f6559f801b09cc27df0d7135c03d762b0c05480561e0169e2a23151875f3a0bc1d18c9c4b108d122e90d97139b3e713cb9132ad12e51b08ea4d88a31 else (if page < 33 then 0x4338ca961d07c156f982c46fd85856e9f476ff4af8559452d26acb6222ac82a3e2d6ca6f695732e2ca6f60f55cc181439261b0b7f3e91f747dcd8396339e89615185560f981879f1bff6a059767cfa11c60ecce1338a1858475f6d60fdf7b605d81286101a460ddcb541ddee5800c5a6 else 0x23225100c4832658146841441115544264c543e5374d7801817ad02780fc6c445eb7714263485c58547dc60150f4604018a03e41a4c4a31a1e0e8188c0e327934b702d0a124dcb905814938164c7a6611dff16e79c0a5a5c04a))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x29414b971385d430b149a0e523ae6d8009f335c5758eb96158eba3ae4ebc00116045677aa0944585838138205dc16083fd3c0510b22a8bdc52314a00ddcfee01d1feb0df81b02dc1d3f336549274e40652db021e06f41be2f2056630d41b8023c07f0e20ed9588d62730c857a3f4162c else 0x728a3ae8eb9bb357d23ae6e79160458a3ae8eb917945ea3ae8eb9a927904cec8eb9ad08eb92280e8c08200fa3ae8eb962b16cdb5d3370aa57c21a490b6450c7fbdcb18eb94c2182419a52e024f4d3d1215864b8e8eb81d18eba3ae61f20fe078e21c014c38f521c62d2b1535c12a4375) else (if page < 3 then 0x65823ae52aa3ae8eba3ae8eba3ae8eba3ae8eba3ae4c423ae52341e816c84ab82f1b624c4dcac713d7e88eb85ae8eba3ae8eb8aae8eba3ae8eba3ae8eba3ae8eba3ae8eb857214b4ce072adcad8eba3ae83463ae12aa3ae8eb962972a9178738917145851208eb82fb2fb63ae8eb893b else 0x8eba3ae8eb995f8eb9fda08ac22a8eba3ae8eba3ae8eba3ae6e0e3ae8eba3ae8eba3ae8eba3ae463e3ae8eba3ae8eba3ae4a463ae8eba3ae8eba3ae71e4202697a3ae8eba3ae8eba3ae8eba3ae8eb98458eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eb8bcf65b23ae8eba3ae8eba3ae)) else (if page < 6 then (if page < 5 then 0x8eb8577708d6d38eb9b82684da7f8eba3ae70fe3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae63123ae8eba3ae8eba3ae8eba3ae15d06188eba3ae8eba3ae8eba3ae8eb80e58eba3ae8eba3ae075a3ae8eba3ae8eba3ae8eba3ae8eba3ae7d023ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae0b4e3ae8eba3ae8eba3ae8eba3ae403e3ae07fa3ae8eba3ae8eba3ae8eb9d6d8eb9d4a8eba3ae021a3ae8eb9c518eba3ae00de3ae84563ae8eba3ae8eba3ae8eba3ae5f9ddfc714e3ae8eba3ae8eba3ae8eba3ae8eba3ae8eb9ff28eba3ae8eb9b0f18e63ae635a3ae) else (if page < 7 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae13b63ae8eba3ae8eba3ae8eba3ae8eba3ae32ce3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae) else (if page < 11 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae)) else (if page < 14 then (if page < 13 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae0bb63ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae) else (if page < 15 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else (if page < 16 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae) else (if page < 20 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae)) else (if page < 23 then (if page < 22 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae) else (if page < 24 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae) else (if page < 28 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae)) else (if page < 31 then (if page < 30 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae) else (if page < 32 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else (if page < 33 then 0x8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae else 0x23ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae8eba3ae))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4101080640238408202100ee101080740230404201d008c101080740338408202100fe1010807c0230404201f008c1010807c0330807c0320118202100f8076100f80740231f08cc7c2237c07e01f007fe01f00b803ef80fc03e01bfc03e01b007c742331d088dd00e806c01b0807403600d8403e01d00ddb01d807c0376c03e01b005f601f00d802ed80ec03a01bb601f00e806fb00f8074037f00e806c01719088d900c805c02b0806402e015ae03700f805eb807c02e007dc03e017003d701b806402fb806402e007ae01f00c805f700f806402ff00c805c00f3c05e01f007de01f007801ef00f803c0173c05e011007cf00f804401f7807c02200fbc02200f003de011007802e8813402200d9a02d00880366807402200db403a011006cd008803400bd008803400b3402200d005da011006802e100c804401324052019004c9014804401324032011004d201900880272011004801648044012007,0xaeb0abd0a8f0a610a330a0509d709a9097b094d092008f208c508af0899086b083e081007e307cd07b70789075c072f070106d306a60678064a061d05f105db05ad05800552052404f704c9049c046e0441041503e703ba038d035f0331030402d702aa027c024e022001f301c50199016b013e011100e300b50087005a002e0000) else (0x7f02080fc0770407e03b00fc101f80ec05f0407e03b01bcec25f3b094cec23f3b08ccec2233a05d00f807803b01900a80353a05d01e807c03c01d80c80557607b01d806e6e12f9b84a66e11f9b84666e1119b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016b703b80dc02f6e07701b809edc06e02700bdb80fc06e017e204101880a6080c4052011e204101880b6080c405a0118203101680a78810406202f8203101780a7101780b40230406202f016cbc25b2f094cbc23f2f08ecbc2332f088ef01780ac04f2d094cb423b2d088eb01780ac017ac07602f015f602f015802f580ec05a02bec05e02d015ca423f2908eca423329088e701b80bc04fb80bc04e007ce037014809f7014809c00f9c05e029013de029013801f701780a404f02061020808708104042011c2041010806708084032011,0xa9b0a6d0a3f0a1109e309cd09b709a1098b0975091108ad087e08680852083c0826081007ac074806e406800651062205f305c405960568053a050c04de04b0048204550427041103fb03e503cf03b903a30375035f03490333030502d702aa027c024f02390223020d01f701c9019c016e0141011300e600b9008a005c002e0000)) else (if page < 3 then (0x19e06f028813ef814409e047a685068813408a00dba051026811768134096045d604f025802ed813c09600bd604d025802f5813c09a04ba484bf481640a2049d2059024811748144092045b20510248117481440920479204702280268e10dae04f023801f3815c09e0479e049023801e8a10fc502a811400b8a06502a81171409a045002e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004140060020008203c01c00c00418204101880870410204101ce08104072021c102080e40638204101e8086080f4062021c1040810407f8204101f80870408203f018e0810407e03dfe03f017807ff80fc06e01ffe03f01d80dff01d80dc03ff80ec06e02ffe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02f,0xb650b360b080af20ac40a960a680a3a0a0c09de09b0099a096c093e091008e208b4088608700842081407e607d007a107720743071406e506b606870671065b0645062f0619060305ed05d705c1055d04f90495043103cd039e036f0340031102e202b402850256022701f801ca019c016e0141011400e600b8008a005c002e0000) else (0x171088c081c40d2051e206f0348147f81bc09e02ffe07103780bfe81b409a02de206d02680b7e81c40da02dfa0710368137681ac09a02df206902480a7881a4092029f207103480a7c81c40d2049f20710348197881a40ce029e20690338126c2141b08476c2119b084470817c0ba051af8517f817c09e01ffe05f02b813ff817c0b601fbe05b027807ff81840be01ffe06102f813fe817409a01dfa05d02a8077e81840ba01dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02a8137e81740b601dba05b0268077081740b604df20590248067c81840b2019c20590248067c81840b2049f205902a8067c81840b2055f205902b8066c815c092019f205902b8127881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204de205102780470814409e049c205102781369e12fa7847e9e111a701b80bc050027812808c00ea703380dc05e028013c094046,0xb150aff0ad00aa20a740a460a1809ea09bc098e09600932090408d608a8087a084c081e080807f207dc07c6079807820754072606f806ca069c066e0640061205e405b60588055a052c04fe04d004a204740446041803ea03bc038e03600332030402d602a8027a024c021e01f001c2019401660138010a00f400de00c800640000))) else (if page < 6 then (if page < 5 then (0x27412208d045ec8324132089a104c8244113920a9048822724132091044d48264122089a904c822410b32091044821724132089043d48264112087c9048822410f32091044821e040e2061020c081e40c20418103c81c40830207d0308106040fa071020c081fc0c20418103f81c40830207f03c8106040fe079038c081fc0fa0418103f81f40e37f0bedfc2f37f0b8dfc2c37f0a0dfc25f7f094dfc2337f088df42e37d0b0df42837d097df423b7d088ff03d816c077fc0f606b01dff03d81ac0b7f40f605b01dff03e81ec077790b8de428379097de42537908ede423379088c081e40d20598103c81dc0b30207f03c81dfb819c0ae037fe07702b80dff81dc0ce037f207703380dfc81dc0ce057fe07903b80dee2161b88506e212fb884b6e2129,0x91208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c4059505660537050804d904c304ad04970481046b0455043f0429041303fd03e703d103bb03a5038f03610333030502d702a90293027d02670251023b0225020f01e001b101820154012600f800ca009c006e00580042002c00160000) else (0xb105682ac11b620ad0558297ac1760af055dd82bc15608bbb05682ac117d60af05682aeec15e0ad055f883a41620a9e905882a414b620a90528226c41520a7044dc82c41520a7bf05b82bc14fce0b7053821edc15e0a7043f382a414e087b7054829c10fce0af054829edc15e0a9053f08304142091c10508264123c20a104e82670414209d04cd08274132091e1060828413f820a104f82668413e099048e0828413e09da104f82741234209f04e8266fc17609f04dd0827c13a09bdb05d827c137b609f04d822eec13e09b045ed82ec13a09bbb04e826c117b609f04e826eec13e09d04dcf827413608bd905082641137e0b704f825f5c16e097043eb82dc13e097b704f825c10fae0b704c825f5c132097043db826412e087d704f826412f6e09f04c825e7c132097043f88344162091c10588284123a20b104882268412208f046f7833c15e08fcf057827c11f9e0af048823f3c13e091047d7827c12208fad04e823410b9a0ad04882367412208d042d6827411a08b,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x17e0bb05b82bffc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb057e082fc1760b7ff07d82fc177f40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec16409a01d7d02f01760b20550268075f60bb04d80efec1760ab01ddd82ac13603bfb05f82ec0777e0bb04d80eefc1760ab01dde82ec13603bbd05d82ac077ec0be05c02dc1640a604b7b02f81700b7059025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0b704b80dedc14e09701bdf82dc12e037bf05b829c06fee0bf05b829ee416e09701bdf82e416e0378083c41820b1f106082c4123e20b10548247c41820b1054e082c4152091f105882b4123e20c105882b7041620ad048e082c415a0a9f105882bc123e20c105882bf041620af048f882c415e0a9b105782a4123820b105782a7041620af056f883bc1620afc105f82c415f5e0ab053823fbc17e0b1057df82c415e08fef05882bc14f620af053823efc1620af053d882bc15608fed056829411bda0b10568296c415a0a5046d682ac14a08d,0xcf90cca0c9b0c6c0c3d0c0e0bdf0bb00b810b520b230af40ac50a6f0a1909c3096d093e090f08e008b108820853082407f5079f074906f3069d066e063f061005e105b205830554052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x78834419e0c9e1068833c193a20cf0668247c41a20cf066f0834419e0cdee06f034019e0ca063023bb81bc0d0067832818c04ede068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013bc41da0d1066ee833418a08dd1066831411bda0d10668317741a20cd062e6832c18a08ded066832c18bba0cd06583173c19a0cb045f5833c19a0cbdb0678334197d20c90628227641920c5044e8832418a089e9068832418bb20d10648317a41920c7062ec832418e0c5d1067832418fce0cf063821f5c19e0c7043f3835c19e0c7e7064831c10fce0d7064831f9419a0c5022e6832418a04580030417c0bc05c02c01410106082840830106082c4083820b10508106020c10588287041720b1020c041820bd020e082f4142041c105e82c40830106082fc083820bf05081070417e0b1020c041820bf058e082fc1620a1c105f82e4163820bf05e81070417e0bd058ff82fc15e09fff05f82dc13ffe0bf05b82befc16e0af04fff82fc17609fff05f82ec15f7e0bb057827ffc17e0bb05bdf82ec16e09f,0xcff0cd00ca10c720c430c140bbe0b680b120abc0a660a1009ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f4049d046d043d040e03de03af037f0350032102f102c2029302630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x4041fa0f506efe83ec1ea0ddfd07d83d41db0107e83ec1ebfe0fb07582effc1f60eb06dff83f41f60bbff07e83ec1b7fe0fd07d83afe41ee0f506cfb839c1ae0b7ff07b835c16ffe0f707382dffc1ee0e706bfc83dc1ae0b7f907b839c16ff20f7073835ffc1f20f705bff83e41ee0e7ff077833c15fde0e706782bfbc1d60cf057f883bc19e0afff07883bc15ffa0ed06682b7c41da0cd056fe83c41da0adf1076839415bfa0f10768397f41da0eb066f883b41d60adfd07883b41d7e20e906482a7e41e20e9054fc83c41d20c9f10748394153f20e907382a7e41d20e7064f883a41ce0a9e106e8344143c20dd06c8287841be0d9050f0837c1ba0a18083841be0ddff06f833c13fbe0d7067827f7c1b60cf04fff83841be0cffd06e833413bba0d50668277f41c20dd066fe83741b609ddd06d833413bf20d90648267e41c20d9064fc83641aa0c9e106c8354133b20d70648267e41b20d7064f88344192091f10708344193e20d10668247c41c20d1066e8833c192091,0xbc30b930b640b350b050ad60aa70a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x12609001180427812001e00980427012609000e00426012609000c00438a0c4e2811202081ff03ffe81f7ec0f7ee077f503af981cfc40e3de06fed036f581afa40d3ce067e1030ef817f740bbb605bd902cea8157440a39a04dc9024df80fee407366033b1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca80564c027220118f007c680362c0171200985002c041e20e1060c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9060c041fe0e1060c041fe0f9060c041fe0f9078c041fe0fd078ff83ec1ee0bf,0x71506e606aa066e0632061c060605f005db05c605b1059c05870572055d05480533051e050904f404df04ca04b504a0048b04760461044c04370422040d03f803e303ce03b903a4038f037a03650350033b0326031102fc02e702d202bd02a80293027e02690254023f020f01df01af017f014f011f00ef00bf008f005f002f0000)) else (if page < 11 then (0x380126060011e7024c09c023cc04981300475c093017008ff013c09303e007be013c09303c007a7812607300f78027812607000f70027812606000f67027812604e00f66027812604c00f64027812604800f5b027812603600f57027812602e00f56027812602c00f7f027012607e00e7e027012607c00e7c027012607800e78027012607000e70027012606000e67027012604e00e66027012604c00e64027012604800e5b027012603600e57027012602e00e56027012602c00e7f026012607e00c7e026012607c00c7c026012607800c78026012607000c70026012606000c67026012604e00c66026012604c00c64026012604800c5b026012603600c56026012602c00c4c024c0460189c04c024c038018fe07e02400fc07c0087f03cc12007e00866032012004c0240043f013c09003e0078021f009e04801e003c010f304f024003c010cc04f024009801e00857027812002e00f0042b013c09001600780219009c0480120038010a804e024005001c0084f027012001e00e00433013009002600600213c09804800780300109c04c02400380180087f024c12007e0087e024c12007c0087c024c1200780084982400e6010f004982400e0010e004982400c0010ce049824009c010cc0498240098010c80498240090010ae049824005c010ac0498240058010,0xf4e0f1f0ef00ec10e920e560e1a0deb0daf0d730d370cfb0cbf0c830c470c0b0bcf0b930b570b1b0adf0aa30a670a2b09ef09b30977093b08ff08c30887084b080f07d30797075b071f06f006b4066b062f05e6059d0554051804cf0486043d03f403ab0362031902d00287024b020f01d301a40168012c00f000b40078003c0000) else (0x7f03000fc040011f002b00c002c011fc03cc13c07800f7983c013c07000f7f030013c07e020007bcc15809e016007be01e609c03c0073e01e009c03c01c0039f00c804e01e009001ccc064027009804800e7f030013807e0200073cc13802300e57027813802e00f0072b013c09c0160078039f00f304c01e0031e60ae04c00b80315c09e04c00b803c018f304e02600380189e04e026003c01c00c7f03e012607e03c7c03c01260780387e038012607c0307c03801260780307803801260700307f033812607e0277e033812607c0277c033812607802767024c0e604ef0067024c0e004ee0067024c0c004efe066024c0fc04cfc066024c0f804cf8066024c0f004ce0066024c0c004cce066024c09c04cfe064024c0fc048f8064024c0f0048ce064024c09c048fe060024c0fc040fe06001f8080013ce05d024c09c03afe05b024c0fc036fc05b024c0f8036f805b024c0f0036f005b024c0e0036e005b024c0c0036ce05b024c09c036cc05b024c098036fe057024c0fc02ef0057024c0e002ee0057024c0c002ece057024c09c02ecc057024c09802ec8057024c09002eb6057024c06c02efe056024c0fc02cf8056024c0f002cf0056024c0e002ce0056024c0c002ce00560180058013ce056024c09c02ccc056024c09802cb6056024c06c02cae056024c05c02c,0xf5b0f1f0ee30ea70e6b0e220de60daa0d610d180ccf0c860c570c0e0bc50b890b4d0b040ac80a7f0a430a0709cb098f0953091708db089f0870083407f807bc07800744070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 14 then (if page < 13 then (0xfa03d01dfa03b00ec101e80ef90148067c81040730407201982039014f901c80df901b8067901b80a6080e406fd404b28057d00afa025cc02b98097d019f2033ec06e033ca02d012e5014809690128016d01480967011d500a8016a807402b54032015c805400bd00c8056580ac0175806c0175803c017b007802eb006802f600d005c700b801e700b801e3802400f3802400f7004801e2809400b1402a0058a00d002ca00d002ca009002d4012005b003f16381ec2357ff03e01e607e03c66032015c04c02400bbf81c00ac03f0180059f80e005601f00c002cf307002b00c002ce005601cc0c002cf007002b00e006001670033015806002600b3801900ac0300120059980c8056013009002ce006002b00c00400167002e815806001d00b38015c0ac03000b8059c00ac0540180058028,0x990096f094f092e090e08ed08cc08ab088a086a084a08290815080207ef07dc07c907b607a307900770074f072e070e06ee06db06ba069906780659063a061905f905d905ba059a057b055a053a051904f904da04b904980477045704370418040703ef03d7039b0352030902c00284024801ff01b6016d012400db009200490000) else (0x26412a0859d04c8256cc1273609397049ca824eac11e08b9b047822eac11a08b8f046822e9c11e087a7044821e5c1120878f044821e9411a085a504482163411208593045c9821e2c10f260858b042c38217a81940abf40ea055f207502afd03c81d7d81bc0d7b40d602bda06b025fb03681af3811c04fdc0ce047de067013f7037819f4819c04fdc0d2067de069033ed03281174819408bcc0d7cc0cfcc0cbec0b601bb604b00df702b805fb815c08f640ae017ee05902bd902b811ef81640af5408a015ba055022f502c8156c815408b54027cc0ab6c0ab5c0ab4406201900a804c0240116880c403201300900450027d02080f6080f403b0407a02d,0x7e607c407a2078d07780763074e072c070a06e806c606a406820660063e061c05fa05d805c305ae05990584056f055a0539051804f704d604b50494047304520431041003ef03ce03ad038c036b034a03290315030102ed02cc02ab028a026902480227020601e501c401a301820161014d01390125011100ba0063004200210000)) else (if page < 15 then (0x7a839418bda0e5052fa83b41cbd20e5062fa83a41cbe60ebf3073f5839fcc1cbd60e5e7072fd836c137be0db04dfd837c1b7ba0db04dfd83741b7be0dd06dfb835c12fee0df06bec835c12fee0d906bec835c18fbe0d906bee83641abe40da06b0350125e6093db049eb824f6c1afaa093e406a03301900c50427203501980c50420113f417a09dfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe4172099b90548267e41820b9c105c8267e41720b7b905b8266e416e0a9c105c82dfd01780b80590290129ea095f5052d28257d417b7a095f505cdc8256f4173720b3e505282179415a0a5ad0528216a414a085ad05482967412a085,0x80b07e907c707a507830761074c07370722070d06f806e306c1069f067d065b0639061705f505d305b1058f056d054b052904ed04d804c304ae04990484043b03f203d003ae038c036a03480326030402e202c0029e027c025a0238021601f401d201890174015f014a01350120010b00f600e100cc00aa00880066004400220000) else (if page < 16 then (0x1ca0c505e02e0127dc0be05802bc14c08efe07e03ec1d4093e705f02e016e09301b7f03b81c00d0067832818c09302756027813009301b80b002f9c09e04e024c09c041010cf02701300930208087f81f00f004982040830007c83d01ce0e106482e3c41820bb058824c083f20e10608264127fe0f10778390127fc0f8070024c102041e2839419bc50728327a815c0ac055824e000f107603a01a00affc07c0380126081020d4024c05140060020008203e0180083fc1c20c104f824f7814009f049823a000f907883601a00c905c02c01278a0ac0540294127550127820b702080def814009f049823be01c00d906282e0140093f507402c01520a6e283341936004001840bc05c0280083c81be0d4067827c1252e03700f806002f015009afc07f03d01d80dc05e01f7c03c01d40c806002e81680997004001c40d806802800c37817c0a004f826812d820bb02080eea414009904b0250123cc0d6067031c10dc50268127d41ca0d5fd07a8397e41ea0e5fd07c83d7ec1e7ee0f3eb06582afec1d60abfb075832fbc1d60abfb07783afb41d60cbfb07683afbc1da0ebe7063829fdc1ce0a7f7073831fdc1de0e7e9073829fdc1d20e7ef074839f9418a0a5,0xdfd0dc10d780d3c0cf30c830c2d0bd70b8e0b450aee0aa50a690a2d09e409c1099e0962091808cf08ad0856081a07de076d0731071906ea06ae0658061c05f905a20559050204ab044903f203a9037a033102f502d202b0028e026c024a0235022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x4a40e803c01c00c80480148c81d007803801900900294103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040cbc63505d00eb811bb41c0060db46af06b03500ac054db46b106b015b6c1b0c1ac056d60687067013ad415fc13801cb5057f04c0063961c5c1cc066e5870307201936c1abc1a8054d606870660132c015541240900090042bf1554124012b0009004502181080100050018009cb41e00ea03801abab1cb41d406aafc08a04302100140060025540450210014004d1065d0640123b483f01f007c03c76b07c01e3b51d041e4072eae0f203971419c040e28338181c502701038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba36a0b03698aff55010c0840030012e013e09d04c82581110007f83841b80cf0668283b81760b0057829811dcc0d6064031c10d0007c83d81ca0c505c7f83c81be0d404f824bfc1e40df06a033c1253a03d00f807803b015006bb819e0be05782a414c091,0xc930c3c0be50b8e0b5c0b2a0af80ac60a940a620a3009e409b20980094e091c08ea08b808860854082207d607a4073106f206c00667062805f605b705920560053b051804f504d204af04990483046d04570432040d03f503dd03c503ad0395037d0365034d0335031d030502ed02ae0265020e01c50189013f00f600ad00560000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x71018a045e2047807c02000f806401c00bf107203501a20cf06282125c06e01f00dc06002f01500a6d30270039698130018e406a033018a0a90488226000f807083701a80d006402801319c0bf05b82bfb817c0b005782a811ddc0be05782a814c08ecc04e024011a08a0427101e60bd016d54005001800918030812407001900a0047401980a004e024411c08a0440212bf03401400920470220082031016804b880f306702ff4387141e6055d620f38e01840aa03b00f8077701780a004e8268119dc0de067833418c08e0276782f81600af055029bcc19c09e00f7f03e81e409e04d01d80dfcc17a0bb0160073241600a004882381197807603700f807403200cbc05802b41540a40467883b01d00e10680304161e609f048823c109e60ae05602ac115dac2020c103e01e3811abc1e7c406082ffe01b40d606a02b80f002edc05e028013a09a042d0018008002080f80760380187803a01800b805702b01520a605200c3ab1c0c0e206f03200bef808003e81d00d805c01e75638181a80cc064eac70303881bc0c804fa081e40aa03c01c00c804801d9601c40ca03b01780b70413a09a04c8233341780a004e824f761abeaa021009e02f0078013c41820be05e02e0140040eac70307201fc0de064027f4108083c818207e03901c3f81e40e407103701a00c805e02a014007c03b018008802555010804f00f803c009c00d006002c013c09c0488238118020b805802a414808f043c001fe0f307002f813d4006002000fe04101e00dc041f80e006e83681a809ce006f83681ac0ce04f7503681980cb0456d02e813c09b0454ec0e803c01c00c8048014,0x12cb12a8124411ee118a1165114010ea1079104a10010fb80f6f0f3f0f0d0eb60e460dc60d960d640d4c0d020cb90c630c1a0beb0b960b5a0b110abc0a730a1d09e109a509660941091e08c8087f081b079e075206fb06bc0670060c05c20586054a053204e60490043703de032102d50258020f01c50161011800cf009300570000) else (0xba00c1050824c030010ba00c1050824c038010e80703bc02000f2074038819c06f2e01f00dc06002f015004400ffc0f206102800dc03e0199e04c024c120061010f403601a00c9063031388093020dd004c024c0317401260900086af04981a80cc064f907883a81d2093ae04981a80cc0640175d004e024c03974013c09300f634057024c120041018fc83c017009304401c0090018e820f004981c3a083e0126078fe04981f80d40660327f038017c0af050027c127c409b01640ae0410137e03801780a004e824fc41ca0b705782a78019009303c8164033c00dd06602701275c0ac04f024c12002c007ff038019c0be057027c126090f905c027012604101080478a0e504982400212c02680f006002d0150093c41d60bb05802b4149c505b80df601700a004c8258129d00dda071037819005f6c09001b0042000c105f02c013a099a001fc0c204101e00e006002f0104001fa0fa07a033418a0bce282c414204ee202cf8a0bb01dde010007d03c81d80d0038eac7030b802000e206c028011406002feac7030b802000e20640278134060029c805402601120860424e817407a01f00ec05401a8003c41dc0e506282c3801740ac030010407b380980498240082021ac04e02601260410160087d81c00b8053024c0c00369700f806e03001780a805200efc06602f013a0930467883a016e0af05482938a065026d000f207102080ec03e011e046af06d03581a93a05d00f8076039015006b8804101ff4037681a80cc064e046b19b02d80ae04701f00e006e032,0x11b8116c1120110810b1104d0ff80faf0f660f430f110edf0ea00e640e1b0de90db70d6b0d080cd60ca40c5b0c050bbb0b720b360aed0ab10a5b09f809a20965090e08c508a20859080d07de0794072306cc069c06860663060c058c050c04c3046c042203d90390033a02e40280023701ee01cb0174013500de00bb007c00640000)) else (if page < 20 then (0xf107703b01d00d00587f037c1b40d6067027bf81c00df06d035813d2c03600c005a02a0064001c20dc06c0340141d00d80680324188088e806c03401920c60446c02e013209604a0223601700a004c8258111a00b0050024411c088d0050024411c08c0446802c01400910470233401600a004882301110007083781b00d00504001e20ec07403401610007883b81d00d00584001f20f4074036017190098048022410c084d805c028013209404470028413c09c04c0242000ff07b03b81bc0be8003fc1f40ee06f02fa000ff07d03d81bc0bede05f028013e0960475f028013e09a04b023b7814009f04d025811dbc0be050027c13408ec8054024011208604263029812c08e044021ee01600a90530290111d00b805802a414c0a4f007483981c80c80545402601200890430213c01c00d10670330121c00d10670330190090fc07803b41d40e40667e03b41d40e406602b3b01780b005682a8119d80bc05802b414808cec05e02c015a0aa0526602b013808d0450212b01380900468228109980ac0480234114084f007683a81c80cc0566c030413a0990446c02e0132093048fe838413a093048f0833c13e093048fe83e81f20dc060f6030415a0a90464001fa0fa0760373b584001f40f607703780fd978c6a140060020007c03c01c00c38a0c9042c600ea05801000640110007f83e41e80e706c02e2aa007c02200f00274107e024c0f95f812601d008803400d69c13c09300f5d82b014009d0498242b813c093048023f58824e3803b00f807403200c,0x11a01157110e10c5107b10310fe80f9f0f560f0d0ec40e7b0e320de90d9f0d550d0b0cc10c780c2f0be60b9c0b520b080abf0a760a2d09e4099b0952090908c00877082e07e5079c0753070a06c10678062f05e6059d0554050b04cf04930457041b03df03a30366030d029a0277022d01d601970165011900e7009e0062004a0000) else (0x880140060020008803801110018008002200e006002220050018008002200e0064600b003801000640280088c00e004001900b00500119e0c9058028013209104747007802000e806802800c8e017007802000e80680291c02e00f004001d00a003220050018008002200c00476833418a0b0050024411d0007e83d01e20eb05dc001f20f607a03241710007e83d01b80cd056db828013a09904b0222e014009d04c8258111c20be04f826812c08ef406e03601aa0c404a6e02f014009d04d02537017809d04d0250119b80a004e826812808cce057024011e08a0437f030017e0b6057027b0017e0ba05b02b813dfc0c005f82e816c0ae8003841bc0dc068028230058010006402c008dc05e028013a0940465e028013a09a04a0233f81de0ea073033815dfc0f007783a81cc0ae8003f41e80ec06e02f3f81800bf05d02b813d9c0ae04f023c114086ae04f024011e08a0437802c415c0ac0540243a01700a90530290111d00b805802a414c088f607703a01ce0c60537a03b01d00e50620293c01800b105602a0121e00c005882b81580a8f006002c415c0ac0486002c415c0ac05402428c06602b01380900478003e41ec0f407402e2000f907b03a01b00b8ff07d03d81dc0de05f4001fe0fa07b03b817d0007e83e81e80ec05e4001fa0fa07a0370179f00d906b0350190098f807003641ac0d40647003641ac0d40640262e014009904b02501112803400c00520260045e010007903b01a00b1c00dd06d035019809cfc07003741b40d40666f02f813e09a04b023b401600910470230111dc0be05802bc1540a68003c41dc0ec07402c2000f107703b01d00d0,0x12e81291123a11e3118c113510df108810310fda0f830f2d0ee30e990e4f0e060dbd0d740d2b0ce20c990c500c070bbe0b750b2c0ae20a980a4f0a0609bd0974092a08e10898084f080607bd0774072b06e206990650060705be0574052a04e00497044d040303b90370032702de0295024b020101b8016f012600dd0094004a0000))) else (if page < 23 then (if page < 22 then (0x3f41f20e806c0307f41aa0a004e826bf81ee0e606b02dad815c0a8053821b9816c0ae054029f9816c0a8053821ba815c0ac055822ba81740ae055822b9816c0ae053821b901580a80528213e01ee0e606b02db6817409c04d822bf81f60ea06d02ebf01f00f50720352000ff07e83d01b80bb8003f81e80dc05e02080f80780380180082e810007a02080f8076030010006802b0007e83d01b80cd05e02e01500938f01fc09e03e010007c034011f306e02f014009d04d024410d6004001c40c205e026808003b0007f83e41e80e005b82601277e03f81d80dc05b02780f80772c02080b405402400e8046f008003c81d80e206501c4700fa061022808003a0058c00dc04001900a004400f7c04001f40e805b01d80765c06e01f00c005e026005c001fa0f107703a019e0cd8e017007802000e8050017f20f107083241700b0049c001da0e106c033418a0a08e01f40c202000e8050019fe0cf05f027c1340960475780fc05f02d015809c01e87013805c01e007802800d4803401600a00490230022f008003c81d80e805801c5f810007f03d01d80dc05ebf02000fe07a03b01b807d7c04001f40f407402e00f25c06e01f00c005e02600743009802c00e0034014004b002000c205e02c01400416004001840bc05c02c0142c008003081780b805801058010006102e01600a00209401a007003001480900112801c00c00520260120022f008003c81d00d005801c5e010007903b01d00d0038a601b00b805002681100191002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c01f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0075c00e206e03601a00a0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b80dc03e01800bc05400e,0x14ea14ae1472143613fa13be13821346130a12ce12921256121a11de11a2115810ce10510fe00f7c0f190eb50e510ded0d960d3f0ce80c910c3a0be30b8c0b350adf0a880a3109db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x9701fc0d603e01800bc05400efe04f024c08201ed5e09303f81840be054e2827812606500f7c83d01780ad054824e6c0b603b00f8070037019001ed38320126048b4e0f004981c3241820a004c824e000f1076034019e0b0057d7e06c03141700a004c825001755023c03e01b807c03401900880123c03e01b807c034019008803aec13e09d04882178a0cd042cb009a03c01780b4054029c505c0280132096042f10182041bc02000f2074038812403328038819c06e0300148092000f907a039c17c0b7049f141820b705902bc14c096be02000fa06c03081540791803c818408201d00c8023e81e40c204902280740331802c00dc04001f00c8022f808003e81b00b604d01dc700b803c00f807403200ca0030010004101d80dc0617c04001f40e807103580ee5803c01800b4054011002cbc09402a00d003801800b97811804c016007002000f29022009002800c00400165e07602f01600ae04600b46408c02600b00380100078c8110048014006002000b4103a01700b005502200523805c01d808003e01d00a5f80fe07d038813c07601fbf01fc0fa07602f01040770007c83d01b00c9054fc83c41dc0ec06082a7f41f20f607883a0171f20e106f03701a00a08c016003e019008801e000f10770324152091c806282a01200890437402e01600a9052021ef807f03e81e40b803bd805e82dc14009f04cc001e20ee06682b41236e0b00548290132087ee05f02bc1540a90475d828013a094048822e000ff07e83d019a0bb8c016008201d00c8023fc1fa0ee06f03041778209f04c8258128088bd01f80f807b035016a5803b01780b405200cc10568274126091ec05d82bc15a0a9f107382dc15a0a9,0x136c130812cc1280124311fa11961164113210f6109f10390fc60f620f260f030eac0e630e400de90d920d3b0ce40c8d0c360be10b8a0b330adc0a850a2e09d70980092908d2087b082407cd0776071f06c80671062705de0595054c050204b8046f042603dc03930349030002b7026e022401da0191014800fe00b40078003c0000)) else (if page < 24 then (0x3c41ca0bb05782b6aa044009e04d02280c00400110030012c008003e81840b004d01000475783681ac0d403f81840be054eac7032aa04b80dc06401f00c005e02d0070012aa00bc02200f0026af07001800b405602a6d83341760a004e8267e41e40da06c8264125760a004e825011808bcd05d828013e09d04a7883ac1b80cf0668232f816e09f04e826813208eed4703a003000fe04101e00e00600208f017809e03e010007c02c011a082000c205e02a80f00700320120083e41e20ee06802dc15e0a98003081780b8050018008002200e0067f83e41e20ee06803241611e02d813c07c03b010007c01d1002780c004001100600238811d05401a00600290100064011e00c004001d00d005002200e00600236016e09f04e82665007103280e006002900447007802000e8068028011005eae0e281977603681ac0d4d5e0e006a017c0a804f00fe3605b02b806c02eba60ac0165d305400a2fd82b805d97c190048d120ce02768906601335703300997e015802cbf00a80146ae067013b6103500a9b6c1c0060db60da02d63405b00db1a02b805da18190048afe09c04c00700317e81580a801600a36c83801b406002d6b0067033009c04ce204a023005801800a40400190044e80d605b01f00f007600bee06f036419e0ca064823809d1802c00a403e01900b0047f01e00ea07202f01600ad0550293880d906a8304149ac019c0ae02700bb8419a0c104e824efc08003f81d80bc04f01b80bfd81700ae053024c06c02ee820fe04981fb8a13a03d00f807803b01b806b578380126060,0x11fa11be113e10da10740fda0f9b0f4f0f060ebd0e740e2b0de20d8c0d740d100cac0c2e0bd80b5b0b050aa10a4a09d9095e092208cb08670842081007b707780753072e070906e406bf069a06750650062b060605e105bc05970572054d052804e904aa046b042c03bb0364030102aa023a01fd01be0182011e00c8009600320000) else (0x3880fd07c83c81e2092e203fc1fa0f9070027b7017809d04d0250123e60e0057027808202e010f9838015c09c02080b8043c00ac04f026008202c010807a5c07103580f8076030017809b5881a80cc0649701c40dc03e01b80bc05200eeae6b1d62023eac70303e81c40da066e203fc1f20f2078824b880fe07c83c80fa020a0038018008003201600a004401c008e203f01e00b805782b41537c04001f40d805502680f3880af05502a4124091e201fc0fa020f907903681a80b70500264128092eac7030be01fc0fa07103780eeaa009c01a00a004ec02dc140099048821f1a02b815803b015d7e04800437817c0bb04f8274132096c680c105880b80590007f03d01c40ce03e01b80c0052008d620e00305540148044014009d5e0e003f817c0a804fcd05e02c015a0aa05275638181fc0e206f032554088013c092030010007402355003201100500276c19a0bb04e8250119f20e7067832416e0afe046af049eb032e8714098048d5c1c50260122fc0fe04001fc0fa06e03001680a804e01f00ec06e01e0094001f20e506c0324171f20f205d82dc13e09d04c824aaa04400a004d01800800320110074b00d804d01e00c005a024008dc010007f03881ac09a030008ca0070030014808c01155022004f02680c0040019008d54026804401a006b002000fe06102b8140040019e7c6edec05d82c015a0aa054dd82b414009f04e8216fc08003f81b80d605e01d80dfab1c0c2fc0fe04001fc0fa06402f013c07c03beac7032aa04b80dc06401f00c005e0290070013ab1c0caa812e05701b80c803e01d80c005e00e002554088014009a02f01480800230007083601a00cf04f8276aa012402200a004d54027804401e0048e018409a03c010007402800c8003081780a004d01e008003a014006554088014009e045018008002200c,0x14f214a8145e141513bf1369130612a21270120c11f411dc1190114610fc108010290fd20f880f580ee80e820e430dfa0dbb0d960d400d010c840c5f0c200bd40b8b0b3f0ad90a9a0a510a0809e309a4097208b3086908060793072f06cb0681061b05dc05780560051704ce046a03d00336028f022901d20193015400f000730000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x1d00dda14105b82000fe06401d80dc06002f0156002000fe076037017808203e01e00e00617403e01d80c005a02a012008003a01a00655408802100a004f02280c00400110044001fc0e206702f014007c030017803ad80bc05801f00dc04c02000f806401dc00c0052026012008002200e00600225011805b81a006e03001480800320088003e81d00d805c02080dc05e019008c001e40e806803081780b005001c0082f012804001e40ec06801800a401100071032814009a03801800a404da007803801800b405402901300320008203e01c00b403a01a00a0046e810007a02080ec06e030015008388124070029012008002200cf206f83501700a004d82641296004001fc0c2058024807c0232e01f00ec06002f01300440177e03f81e40e206e02f00f806f1c02d813404001d00d00500236004001f40c205e02c008003b2e037010407c02f015004401d1e02f00f807602000f807401dc407002000e206001800bc03f2e03881ac07c03b01800bc01dc80d4066016809402400a0034001840b004d01e00740280118f017807602000f805801d0007083781b00cd0628282f008003e81e40ce037014ca007003001480980220059600ec06002d01200440172c03881ac0760300168093fc1f20f6077038419e0bebc02000fe07903a01a006f4003e81c408203e01c0080023fc0ad049810407e01fafe09c0498073fc1f20be05c026012604101ce3407f83e417c0b804980da000e106082f81700ad048dc010007103701b0092045018460220049022810406002d0100074032011fe057024c08203f00fc001820be05c02c013a0918003841820be05c02c013be007d03881a00a004101800b4052008e106682c014009104702231a03d817c0b8059025806df20f106482b4152091dc05e028013a09904658010006102f0160092020008ee02800f806002f013008002200e0045c00e206e03601a009e0490187101fa0db05f02a813f41034819407803801900523006102a80e004001900446007002000c8058022005e203e41237e04001fc0e206702f00f806fb00b804e8264122088d620f00384a0070030014809801a005,0x188517eb176116d7165715da155d14e2146413e7136a12f91289121a11aa113a10d8107510110fad0f490ee50e810e1d0db90d550cf10c8f0c2c0bd50b7e0b270ad00a790a2209cc0975091108c80896083307da0783071f0694064b05f4059d052004ca0471042803df037b02ff029b025101fa01a3014c012900c5007c00570000) else (0x18004101f00c003a01900b0023b01b80bb05802b413a08c01dca00e204901c00a40480119b02d808203b01b809802d2801b80c005202400c801e5806c01800b404801d008dc0100071032813405201194012406e03001780a40491c02e00ec04001f00e8032fc07f03e81b80bc04101dc7007602000e805002200b8e00ec04001d00c80440171c03e813404001d00a0046e007d03881b80d005001871426c07602080ec06e0168e013407602000e80640177c03f81f40c205501e00eef007f03e81e40b003801bc400a002d010004401c008bc01e40e807103081240711c02e010407601f00e80663c05e02080dc03e0190074780fe04f017808003e01ae202f815a09f04e8247f419a0a004e8268123c405f02bc13e09d048f883341760ad0520247880f205782b4124091e203c81a809f04e82475783800fe05f02a007eec1600ad0520274117c407903841a809d04cf101e20ee05782b414dc407903c415e0ad0465a607c832412604101cdf00fe07d0308154077760a004f82741180859401a006e02f01680a6f808003e81e80aa01d8c016006e01f00e80663807d02a808003a01ac9062830413a09904b4a006e02f01680a40116e0a905002741320878e017008201d00d0066f605400e006002a004cd05d827c13a099e7e0fe07801f80e174813809000e00432416e09f04e8266e9027812001e0085d204c0240030010ba409e04c00780315541c00980300062e9027813801e00e5d204e0260038018b4e0a804f00a003dabc12605a02b0152000fd072833413b01078830412607cd5e0f004981c3c81740b6059f03011f56381955025c071037019007c03b01800bc01c004,0x131512b2124f11f811a1114a10f3109c10450fee0f970f400ee90e920e3b0de40d8d0d360cdf0c880c310bda0b830b2c0ae20a990a4f0a0609bc0972092608dd0893084907ff07b30769072006d6068c064205f805af0565051c04d20488044c040d03ce03920353031402d502960257021801d9019a015d012000ee00bf00a70000)) else (if page < 28 then (0x75638185c010007d03881b80a0030014e3405b02b8150027f707382f81600af0476c835c17c0a004f823a000c105f02e015a0a0048c400e204901800800320110076af07f01c40de064017c001820be05c02b41520a0ee075830417c0af056823bf81e40ce04981c40de0640275f010007d03a01c40b804d020c001fe0fc07083681b00d40678330193c505f02e016e0ae054024f7683f8126071037819005fc409a03c01680a4040019008c001fe0f907383601920b8eac7032aa04b80dc06401f00c005e0290088012000f907a03c01b00c806282e01515009804001a00b004902080f80780300148080033c0c1d40e607201a80cc064eac70307303900cc06490037014007c03b01780b404001d008803ba01b00d006501e00e006402000c805800bc0c2fc17c07901fc0fa07102f00f8077e00ec07002d00f80740320160088023c81dc0d406783341920af04f824809d3609402d80ec03e01b80c0052026004504100071037012408a030010004401d80090028010407c03c014806402200caa81100420140092030010007402200e8003c81a00c205e02800e00400190044800e005a029013008003a0110070022f012804001e40ec07101c00c0052026ae05401fc0f207101f00dc05e0290074a023009801800a404c02000c805802355023803b0100074034019008801af812c04001f40c204d01800b4023c40bf04b810007f03380f806002faa812e01f00dc05e02a0148044009ee0e006a02f814009f04b024811dc40bc02a00f207102c010407c0298003c81840bc05002480a4040019b704001fc0d604101d80dc06002fbc05801f00dc05201f00c804401d8007903881b80a004101f00f00532903580f807803001780b404c024a804001e40920300148090040019a082600d005801800a40400190045fc10007903b01c4070030014809af016007c02000f806402c00e0045b817808203701800bc04001f00740010407603801780b404802000665c07c82f812c04101f80a003f550250030014809803200a0035540e2047807c01f00c8044013c4079033415e0a004f8274125c405802bc14c09f049021810955023005801b808003200a00471010007903a019c07c02900b4001e40e204901800a4040019f206a033c17c0a004f826811dfc0fa07902f012408203b01bd400c0052026010006402c005e205f40d00300148080032008,0x1b2b1aab1a6c1a2319da1983191f18d3187c182617c3175f16e1168a163115cf157814de146d13c913701324129a1211119111161099101b0f9d0f200ea00e230da60d280cab0c2d0bba0b490ad80a6509f50984091408a4083507c5075406e4067306020593052304b3044d03e70381031d02b9025301ef018c012900c700640000) else (0x18d01fe0f906082e0126036d5e17f04982000fe06102f01500a003e010007c01dabc12608003f81dc0dc06102f01600a805001f008003e00e8083d41c00bc0500274127820bc056028013a09304863405f02bc15209301b6b032e87140ab74017409302080ec06e02f014807c03a00ed5e57e0e2847812605e01f00dc04001f00e803a2005002080c0052019008803280080030810407c03801800778a0c0028803e000f907b03c81bc0da06a02e016e0ae0540264124036d6214104001f40f205c02c01040711802c00e004001900a001ee416e09e0140078031d041f00f204f01e003df00ec06e03001780b405200e0046002000d004101f00ec06e02f01480232018209f048823c0980418083e419c0c104f824c122041f807003141820a004c824f341820ba05702b41520910457f83f41820be05c02c0141f00e006082f81700b0050024c102041ff06082f81700b0050027012604101ef141c20c105d82e01600a004f824f341820a004e824f8809f048823c108041d6212e03d81dc0dc06401f00c005e00e9f048823c0cbc406002000f206502080c00536e0a004f8264122085b7050027c132088042f0307801c80e155017609d04d026412200a0027101f40bc05782b4135c407d02f015e09a045eb83241700b70500264129ab838a005e203c81c20dd04e82678183c81e00e4038019358197438a0d58003e41e80e706382e230058024810403a019008fc83241820a905202472f8314098048022fe03e41e00c102080c0041c08d86093030817c03f9c0c50498138098048022eaf04981cc0c97401f80e0060824c038010d5e093030817c0a801fff07c838018209303000daaa013c05e00f00276030415a0aa054ec832418a0b0050024411d6104001f40e8061026811407802000e80525006f03380e00600290124b00d803c01800b405200c8003e41ec0c906282e01600a980034010407c03c01800a404c0200045fc10007103701840bc04902280c0041f80f907903c01c80cd06082bc15a0a9,0x170916b01609154814f1149b144f141d139012f61292122e11fe114c10d9108210390fed0f7f0f020eac0e480df20d8f0d390cbc0c3f0bce0b920b480ac80a990a3509ec09a30971090b08c10877082107fc07b20766073406ea0693064a060b05b50569051304e10488043c03e603a7036b0315028a023301dc017800fb007d0000))) else (if page < 31 then (if page < 30 then (0x1ac0cba1c5002fe038013c093040810403dac0cba1c5042de028013a09a04a02000c205e02800c00400110075d007f83c81be0d4049007b1b17e416c0ae02080fee816c0ae02080ff1b02d815c04101f807ef808003e81e80f204d02280f31b02d815c04101f80efc419a0bf04981040637804001f40f206802c00e2fc15e09302080c7c41d80e8068033c1600afbf05c024c082031e2834019a0b005682a012609104768832418a0b805802a4149e00930480104062029c680ae05601040633605b01fc0f203e01d80e006e026ac0498240082031014e483141700b00548298149e00e4067833015e0ac054824c082031f0057024c082031014f802b012609002080c6000f106783141820bc05c02c0127d00b805802b4152088f005b024c12004101b00c7c013009304801040620188003c41dc0d006483141780b8058024e000f107703441920b0056828013a093046c001e20ee06483141780b8058024c1237e0b70498104063c5068833c1260910387f03e01c80d006782c0126081020d6027012604101ef802b815809302080c7e41d20cc06282a4127e00ae04982400820318003f41f20e707203841ba0c505c024e000f907a03c01c00c806282e0150098049dd024c07597438a16004982000c205e028008003a011b002000f206102f0124082011fd07c82b4152093fe07003381820a004f824c1210006102f013407801d00c80473c17c0a004f824f3c1820af050027c1275f812601f008803c0095f8220093028011406002000f80440195f812602f00f803c009820a904c824c1238d038a0f106082c4126041010007f5795f812605400f80740360170024001f20f107703901a00c5058024ff41f20f1072034018a0c105d02c0127fa0f907883901a20c5060824efc04001e20ee072038418a0c10498104063abc12607f02f815003fd58e066b032e87142e008003881900a004f01800a7141700a805002641260908801c40a002900f806402200e8003c41c80cf062830415a093,0x16dd16ab16551623157f152614da149e145213ee13a21359130212c61270123411c3116d112410e51074102b0fd50f580f0f0ec60e550e0c0db60d600ce20c570bd90b9d0b530ae30aa70a5e0a1509cc094e08c308a1081407b00774071106ae0672062905dd055d051104d5046203ef037e0301029e021101c5011e00c800640000) else (0x1c20c104981340831805b0270126058020808003e0190047c038418209303c01200314107f03e016c09804982000fe071037819007c03801b80c005201ff005b02b0130093048013407803601480838a0b604c024c12005e01f00ec03e01d0087f03c016c09c04c024c12008002f010407802000f807000900071026810407803801800a404001f00e806402200ef8078027813809804982400f004d02080e0061e009303c81a80d2064014ff03e016c09303b81a80c9fa0eb05f02f012603a9b02d80ec03e01d80e006e026b604f024c08203f01de7027813809302700ec037fe0fd05f02f012603afc07c03141780b8052024f841820be05882741300930480104043748130090020808403f0007e03e41c20c904e0260126041010fc03c01300930408104031f00f004e024c10204100e4001fa0fa07c83841920c506082e0127f80f0060824c102041f007283041260810240107f81f00b60498204082036fd078833c18a0b00498206f815c0a0049824011fe20c105f02c412608f020db020008203e01e00e006e032018009803e0199b03e019c0b604c024c0fe04e02080ec03f8d01820bf01b00ba7812602f008803c0095f812602f008803c0090007f83901c20d0067832418a0a0049823809d0007f03f41f20e106b03241700b6d5c1c502acd816c07601f00dc04c016fd07c83041700a4049f141fc0f806082f816e093ba00f8070031418209300c00435783f01e009303680b6000f9078833c18a0b0049e283041620a5049824758197438a065d6065d0e281c40a204ffe07e030417c09301d7e03801820bc04e824c123d58e066b032e87142e008003881b80a004f01800a6e803e41c00c506082a012609100e71419e0cd05802b4150093048823bab1c0cc680f907202a0126064017809f58197438a05102780464c0fe06f017eae0e2839743840018a0c105e02e0160093038013bf41f20cc049810407e01ffd04f0260126091030010404201eeac7030b8039010007903881b809a030008c400a003000e804401c008fa05f02f012603aeac703358197438a17007202000f2071037014006002f8003fc1fa0ee072037817c0b7049c600b00490148080032014,0x190d18d1185317fd1724169a160f155114a0140913b3135d131412b01267121111c8117210f510a9102b0fd50f7f0f010eb80e620e0c0db60d6d0d170c800bf50bb60b6d0b210a890a1809f3099c095308fc0896084a07f307aa0778072c06e3068d05e60573050204820436040703e20362030c029c020f01b8017c00c800570000)) else (if page < 32 then (0x8003e81e40ae0370100064029c4079038413e09de7e0f807903c00f0070dc05e027c13a09904644009e04d018008003a0110074001f20f40788324170099b804d01d80bc05a0290100074029fa0db050027c13a099dc04d02280f807603701780b4053fa0db05e028013e09d04a5c010007903881b80a0030014fe833414009d04a0247fc1fa0c105b82800817807c038010007c03201600a0038011780b803e01d808003e01d00a003afc02b0150041018c001840bc04d022810407c03001680a4041c80d406603141820a905302901237c0ae026010006402c00e004001ed415fc1b00c1050025803a015e106e02f013a09a04cd00180079030810407c03c0105000fe07102080f80780380100046000c205e02480e0032014008d8010006102e016009e02094012406e03001780b40539a0c506082741340998003e41e80c906282e014009904a58010006102f01700a0019c680ae0540104063ae0c905c028013e0990444001e20ee076032418a0b0b604001d008203c01d80e006e030014808003201600a7e03ec1d40bc05d028013a094f907883b01a00c906082c35707142500b602600c005e0290124a00f206701c00c005e02901263405b02b81580a803400ec070030017803b341760a004f827410b40060010407c03c01b80c0041c509b017c0ae04101d80df880bf057813eaa04440dc05e01f00c005e02000f806401c004e204001820a08c01840920290100074033c507f03e01900c105f024c090036ed60ec06e03040f8078d6065d0e283301914009b030016c04101b80c005e029010005ae902601200610208087fc1d60be057824c0750006102f014009a02d00e80672012609002e016007602900f8074033f80f9078038418209e04e024c0820308003e41e80e006402e01620a90528280127c507e83e419a0c105f82c015a093048c001f20f607a03801900b80548294140093e283f81e00c805b02b815809c04982400e003e018008003fc009e04e024c082021f005602a0126041018ff03f41f60ea07083341820b0057024c0830007903a01c409204101f00f006001f00cf0830416009302080f7841980c104981f009801c,0x18bc1859181c17d01787172316cc165d161415a5154f14eb14a2145913dd136e132f12a5123511c61160111710b310420fdf0f880f310ee80e770e200de10d8b0d340c830c200bca0b570af30a660a1d09b90962093208980868081107a007540715068a063e05f5059205150498040d038f0304024501fc01b30129009f00560000) else (if page < 33 then (0x19701740ae056027813809003d0104076030ba009c04c024c082021e203c815a0a90520248122086042dd006e030411801c00c7903b81c80de06a034019e0c9049023809de40de06a033c17c0bb050027c12408e0427f83e41e40e406f03501820be05b824806de40d406782f816e0a004f82481090007f83e41e40e406f03581a80d006783341900be043013bf41e40ed07302b7fc1f20f207203781a80c105f02bc12555415809e016007aaa83c01980700265d00480042e8030414209200f0072aa838013c06000f5d004c0062aa82b813002e00c55507002b01240600166b0067027812407f030817fe41e40cf05f02ec1700a004f826412c092aaa0fe06601f809974013c01eba009c00e57827c12408f0427703781b80d0067833417c0bb04f827412404efe07e03e4180011ba011e04f015c09e03e011008003200e8003c81e20e806a033c18a0b00427903781b60cd04f8274132092047021003d0007903c41d80e406803341820ad04600b3fc1e40ef07202bfc81e20ef07202be7c1240910478213b01760b00568248118086eac72d07b03c81dc0ea074039018c0a6f206a033c17c0a004f8274124084f206a033c1820be04f8274124084cf04f824811e084ee07683981c80be05802bc14c0860427903c41da0b805682a414d0007f83901a80cf05f02dc125a00cd0580280132092048823b241520920450227c81da0e606682b7c81e20ef072033f3c1240910478212e8169c045748b52022ff07903c41de0e4ff07903bc1c80cff2077839019e0afcf057824811e0848003e41e20e806c03401700b0bb04f826c10c084920450218109e40ea0730392e90440138098028010406001100700237817c0bb05b828013e08e0426c030414009904b0252fd02b012004101880be000f907a03c41b00b8054c001fc0fd07a037c1b80c105d5d004e0260042011,0x155514c8147c140b13bf133512ab122111b110f210b610390ffa0fbb0f960f4a0f0b0ee60ea70e5b0e020d780d390d140cef0cb30c1c0be00b600aef0a6509da099e0962092608d0085007e00770073406b7066105fd059a055e052204e604aa04850460042403e803ac0370030c02d002a1027201f2018f014600fa00a3003f0000) else (0x38a0cf06002fc13a092048823010007f03081700b0055022810407c020e2833c1800bf04e824411a06102a8106800cc06002fc1580930400130082020e2833c1800bf04e82440c20550208087c81b40d4067828013e09d04c824811c08604268033c18a0b0050024812208ccf06002fc15a06102a8107880f305202741200180085d00e2030017e0bc0308154083a80bc05b829013a0990490244118088c005f81f80c2055020e8833c1220700260123ab1c0cc6c12807c83c41d20c505b02b80c803801800a4049d58e0655409701b80c804101f00bc05200e00276839f9abc0e555038814101f00f006002f010007c0094103a015407803801900a400b780bb05b827413409904902470017e06102a8104023fc0fd07d03e01e80e0066830017809d9d02e807c03c01d80c801a00bed617807f03e00c205802a810406f6e05e02080dc05e02000f8046f008003f81e40c205501c00df880fe07c83c81e20c004900470017e0710308154083fc0f907a8300023d58e0655406002000dc06402080f807603801800bc01c004e202fc17b800bb05b82000fe06e02f010407c03b01b80c005fc40a0030010007f0208082c008003081780aa05001071017e09fe203fc17fe40c205e02c014008203e01e00c004174813c09c0308104043d58e0617c04001f40f407403881980790007f83f41e40ee07203781a80be04975638181bc0c804f017f030e285e01fe0f206783341820be05b82480e404900cf6b32f18d42800ee06f03000f204101e00e006002000ff5635783c00fe06f032013f8185e01f80f807801c8092019e2050008203e01e00e005e020008dd205b827012e01e00e0062ec16e09d04c82481220848003fc1fa0fb07c83c81de0e405c4001f20f106c03341700b00548246000ff07c83c81dc0e406f035017c092ba00c105002501100790308166e80260124037011005c014004,0x159e14b8143a13bc133e12a7124411ee1197113110b4106b10220f610ec70e950e150db10d4e0d050c880c240bb10b4e0aea0a860a3d0a010940091d0879082207cb07a80785070906bd063d05bf057304bf040b03b2034c02db0282022c01bb014a00cc00660000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2163 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8994 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000008001800000002006100180000002112000224000000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8995 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8995 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8995 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8995 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8995 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8995 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8995 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8995 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8995 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8995 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8995 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8995 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8995 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8995 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8995 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8995 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8995 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8995 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8995 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8995 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8995 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8995 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8995 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8995 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8995 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8995 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8995 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8995 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8995 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8995 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8995 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8995 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8995 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 51, refAt (2112+i.val)<8995 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2163) : refAt i<8995 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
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
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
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
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8995, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2163) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8995, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2163
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f8124805fe154a017f80bf80d0e1cd20343854980d0e17ee0343843b80d0e0716034381c280d0e126e0343843780d0e182a03438108831c204f710c1013dc01f404f70075013dc09d404f70083013dc12cc04f710d1013dc097404f70827013dc20ac04f708d9013dc260c04f70279013dc20c404f70833013dc20d404f70837013dc429404f710ad013dc0d0c04f7033b013dc19ac04f70357013dc2d1c04f70519013dc089c04f7023b013dc1bf404f710b7013dc34e404f7093b013dc296c04f7052b013dc14b404f7041905f7409e609ea0279827b809e6028e027980a68388a04eb0d1f013ac147404eb081b013ac429404eb081f013ac13d404eb04f7013ac208c04eb0147013ac05341c45012d886c804b621a2012d812e804b62166012d8263804b60d22012d81ac804b60bbe012d827a804b609ee012d841c804b60d2e012d8349804b6028e012d80a6804b61c46012d80a8804b6038e012d8867804b61046012d840f804b61036012d8096809d60282027580ee809d60492027587e7809d6154a02758259809d601060275803e809d6213e027580bf809d61cd202758828809d61a2202758145809d6152202758549809d610320275843a809d6103a02758410809d61ce6027584c1809d618d602758641809d6203e02758431809d604ea02798722809e610ee02798193809e620560279853a817b204eb00c5013ac237c04eb02750439404b621b2012d81ac804b60bbe012d827a804b609ee012d80a3804b6029a012d8711804b61046012d840f804b61036012d8859804b6219e012d834c804b60d26012d834b804b61072012d8868804b604ba012d8263804b604f2012d8096809ee1032027b843a809ee10f2027b8340809ee0cd6027b8445809ee025e027b8259809ee0106027b803e809ee213e027b8260809ee018a027b8688809ee0516027b8439809ee04ea09ec8096c0974025b10510096c1a0c025b007d0096c3f3c025b088b0096c1f5c025b012d013dc076c04f70879013dc130404f70675013dc19cc04f70a6f013dc2ec404f70bb3013dc417c04f7049f013dc09d404f700bd013dc281c04f7028d05e1409e621660279886c809e606b2027982ef809e609ea0279827b809e6029a027980a3809e6219e0279834c809e60d260279834b809e6107202798868809e604ba02798263809e604f2027b8828809ee0d06027b803e809ee1f9e027b83eb809ee025a027b80ed809ee0982027b875f809ee0cea027b8537809ee20be027b824f809ee21b6027b813d810fe140e043f8811810fe051a043f84ca810fe16c6043f8304810fe017a0618813cc09e4087f10d9021fc0d64087f05df021fc13d4087f04f7021fc051c087f014d021fc388c087f0823021fc207c087f081b021fc42cc087f10cf021fc4344087f025d021fc131c087f0819021fc21d4087f081d021fc1a04087f0821021fc39cc087f0c83021fc0b9c087f07d7021fc04bc087f04b3021fc020c087f007d021fc427c087f0673021fc3444087f028b021fc21cc087f0275021fc0cd413d902e7840c80b9e103e02e7805e80b9e018a02e7843b80b9e10e602e7822982f7204f310d9013cc0d6404f305df013cc13d404f304f7013cc051c04f3014d013cc388c04f30823013cc207c04f3081b013cc42cc04f310cf013cc1a6404f30693013cc1a5c04f30839013cc434404f3025d013cc131c04f304d9013cc179c04f3038b013cc0a3404f302e7013cc427c04f30fcf013cc1f5c04f301db013cc130404f30891013cc127c04f30657013cc414404f30875013cc1a0404f300c5013cc04b404f30fd5013cc21cc04f304c5013cc17c404f305ef013cc09e4087f043f051a4195e0d060a6e82f3c43440bcf025d02f3c131c0bcf05e7032bc41440caf0683032bc01f40caf07d7032bc3f540caf0edb032bc21140caf0821032bc2f940caf090307394179e09ea05e7827b8179e028e05e780a68179e1c4605e784118179e103e05e7840c8179e10ea05e7840e8179e10ee05e783408179e104205e7805e8179e1ce605e780978179e120605e7833b8179e108a0be482efc43440bbf025d02efc20c40bbf083302efc20d40bbf083702efc42940bbf10ad02efc32240bbf037f02efc43540bbf05df02f3c42a40bcf0b4702f3c01f40bcf007502f3c17940bcf00bd02f34177e103205df840e8177e104205df84128177e105205df844f8177e0cb205df833d8177e0cd605df812e8177e0d1e05df81138177e216e05df84228177e17ca05df84818177e117605df84158177e108605df84138177e104605df840f8177e10ee05df840d8177e10ea05df804f8177e213e05df805e8177e19fe05df83688177e0cae05df843d8177e17be05df83258177e03920d1281acc436406b310d101acc097406b304f101acc1a3c06b304d901acc3bac06b3083101acc20cc06b3083501acc20dc06b310a501acc25bc06b310ad01acc322406b3066b01acc0d5c06b3035902efc0dfc0bbf10d502efc430c0bbf081902efc20740bbf082102efc20940bbf082902efc227c0bbf0c1b02efc43240bbf05df0423c089c108f023b0423c2504108f10b70423c34e4108f0847063ac42fc18eb041f063ac1c7418f505df841a8177e106205df812e8177e09b205df88548177e168e05df80418177e00ea05df863a8177e017a05de84a0c20641283081d04a0c20841283082504a0c20a41283089f04a0c19ec1283066b04a0c09741283068f04a0c04fc1283022704a0c42dc1283084504a0c2f941283090304a0c22ec1283082b04a0c21641283084304a0c209c1283082304a0c207c1283087704a0c21d41283009f04a0c02f412830cff04a0c195c12810eeb886c83bae21a20eeb812e83bae21660eeb826383bae09ea0eeb827b83bae10720eeb879b83bae0d2e0eeb834983bae029a0eeb886f83bae1f9e0eeb80ee83bae0fae0eeb887183bae1a0e0eeb87758438221c710e30872c434421cb025d0872c437c21cb04c70872c13d421cb06970872c1a4c21c9) (ReplayFast.packedGroup 4 0x11f80a98047e023e0151886080546025a0151803e8054600ea0151813a805460966015188328054610320151840e805461042015184128054621b2015188688054604ba0151826380546099e015188528054609ea0151827b805461072015187398054611b60151813c8054602a2017f8481805fe1306017f8636805fe1046017f85f2805fe103e017f840d805fe10ea017f8803805fe1f3a017f8062805fe10ee017f8439805fe051e017f81c2805fe0e5a017f8437805fe02fe027b8416809ee1fe2027b83a7809ee053e027b85af809ee1022027b81368437202ff01c700bfc13c402ff0c1300bfc09441abd015388608054e025a0153803e8054e00ea0153813a8054e0966015388328054e10320153840e8054e1042015384128054e21b2015388688054e04ba015382638054e0d22015382678054e04f6015384118054e103e0153840d8054e1f3a0153868d8054e214a0153827a8054e09ee015387398054e11b60153834b8054e0d26015380a9805fe02a2017f8481805fe1306017f8635805fe17ca017f880f805fe102e017f842b805fe0686017f843a805fe0d02017f80bf804ba068707bf01a1c4294068704f701a1c1bf4068704c501a1c19dc0687066b01a1c21140687093701a1c3164068702ad01a1c0ad406870b5f01a1c40cc1399017f8636805fe1206017f8852805fe1072017f80e3805fe1046017f8832805fe1032017f840e805fe098e017f80a0805fe03ba))
def a0 : List (Nat × Nat) := [(143,0x67830017e09f0308154082021), (150,0x33c1800bf04881840aa041), (169,0x67830017e06102a8104060021), (316,0x197c38a055), (371,0xc6c5d107c83c41a00cf05b810406202d), (417,0xed60f206a033c17e0a004f82741320920480104072010), (811,0x4700b8041010007402800c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4830143c11fc050f0c830143c1c7c050f01e70143c1c14177d027b8415809ee11b2027b826b809ee100a027b8552809ee03160bb8813ac422c04eb0725013ac0a9404eb02710530405fe104e017f8415805fe11b2017f828e805fe0a32017f815c805fe0dfa017f8392805fe0e9e017f866f805fe1c66017f84e9805fe1776017f8241805fe03ca0c8280a9c20dc02a7083300a9c322402a7051d00a9c146402a702b900a9c1bf418b1012d840f804b61046012d8413804b61056012d8481804b617ca012d84bd804b611b2012d8042804b600ea012d8043804b600fa012d8041804b60966012d841a804b60cf6012d8418804b60cd6012d84b7804b6120e012d841b804b61066012d8014804b6099e012d80968054e105e015380a9805fe025e017f809f805fe0282017f8113805fe0476017f80bf809d6105a02758367809d60372027580e3809d61cbe02758644809d618ce0275828e809d60a3202758641809d60dfa027586f5809d618b2027585f88149a038f01b900e3c06941cc9017f840f805fe1046017f8413805fe1056017f8481805fe17ca017f8496805fe106e017f8419805fe1062017f826c805fe18fa017f8239805fe108a017f81b3805fe034a017f8366805fe1536017f8559805fe041e017f825d805fe09d6017f8069805fe02fe01c786418071e090601c7850f8071e09c601c782288071e0f7a0bbc80bfc137402ff081f00bfc208c02ff082700bfc20ac02ff0c6d00bfc240c02ff083700bfc20d402ff083300bfc356402ff01e300bfc079c02ff0bbb00bfc22ac02ff0bbf00bfc398402ff0c7300bfc2ef402ff02db00bfc0bcc02ff0e3500bfc2f0402ff102900bfc32f402ff04b5051b4054e103e015384118054e104e015384158054e106e015384198054e0056015386418054e0186015380648054e019a015385de8054e1782015385df8054e1cc20153871b8054e08e60c608096c207c025b08230096c209c025b082b0096c2364025b00850096c01d4025b00870096c01f4025b00830096c12cc025b08310096c19ac025b096f0096c24b4025b08370096c20d4025b08330096c04b402a704e500a9c054c02ff0b4700bfc030c02ff00c900bfc033402ff0bbd00bfc2f0402ff0bbf00bfc398402ff0d4900bfc2c0c02ff0e3700bfc1c0c02ff0c6100bfc147402ff051900bfc11ec02ff06fd038f4054e1206015385f28054e12f60153846c8054e106a015384198054e1062015382678054e044e0153811d8054e216e0153869c8054e1cbe015384168054e19120153828e8054e0a320153837e8054e18b20153820c8296a025b081f0096c208c025b08270096c20ac025b00850096c01d4025b00870096c01f4025b00830096c20d4025b067b0096c20c4025b066b0096c25bc025b09070096c00a4025b0c830096c00ac025b012f0096c089c025b023b0096c42dc025b0d3900a8400ae103e002b8411800ae104e002b8415800ae11b2002b84b7800ae106e002b8419800ae0982002b8015804b61782012d805e804b6018a012d85de804b6177e012d8730804b6129e012d816d804b6207e012d8406804b6140a012d8379804b605f6012d8807804b60866012d8488804b6146a012d8382804b60dca10108015c13040057081f0015c208c005708270015c20ac005708d90015c25bc005708370015c20cc0057002b0096c0304025b0bbd0096c3524025b0d3d0096c2ffc025b103f0096c34fc025b051d0096c0a1c025b02810096c0b8c2021002b85df800ae1cc2002b8381800ae1602002b849f800ae201e002b821c800ae0892002b8765800ae163e002b84d8800ae2076002b836f800ae05ee10108014c131c005310b30014c4304005310d10014c0974005300290015c20f4005708dd0015c20c4005708330015c20d4005708370015c42940057096f0015c42b40057033b0015c0d04005708ef0015c0d5c005703550015c00ac025b011f0096c206c025b081f0096c2ef4025b08230096c209c025b082b0096c2ee4025b0c830096c071c025b01f90096c42ac025b04c10096c02f4025b00c10096c2f04025b0bbf0096c40bc1831011f803a8047e0106011f884f8047e1a36011f88618345a005700290015c20f4005710ad0015c4354005708190015c2074005708210015c2094005708350015c20dc005703550015c20c4005706590015c19ec005708330015c23bc0057066b0015c25bc005710a50015c43440057025d0015c42cc005704c70015c316c005710a90015c0774005702270015c42dc005701510015c20ac005710590015c2194005708270015c429c00570bdf0015c208c0057018b0015c12d40057081f0015c21dc005708590015c07e4005710ab0015c1304005700bd0015c310410e900298868800a604ba00298860800a6216600298263800a621b200298096800a620ca0029840c800a6103a00298410800a6023e00298014800ae09ea002b827b800ae1072002b8739800ae04f2002b834b800ae0d26002b80a3800ae029a002b87e7800ae1206002b8641800ae1046002b80ee800ae17ca002b840f800ae0fae002b843a800ae0d02002b87ea800ae1116002b8422800ae126e002b8173800ae07f2002b81ff814ba0053011f0014c43040053012d0014c4194005308190014c4364005310d10014c0974005310b30014c131c005306910014c1a3c005308310014c20cc005308350014c20dc005310a50014c25bc00530c5b0014c42a40053066b0014c19ec005306590014c0dfc005301410014c089c005302490014c42dc005301510014c20ac005308270014c208c0053081f0014c21dc0053081b0014c21d4005310070014c36d400530dab0014c346c005301c90014c366c00530bdf0014c00ac0053002906654054611b201518481805461906015185f280546105a0151863f82112023f012d008fc4364023f10c1008fc01d4023f0153008fc047c02a30d1b00a8c148c02a3081b00a8c02f402a3081f00a8c149402a3082300a8c09e402a3083300a8c0dfc106d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1dd00dbc20dc036f035f00dbc20cc036f002900dbc0ae4036f02b700dbc1d3c036f028700dbc1c44036f0e6100dbc1c8c036f0fe900dbc36bc036f0bb700dbc320c036f01b7013dc120c04f7027b04e940a1e01060287841980a1e106e028784b780a1e09660287813a80a1e11ea0287804380a1e106a0287833d80a1e10620287833580a1e120e0287809780a1e044e028780ee80a1e10560287863680a1e12060287803a80a1e125a0287814380aae202202ab815580cee069e033b817280cee05be033b868780cee1b5e033b872080cee1906033b86eb80cee0906033b822380cee0f520a1c8143c20ac050f07010143c0a0c050f0fe90143c2924050f0bb70143c1354050f027b0143c274c050f) (ReplayFast.packedGroup 2 0x36f082b00dbc240c036f0be500dbc20c4036f066b00dbc021c036f083500dbc19ec036f090700dbc04bc036f04cf00dbc25bc036f04b300dbc020c036f007d00dbc01d4036f008500dbc2364036f015300dbc2114036f01c700dbc20b4036f06cd00dbc089c036f01a500dbc2acc036f04eb00dbc42ec036f020f00dbc2a6c036f))))
def a1 : List (Nat × Nat) := [(20,0xc005f81840aa041), (21,0x5fb2e987101e20be05e027808203100f0070030010), (143,0x17481780bb05b82781340920308104042010), (150,0x17ecba61c406002f013c09a0308154082021), (168,0xd621c404901f00f0070), (169,0xe203e41e40d4050027813609200f0070030010), (191,0x32f83fc1fa0fa07b035017c0bb05b828013c09b04902400f206900f0070030010), (219,0xd125d30e2030017809e04e826c12206102a8104060021), (227,0x6b10a082000fa0790308154082038), (314,0x6b82ec16e0a004e8264124091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb900bdc0a7402f7090300bdc2f9402f7090700bdc24b402f7083700bdc20d402f7083100bdc0afc02f707b500bdc273c02f704d700bdc201c02f7076500bdc413c02f7082f00bdc0d9c02f70bbd00bdc07e402f706f300bdc42ac02f7101100bdc130402f700bd00bdc030402f70bc100bdc2efc02f70703058b404be099e012f8014804be103e012f8411804be104e012f8415804be11b2012f8015804be025a012f8061804be1206012f85f2804be010a012f8043804be0106012f8259804be106a012f833d804be1062012f8335804be12de012f8483804be106e012f8419804be09b2012f8159804be02a6012f80bd804be0552012f8153804be068a012f83a7804be02fe012f8808804be0316012f8097806360476018d80c6806e6178201b980db806e6105a01b980e3806e61abe01b985a9806e6108a01b98417806e603e201b986338320a036f083700dbc0acc036f0c9100dbc1064036f06ef046a40636125a018d841b8063605ee018d81408063606ce018d83b0823520317096f00c5c40440317083700c5c130403170d8f00c5c2ef4031700bd00c5c030403170bc100c5c2efc0317070306a1405fe106e017f8159805fe103e017f8411805fe104e017f8415805fe1206017f85f2805fe106a017f833d805fe1066017f8418805fe0e02017f845a805fe182e017f869b805fe1f66017f87f6805fe09aa017f85e0805fe0dc6017f836f805fe0a36017f8416805fe03ea017f8367805fe115a017f811d805fe168e017f805e805fe036e0bbc80bdc136402f704cf00bdc00a402f7083300bdc20dc02f7096f00bdc207c02f7082300bdc209c02f7082b00bdc236402f7002b00bdc054c02f702b300bdc04b402f700c300bdc240c02f70be500bdc021402f7008700bdc020c02f704b300bdc20d402f7067b00bdc20c402f7066b00bdc241c02f707b500bdc273c02f704d700bdc1efc02f7080700bdc2ee402f7082f00bdc05fc02f7018d00bdc1b4c02f706d500bdc22d402f70c1700bdc34dc02f70fb300bdc295402f704d500bdc282c02f70bc100bdc127c02f706e300bdc1b7c02f7051b00bdc13bc02f7018b00bdc06dc02f7012f00bdc05ec037301dd00dcc089c03730aa500dcc42dc0373069300dcc0544037301f3054b406de098201b78062806de177e01b78391806de05b609c480c6c25bc031b090700c6c20dc031b083500c6c20cc031b083100c6c413c031b0bbd00c6c07e4031b10ab00c6c1304031b00bd00c6c0304031b0bc100c6c2efc031b070300c6c1c8c031b088f00c6c350c2021017f826b805fe106e017f8159805fe12de017f8483805fe125a017f841a805fe1066017f8418805fe0eca017f83af805fe06ce017f852d805fe116a017f8379805fe0e32017f8388805fe209e017f8808805fe177a017f80fc805fe2156017f8260805fe0182017f844782efa02a70c2b00a9c0a7402a70bcf00a9c347402a70c4d00a9c1d4c142d012d8042804b600ea012d803e804b60106012d8259804b612de012d841b804b61066012d826c804b6025a015387ce8054e1a3e015386158054e053a015385e78054e1a3a015386268054e0ea60a168096c25bc025b08370096c20cc025b0d470096c4234025b0d110096c38fc025b0e470096c2744025b09cf0096c1d9c025b10130096c1d3c025b075306294030e005600c3840f8030e104600c384138030e105600c384818030e17ca00c380428030e00ea00c380438030e00fa00c380418030e096600c384b78030e106e00c3841a8030e106600c380148030e0e6e00c3839a8030e06a600c384168030e025a00c380618054e211a015386888054e139e0153871f840f2025b01b90096c1c54025b070f0096c20ac025b09030096c2f94025b08d90096c133c025b05170096c0a74025b0b1b0096c1ed4025b0a130096c1344025b04d70096c1efc025b08070096c09f4025b0bb90096c20bc025b05210096c34e4025b018d0096c08f4154900c3841b8030e0e6600c385e08030e103e00c384118030e104e00c384158030e120600c385f28030e0e6e00c384168030e106a00c381a88030e106200c383358030e12de00c386448030e108a00c380e38030e168e00c3805e8030e018a00c385de8030e18ba0bbe8015c207c005708230015c209c0057082b0015c240c00570be50015c0214005700750015c021c0057007d0015c20c40057066b0015c25bc005708370015c20d40057002b0061c1ccc018707370061c1cd4018703510061c17940187082d0061c14740187109f0061c3224018708450061c071c01870b470061c02f4018700c50061c2ef401870c5d05df400ae103e002b8411800ae104e002b8415800ae11b2002b8042800ae00ea002b8041800ae0966002b84b7800ae106e002b8419800ae099e002b80158030e213e00c3868d8030e1a2e00c3808f8030e057200c3813a81d3a0057081f0015c208c005708270015c20ac005708d90015c0214005700750015c01f4005700830015c20dc005708350015c20cc005700290015c04b40057035b0015c054c005704c10015c00ac01870c830061c030c02ff00c900bfc033402ff0bbd00bfc2f0402ff0bbf00bfc398402ff070300bfc2c0c02ff0c6100bfc0b6c02ff09c300bfc41b402ff078305024054e103e015384118054e104e015384158054e1206015385f28054e099e015384b78054e0966015380418054e00fa0153803a8054e010a0153846c8054e025a015380a9805fe108a017f8366805fe034a017f841a805fe106e017f81af805fe06b6017f8636805fe010e017f833d805fe1062017f8335805fe120e017f8419805fe0052017f826c805fe025e017f80a0805fe044e017f854d805fe1566017f8107805fe038e017f885d805fe09d6017f8069805fe105a017f80bf806de036e01e382ed8078e0e4a01e3813d8078e090601e386418078e03c6028780f380a1e1156028785df80a1e18e60287862e82ef204f709d3013dc337c04f70767013dc1c7404f70b11013dc283415c5) (ReplayFast.packedGroup 3 0x18d814e806360e4a018d840f806361046018d8413806361056018d84818063617ca018d846c8063612de018d848380636106e018d841a806361062018d8838806361772018d80bd806360e9e018d80c5806362026018d8808806360f6a018d84e7806360de6018d83768063609ae018d8403806360ea6018d882780636105e018d849d80636177a018d80fc806360e32018d8855806360982018d805e80636118a0bc080c5c20cc0317029d00c5c1c940317092d00c5c05fc03170db100c5c37e40317034f00c5c1ba413dd017f8419805fe0e4a017f8496805fe0dca017f8375805fe13de017f83ab80d3a02f7081f00bdc208c02f7082700bdc20ac02f708d900bdc20cc02f7096f00bdc41c402f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81f00dcc208c0373082700dcc20ac0373090300dcc2f94037308d900dcc20c40373066b00dcc25bc0373090700dcc20dc0373083500dcc1d3c03730c5900dcc1d4c0373075700dcc37e40373084500dcc1ed40373034f00dcc07ac0373035b00dcc2a6c03730e5b00dcc089c03730bbd00dcc2d1c0373030d00dcc0314037308c505e0406361066) (ReplayFast.packedGroup 1 0x373092d00dcc20cc0373072500dcc1c7c037304e900dcc0a740373093b00dcc13440373))))
def a2 : List (Nat × Nat) := [(21,0x2fd871018009e0308154082021), (97,0x2fd87101800bd0308154082021), (150,0x5d20e203c81a80be04f8184082021), (151,0x5fb0e2030013a0900308154082021), (169,0x1e40e006a02f81760b704f8274132092), (189,0xbf65d30e2036c1a80c005f02f014009f04c8210100041), (191,0xe2035c17c0a004c825811e087), (197,0x3880e006b835017c0a004f8264124087), (198,0xbf65d30e203801a80c005f02f014009f04c8210100041), (219,0x1c407e836c17c0bc050027c13a08b), (220,0x17ecba61c406d03501800be05e029014009f04c82501180800248104052008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1790043c189c010f0ab90043c23fc010f01650043c074c0d0d008582fd8021611ae05f2803ac136400eb04f3003ac099400eb025d003ac22340c35002b841a800ae0cf6002b8418800ae0cd6002b84b7800ae120e002b841b800ae1066002b8346800ae0d16002b8267800ae09b2002b8259800ae0106002b8043800ae00ea002b8042800ae005600a1840d80286017a00a1882980286213e00a1868d802861a2e00a1840c802860e6a00a1884580286191200a183928028604ea00a1840e80286218600a1813880286050600a1841080286057200a1853080286190a00a1886980286104a00a185d4802860e9e00a1825480286142e00a18385802860e0e00a1838280286105200a18434802860ee600a183ba802860bf600a18467802860bea00a1843980286117600a18415802860d9a00a1820080286018a00a186c5802861c8200a184138028613d600a184cb802861bb200a1825080286051a00a180a080286014200c1848a831e2017b002b005ec206c017b0087005ec01f4017b0083005ec12cc017b0831005ec20d4017b0659005ec19ec017b066b005ec241c017b092d005ec20dc017b0833005ec00a4017b04cf005ec04b4017b07a3005ec2364017b082b005ec209c017b00c3005ec04bc017b0c89005ec0304017b05dd005ec417c017b05e3005ec1cd4017b0d4d005ec2d94017b02b3005ec3544017b0819005ec0694017b06cd005ec1784017b100b005ec273c017b0367005ec21d4017b081d005ec135c017b02a7005ec0d14017b033d005ec22fc017b06ef005ec02f4031b0ad900c6c2c4c031b099700c6c1354031b071900c6c129c031b01dd00c6c089c031b0aa500c6c21ec031b0a9b00c6c1334031b065100c6c1374031b09e900c6c21cc031b0335045840306005200c1801580306103600c1826780306025a00c1806180306025e00c186448030611b200c1841580306104e00c183d0803060eea00c183b9803060ede00c180438030600fa00c1825980306106200c1841a803060cb200c1833d803060cd600c184b780306120e00c1849680306106e00c18419803060d2200c1826c803060e4a00c1814e803061c7e00c181a780306139e00c1884580306202600c1825b8030605be00c1817180306095a00c1815d8030620a200c182f9803060bd200c184398030618ee00c1840c80306034a00c1836680306203e00c1806080636103a018d843180636132e018d8720806361042018d842a806360282018d80a280636044e018d886280636104a018d8559806361096018d841480636041e018d8563806360146018d845d806361bb2018d83648200a025f00850097c01f4025f08370097c20cc025f0f9d0097c347c025f02b305f34030e0f4600c380428030e00fa00c380418030e096600c384968030e106e00c38061804be1f3a012f868f804be21ae012f837e804be1a46012f839a804be0566012f8523804be06ce012f8371804be0dda012f8180826aa018708370061c20cc018708c10061c2d9401870e3f0688400ae010e002b803e800ae0106002b8259800ae12de002b8014800ae0d22002b8267800ae09b2002b840f800ae1046002b8413800ae1056002b846c800ae005600c38061804be025a012f8097806361a8e018d80c68078e174201e3842a8078e03c601f180f9840f203c7083300f1c00ac03c704cf00f1c25bc03c7081f00f1c208c03c7082700f1c20ac03c708d900f1c078c03e3074f00f8c0aa403e3090300f8c2f9403e3012f00f8c322403e3084500f8c069403e3008700f8c12cc03e3090700f8c20dc03e3083500f8c20c403e3002900f8c273c03e309d100f8c0d6c03e304d700f8c1efc03e3080700f8c2ee403e3082f00f8c42ec03e3020b00f8c089c03e3024f00f8c2d1c03e30b8900f8c2a4c03e304c100f8c2ef403e304e304764078e12de01e383488078e005601e3840f8078e104601e384138078e105601e3846c8078e099e01e380978078e1a8e01e380418078e00fa01e3826c8078e005201e382598078e010e01e380618078e025a01e380c68078e174201e3842a8078e106e01e384198078e106201e3815f8078e03c601f180f9807c6139e01f181a2807c203e7049900f9c1b4c03e7081f00f9c208c03e7082700f9c20ac03e70c6d00f9c240c03e708d900f9c20c403e7066b00f9c25bc03e7090700f9c20d403e704a100f9c0a2403e7028b00f9c390c03e70bbd00f9c2ee403e7109900f9c42bc03e700bd00f9c030403e70bc100f9c2efc03e70703083d407c6103e01f18411807c6104e01f18415807c6120601f185f2807c6025e01f18644807c6108a01f180d2807c6005601f1846c807c6010e01f18259807c612de01f18483807c6106e01f1841a807c6106201f18014807c6099e01f186c3807c6139601f185dc807c609ae01f18403807c6105e01f1885d807c6041601f18113807c6049e01f18549807c6168e01f185c4807c609c601f18260807c6101a0bbc80f1c20dc03c702bf00f1c207c03c7082300f1c209c03c7082b00f1c240c03c70be500f1c322403c7084500f1c069403c708d900f1c021c03c704b300f1c25bc03c7092d00f1c20cc03c7083100f1c133c03c7107100f1c391c03c70bb900f1c402c03c709cf00f1c135c03c7080700f1c1d9403c702a700f1c20bc03c710bb00f1c0d9c03c7101100f1c082c03c7024f00f1c0be403c70b8905de406361066018d871f80632025f04cf0097c00a4025f081f0097c208c025f08270097c20ac025f08d90097c00ac025f012d0097c030c025f00850097c021c025f007d0097c020c025f04b30097c25bc025f092d0097c20dc025f08330097c1364025f012f00f1c145c03c7072500f1c0a7403c7018d00f1c1b4c03c706d500f1c1bfc03c70e3d00f1c24ec03c7049b00f1c09f403c7027300f1c1b8403c706df00f1c148403c7051f00f1c1c7c03c701b900f1c1d1c03c702bf00f1c285c03c707b500f1c273c03c7105700f1c11b403c7076500f1c295403c7034f00f1c0c5406cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x74f00ddc11040377075f04cd40696191201a5863380696216a01a5863f814ca031b07a300c6c1e84031b04a100c6c24b4031b083700c6c20d4031b083300c6c235c031b0cc700c6c2a2c031b00c100c6c12a4031b04ad00c6c02f4031b034f00c6c0d9c031b06eb00c6c0c541475012f868d804be039205308062c1dd4018b07730062c0a44148500c1841b8030611ce08ca805ec24b4017b0837005ec1bc4017b06f301b3402860a5200a180ce817e2010f02270043c1b34010f01a50043c2a6c010f08310043c42dc010f01dd0043c04e4010f08350043c1964010f068d0043c1a2c010f01bb0043c192c010f0a6f0043c2ccc010f08a70043c2a84010f0aa30043c3f3c010f0b350043c323c010f) (ReplayFast.packedGroup 2 0x7ce0e4a01f38152807c6093601f18004807c613e201f1820682e8a03c7073500f1c0b4403c710c300f1c09d403c702b903a74074e103a01d3840c8074e12de01d387e28074e176201d387f08074e019601d386a4841920377101d00ddc426c03770a1f00ddc119c0377046900ddc403c0377))))
def a3 : List (Nat × Nat) := [(21,0x3880c00308154082021), (58,0x3e01e60be04f02040c2041), (66,0x11c07c03cc13c09c03c01840aa03b), (67,0x38814104001e40c205501e00e004001d), (80,0x3cc1e009e04801840a201e), (94,0x3880fa05f02f011e08b), (96,0xe203cc17a01c), (97,0x5d20e203cc17c09f0478184082021), (98,0x1fc0f307803bc19e08f), (151,0x2e903f81e609e04801840be010), (198,0x71023c11c07982f817009e048023c0c205e02a80f804001f), (210,0xe203e41e40f106002480fc07c), (221,0x4001fe0fd07d03c81e20e406a02f816e092), (233,0xc681c407902a0082031), (241,0x7903501760b704e8264124091), (248,0x68606b82e013209604a00a4022009), (249,0x343035c16e09904a00a4022009)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef8036807be0c0e01ef839d807be20a601ef845c807be0e4201ef87d4807be113601ef8159807be09e601ef8307807be147201ef8154807be062a01ef8306807be032a01ef8114807be105a01ef833f807be03de02018100808fe108a023f8243808fe105e023f8088808fe0456023f8624808fe0676023f8126808fe047e033d86e880cf61696033d862f80cf618ae033d8621830ba06770c25019dc35cc11550201836580802045308370114c0acc04530afd0114c1d3c045304190114c06dc045308d50114c22d41355020180f380806106a020184188080603de020183db8080604020229811480cee047e033b85e680cee12f2033b85a2822aa048b08350122c20cc048b08310122c13cc048b06010122c0014048b0bb30122c2074048b08210122c2094048b08290122c227c048b086d0122c2f94048b058b0122c416c048b06790122c184c048b06110122c2104048b0c470122c20ac048b08270122c208c048b081f0122c21d4048b032f0122c079c048b0bd30122c3604048b02230122c091406770617019dc3f9c0677082d019dc1b2c0677033b019ec330c067b0929019ec2d14067b060d019ec034c067b08ab019ec065419d1024580f380916106a0245841880916113e02458436809160cf2024581058091602220245865c80916159e0245867580916141e0245836680916187e0245812280cf60346033d85f980cf604660aae8111c20cc044708310111c087c04470223067840cee000a033b80f380cee1b02033b841b80cee106a033b841880cee113e033b843680cee0d96033b819d80cf620a6033d86c880cf620a2033d832280cf61592033d87ff80cf617e6033d869780cf601d20d32819dc20d406770005019dc079c06770d81019dc1b2c06770b45019dc19fc06770831019dc196406770837019dc19e40677010f019dc00c406770d8b019dc22ac06770c69019dc427406770bcd019dc374c067700e9019dc02740677098f054140cbe108a032f845e80cbe090e0c64818ac12ac062b1001018ac01b4062b0d91082940c360c1e030d80c780c360c02030d800280c361766030d840e80c361042030d841280c361052030d844f80c3610da030d85f280c360c26030d830880c361082030d802180c36012e030d80ff80c36061a031587d480c5605f20315825980c561bfe031587f580c56150e031585cc80c560c2a0315842280c5609ba0315826882bfa061b01ff0186c025c061b00430186c311c061b0bb30186c2074061b08210186c2094061b08590186c183c061b018f0186c1804061b00050186c20a4061b089f0186c21b4061b0be50186c19e4061b06130186c1844061b08410186c162c061b082b0186c209c061b08230186c207c061b08750186c13dc061b0e2b0186c30cc061b0f1f0186c1f0c061b0d7b0186c07a4061b06670186c2a24061b0d650186c1384061b06150186c0c34062b01af018ac098c062b0257018ac29e4062b083f018ac185c062b006d018ac4064062b0ef7084d40c360956030d842280c361f46030d839580c360f4a030d820f80c361bba030d880080c3609a20f0080acc2ecc02b3081d00acc208402b3082500acc20a402b3089f00acc21b402b3061300acc184402b3084100acc22a402b30be500acc162c02b30bab00acc40b402b3082f00acc094c02b3025700acc310c02b3061500acc211402b307a500acc30dc02b30a6700acc375c02b3046300acc078402b3086b00acc2a2402b301590186c05d4030502f9833c80be6179a02f985d980be6103a02f9841080be6104a02f9841480be6113e02f9843680be617ca02f9830980be60c2202f9842080be6106202f9841980be61f5202f9839080be6096602f985cc80be619e202f9826880be6043602f9826e80be603c202f980f480be6108a02f9845580be60c1602f9851180be609be02f9861680be608c2100e817bc19e405ef0eff017bc330405ef0833017bc3ea405ef00d1017bc12cc191502e3804b80b8e03fe02e385e682492055310a50154c24b4055308330154c0aa405c707b50171c273c05c7075b0171c0c34069d02df86e38181a05ab092d016ac20cc05ab0723016ac0b6c069d02c58162801ea05a307a90168c1df40e3d02cb841a80b2e106202cb802882da2057f0039015fc4204057f02cb0829409ae13ea026b84b8809ae04d607ae815dc1eac05770a5d015dc1c64146102ab830f80aae09ce02ab835680aae0d5e02ab835580aae1c5a02ab83b580aae0eda02ab84288217a054f07350153c1bf4054f02d50153c38bc054f0d410153c3f5c054f0c990153c103c054f02b7013940a46080e0291824681f72017f0837005fc2ffc017f103f069f402a6017e00a9805480a460162029185a180a4612ee08e48144c429414110287885880a1e0e4e028782318299a050708ff03a0409ce1276027384ed809ce0dce0273836f8404200f70837003dc1cd400f70833003dc1bf400f70ffd003dc429400f70bcf003dc0acc00f70153003dc1d4414b5007382d9801ce0b62007382ff801ce105e007385f2801ce120600738415801ce104e00738438801ce103a0073840c801ce20420073840a801ce10aa00738058801ce033200738007801ce00f6007382f5801ce017200738418801ce10660073841b801ce1f9a007385d8801ce04e600728007c29ec001f0a7f0007c003c181100738392801ce09660073803980a0e14c20283814e817da04e706fd0139c126c04e7026d0139c09cc05070d5b0141c2a54050710110141c12cc0507049f05f640206000e0081804080a0e03320a7e8140c29f405030acb0140c18e411c9027d8036809f600620dba813dc113404f703f9013dc352c04f7032f013dc1c2404f7102504ff409c6106e0271841a809c6065e0d7c8127c2bb4049f071f0127c11f415c9023d8065808f6018e0b9e8107c0b6c041f094f0107c0c84041f103f0502407e6106601f98152807e60e4a01f98496807e60dca01f98375807e613e201f983ab80d3a03eb077b00fac1ddc1dc9) (ReplayFast.packedGroup 3 0x831011fc00c4047f0835011fc043c047f0679011fc12ac047f0c8b011fc36ec047f098f011fc023c047f0e83011fc2394047f0065047e408a6000a02298322808a6003202298536808a600b202298021808a6012e022986b4808a615960229817b82392040304a30100c139404030a2f0100c2d7404030a390100c07bc040304c10100c0eac048901ef841b807be106a01ef8419807be106201ef8300807be000a01ef8251807be176601ef840e807be104201ef8412807be105201ef844f807be10da01ef85f2807be0cf201ef8309807be0c2201ef8420807be0b1601ef82c4807be188e01ef8415807be104e01ef8411807be103e01ef843a807be095601ef8260807be096601ef803f807be2002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ef0122c20d4048b08310122c1804048b00050122c128c048b0bb30122c2074048b08210122c162c048b105b0122c311c048b082b0122c209c048b08230122c207c048b08750122c1304048b04e50122c0654048b0a2f0122c0804048b0fa90122c08a4048b10630122c0054048b00430122c025c047d001586148005614da0015800a8263a047f) (ReplayFast.packedGroup 0 0x48b))))
def a4 : List (Nat × Nat) := [(7,0x5540880140092030016808002200e), (10,0xaa8110028013406002000f8064022008), (57,0x38812f07f030013207e030812408003001780b402200e), (61,0x7101e40a004f8274132092), (64,0x4400c2049018006402200e), (84,0xaa811101f00f006e02f01680a802200a), (95,0x3880f207882bc15a0a6), (172,0x2e014e08003901c00d4067832417c0b805b82bc15808103881900c0054028013c09a04501800b005200e), (247,0x3880e005882b01500600160084032011), (250,0x3d41e20e5068033c1600af), (252,0x7101ae0be04c825011e087), (256,0x7102020e005882b015007103000b0032011), (263,0x3c81e20be05b82bc1540a9), (273,0xe205e40d00300148080032008), (276,0x1ac0cba55408003040a004d01d80dc0600290100074032011), (286,0xbf40ac0540104062011), (287,0x2aa07102501180388140060029010007c032011), (290,0x7101c00b105602a00e206002680b0032011), (295,0x7d83e01c80dd06a02f01700b205602a0128084), (309,0xe807303601ac0d00670324188091), (312,0xe203c41d80dc056827412208c), (313,0x6c02e014009904a024811a08a), (317,0x7903c41d00cf06682ec15a091), (318,0x25011804c00dc060029013007c032011), (320,0x55408c044006e030010006c0320140088038010004), (321,0x3880e406a033018a084), (323,0x8003f81f20d7064830016e011), (324,0x3880de04f826812c08e), (328,0x3f41e20ec07403841920af), (339,0xe203c81c20bb05c0274132092), (340,0xe2035c1700b1057828013e09a), (341,0x38183c00e6070), (349,0x3b01d00e506e03601aa0c4), (351,0xba00a1049024406e02200b802800e004), (354,0x3880f204f8274132092), (357,0x5540e204780b603e00f8064022004), (360,0x3f41da0e505e02e0164094), (362,0x3880f605f02bc152096), (367,0xe006002b012006002800f807802c014806402200c), (369,0x1d58e0611104001c409e04d01c00c0052008), (380,0x71025011808003801820ac04081c40c003001600a4032008), (390,0x22210007803901c00c105f02bc1580a8037018009e04c01800b0032011), (407,0x1dac38810107903040f0020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4188288010600820169804e805a602d201a788298069e20c60bea80b4c20d402d3083100b4c043c02d3098f00b4c0b2c02d30cc700b4c1a6c17e50041830080106000a004180f780106149600418268801060cf20041853b801060cce0041841980106004200418390801061062004185d980106103a0041841080106104a0041841480106113e004184368010617ca00418309801060c2200418420801060956004182608010619e2004186dd8010609ba004180448010601220041830180106064a00418307801060402004186bd80106179a004180f3801060c1600418422801061446004186168010608c20dd68010c311c00430bb30010c2074004308210010c20940043001f0010c2164004301ef0010c20dc004308350010c20cc004308310010c1804004300050010c128c004308290010c162c0043105b0010c19e4004306130010c17f40043082b0010c209c004308230010c207c004308750010c12ac004304c10010c181c00430a2f0010c28a4004309070010c19ec0043037f0010c0c64004301310010c04e4004301350010c04ec0043013d0010c051400430cf10010c2e64004300210020c414c008301a70020c12840083022d0020c301c008308650020c0fe40083004100b4c29dc02d30d7f00b4c36ec02d3024500b4c192402d3105100b4c12dc02d3008f00b4c29b402d308eb00b4c239402d301690114c12ec0453063d0114c182c045308030114c3734045302290140c1074050306170140c109c20990041825080106106e0041841a8010610620041844f8010610da004185f2801060956004182548010600820281884080a061ad60281831e80a060c7e0281882880a0610060281815980a0614120281855d80a060f7e0281841780a06099e02288116c19e4045b0c8b0116c0344198101a7841a8069e0c0e01a7833d8069e098201a7833c8069e120e01a780988069e027a01a7809a8069e106601a784188069e000a01a7853e8069e034e022d8645808b601a20c8080d3c20d4034f060700d3c19ec034f04c100d3c19e4034f090700d3c04c4034f013500d3c0014034f0a7d00d3c311c034f082b00d3c209c034f082300d3c207c034f087500d3c162c034f105b00d3c04ec034f013d00d3c0084034f105300d3c2e64034f083100d3c20cc034f0cf100d3c0514034f013900d3c20dc034f037f00d3c1964034f092d00d3c2ecc034f081d00d3c2084034f082500d3c20a4034f089f00d3c21b4034f0be500d3c184c034f05fd00d3c12ac034f024500d3c12a4034f06a100d3c0104034f108100d3c323c034f028100d3c35ac034f063b00d3c200c034f105100d3c13b4034f073500d3c0acc034f036700d3c0bec034f030900d3c2824034f022d00d3c133c034f01a70147c3bdc051f10b50422408b6106a022d8303808b60cf6022d8483808b61766022d840e808b61042022d8412808b61052022d844f808b610da022d8309808b60c22022d8420808b60b16022d85f9808b60452022d85cb808b6045a028f830b80a3e109e028f830a80a3e10ba028f82418342a048b049f0122c19ec048b06790122c04c4048b01450122c04f4048b00050122c227c048b086d0122c2f94048b04ab0122c29dc048b0d7f0122c36ec048b04a70122c1924048b10510122c023c048b0c390122c1cd4048b02b30122c2394048b0a590122c18e4048b063b0122c107c048b041d0122c200c048b082d0122c216c048b022d05ce4008610620021833c800860956002180188008604fa0021864580086011e002184c78008611fa08e4800fc07bc003f0835000fc20c4003f0601000fc0014003f04a3000fc2ecc003f081d000fc2084003f0825000fc20a4003f089f000fc21b4003f058b000fc416c003f0679000fc1844003f0c47000fc20ac003f0827000fc208c003f081f000fc21d4003f04c1000fc0914003f0e3b000fc007c004306070010c28a4004309070010c19ec004303190010c04c4004301350010c04dc004300210147c414c051f00310147c0054051f0c8b0147c0074051f098f053e40086188e002185d980086103a0021841080086104a002182c58008620b60021841a800860c0e0021833d800860cf2002184838008602620021809a8008618420021843280086027a0021800280086026e002185cc80086028a002180a18008602720021841980086106e002181bf8008610620021841480086113e002184368008617ca0021830e800860c26002182fe800861056002184138008610460021840f8008610ea002181478008600420315825b80c56011e0315806880c5611d60315860f80c5614ee0315864580c560976031581ae80c5606b60315853e80c560c920315847280c560c7a0315840180c5604520315830b80c56084e0315855d80c56068e0a208114c20d40453089f0114c21b404530be50114c13c4045302330114c42d404530bf30114c068c1089002180028008617320021841a800860cf60021848380086106e00218418800860cf200218255800861982002186dd8008612a600218840800860952002186b0800860022002188288008614fa00218159800860c7a0021831f800861576002185048008610060021841780086084600218212800860466002185ce8219a003f0837000fc20d4003f0833000fc20c4003f0005000fc2074003f0821000fc20ac003f0827000fc208c003f04c1000fc2d74003f08b9000fc1c84003f0731000fc0c94003f0339000fc226c003f0877000fc0224003f0229000fc0074003f02f7000fc418c003f0645000fc007c00430021018ac2b2c062b0043053e4007e0c8a001f833e8007e003a001f80028007e062a001f853e8007e003e033b85fa80cee1b2a033b832980cee0136033b859e80cee02ee0a6e818ac0164062b0097018ac35a41b2902f7804480bde000a02f7833c80bde006202f7801180bde14fa02f7867980bde008602f78333829da045300890114c12ac04530229017bc303405ef1063017bc010c05ef0097017bc00c41b75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3585f2800d60b160035882d800d60cf200358309800d60c2200358420800d6188e00358415800d6104e00358411800d6103e0035843a800d609820035801a800de006200378068800de01aa00378067800de20c60037801b802d619e200b585cc802d6153a00b586ca802d609ba00b58268802d60cd200b5832a802d61ad200b5805a805a604420169811b805a619b601698301805a6064a01698307805a605f2016986df805a603c201698422805a611560169857f805a6168a082c801bc20d4006f067d001bc20c4006f003700b4c00d402d3065900b4c001402d30bb300b4c207402d3082100b4c209402d3082900b4c162c02d3105b00b4c19e402d3009b00b4c05a4040308e50100c3634040306470100c194c04030db90100c21fc0403004b0100c1a5417e501a7841b8069e0e6201a784198069e0e4201a7845c8069e16ba01a787d48069e113601a781008183a02d300b900b4c026c02d30c4700b4c20ac02d3082700b4c208c02d3081f00b4c21d402d3083100b4c00c402d3105300b4c20cc02d300cf00b4c034402d3083500b4c162c02d3061300b4c35a402d30cdb00b4c414402d3106300b4c36440c050041801080106188e004185d980106103a0041841080106104a0041800f8010610b2004180f780106106e0041830080106000a00418414801060b160041882d801060cf20041841580106104e0041841180106103e0041843a8010614ee0041852580106094e00418322801060c92) (ReplayFast.packedGroup 1 0x3581d5800d6106a00358419800d6106200358002800d617660035840e800d6104200358412800d610520035844f800d610da))))
def a5 : List (Nat × Nat) := [(15,0x3880e005882b015006002680b0032011), (16,0x7102300e006002c41580a803000b0032011), (26,0x7102300e006683041620ac0508180058029010006402e011), (32,0xe204601c00b105602a00c002c00c8058022004), (211,0x7101c00c105882b01500a003000b0032011), (278,0x25011805b80dc0600290100064022005), (379,0x3701800bc05202000f806402200c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358350800d61412003584e8800d617e600358256800d6125e0035800f800d600b20035804b800d619ae00358619800d602ce00358508800d6153e0035831a800d60cc6003585e58239200430c470010c2ecc0043081d0010c208400430eff0010c38ac00430efb0010c0014004308250010c20a40043089f0010c21b40043058b0010c416c004306110010c184c0043082b0010c209c004308230010c207c004308750010c1304004300430010c007c0043083b0010c20e40043092f0010c21940043039d0010c0084006b0605001ac00dc006b0a7f001ac29f4006b00350020c007400830c330020c066c00830e3b0020c0c94008308770020c3bd4008301070020c41c420a500378250800de131e00378829800de0f7e1074801ac1304006b081d001ac2084006b0005001ac010c006b001f001ac20e4006b083b001ac0e74006b0825001ac2194006b021f001ac02cc006b0099001ac3bfc006b0f27001ac13d4006b0be5001ac2104006b082b001ac209c006b0823001ac29fc006b0a7d001ac0074006b0859001ac30cc006b019b001ac0594006b0e3b001ac2844006b0325001ac21dc006b0089001ac377c006b00af001ac0234006b0879001ac22ac006b1097001ac2dfc105d0021826080086103a0021841080086000a0021802180086003e0021841c800861076002181ce80086104a0021843280086125e002180708008600b60021877f800861c560021877d800861056002184138008610460021801b8008600420035801a8010620a6004184c7829fa006f00f9001bc03f4006f0879001bc41c420a500358260800d6103a00358410800d6000a00358021800d6003e0035841d800d60cf600358495800d61072003581ce800d6104a00358432800d6125e00358078800d601c20035804c800d600b60035877f800d61c560035877d800d609ea0035833c800d6105600358413800d6104600358010800d620a6003584c7800d614fa0035800e800d61866003580cd800d602ca0035871d800d614220035854f800d6064a0035832f800d610ee0035885e800d6011608e48010c19e4004310710010c40dc004307bf0010c40cc004308790010c4144004309d10010c196400430d690010c12a4004300db0010c023c11c9001f877d8007e09ea001f878b833e2002706010009c19e4002704c10009c20d4002701ef0009c0084002701370009c004c003f0607000fc241c003f067b00984004e0042001380708004e01660013804c8004e00b60013800f8004e03de0013841a8004e1062001383008004e0cf2001382c58004e0bfa001386238004e1056001384138004e10460013840f8004e10ea001382558004e0982001380d38004e006a001388318004e1ad200138009800de198200378840800da0027005b0009c20d400270d690009c19140027067d0009c0264002700430009c20c4002706590009c00140027058b0009c416c002706790009c1304002700890009c023c002706030009c239400270db90009c0c94002706530009c004c0083004b0020c183c00830a9f0020c21f400830bd50020c29f400830a6f0020c2cdc00830ce10020c2f34008301e70020c2adc008307b90020c070c008308ff0020c05540d11003580d3800d6075600358419800d60e4200358010800d604860035804c800d600ce00358021800d6188e003585d9800d6103a00358410800d6104a0035800f800d610b2003580f7800d6106e0035841a800d6106200358300800d6000a00358251800d610520035844f800d610da003585f2800d60cf200358309800d60c2200358420800d60b1600358255800d6098200358258800d60062003584ec800d600820035824c800d60c8e00358329800d61b060035854f800d6011200358048800d601a600358301800d6064a00358307800d61af6003585e6800d603ce0035801a802d60c1600b58422802d6082200b58205802d60e9e00b5805a8033e004a00cf84328033e186e00cf86eb8033e0f4e00cf86858033e14ce00cf84168033e08ba0c64805ac00c4016b010f005ac2ecc016b081d005ac2084016b0825005ac162c016b0c47005ac29fc016b0fe5005ac2d9c016b018f005ac07f4016b01fb005ac135c016b00e9005ac2194016b0aaf005ac405c016b03d3005ac185c016b045905ca4010601c200418059801060132004180338010600860041802d8010610620041841a801060cb200418002801060b160041882d801060cf200418623801061056004184138010610460041840f8010610ea0041826080106006e0041883180106021e004184c780106198e0041853f8010614fa0041847e8010611ca0041855480106011e0041859c801061fb6004180ae8010614220041806e801060d7e004180be8010602c20a26801bc0eac006f0833001bc1c84006f0831001bc20d4006f0659001bc0014006f04a3001bc2ecc006f081d001bc2084006f0825001bc20a4006f089f001bc21b4006f0be5001bc162c006f105b001bc19e4006f0613001bc1844006f0841001bc311c006f082b001bc209c006f0823001bc207c006f0875001bc12ac006f04c1001bc12bc006f0d69001bc2764006f08e5001bc12c4006f008f001bc35dc006f0a11001bc12d4006f0655001bc00dc008306030020c0c940083060f0020c07a4008301e70020c00d40083060b0020c211400830b8f0020c0104016b0a67005ac13ac016b045d005ac0374016b01110417401061172004183d3801060f4a004184168010618ca0041877b841aa006f0659001bc0434006f0ddf001bc36cc006f00dd001bc1aec006f00a50455400d609ba003585d9800d6103a00358410800d6104a00358414800d6113e00358436800d617ca00358309800d60c2200358420800d603c2003580f4800d603ce00358305800d6108a00358511800d6185a003582308375a00430c470010c2ecc0043081d0010c2084004308250010c007c004308590010c07bc004306010010c19e400430021001ac069c006b0035001bc322c0081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe2b001ac3bec006b04f5001ac0014006b04a3001ac2094006b0829001ac227c006b086d001ac2f94006b058b001ac416c006b0679001ac184c006b082b001ac209c006b0823001ac207c006b0875001ac1304006b07bf001ac40cc006b00350020c4144008310350020c40dc008306070020c28bc00830a290020c20e4008302c10020c114c0083001f0020c2824008301350020c025c008304a90020c29dc00830a4b0020c1994008306670020c2f8c0083012b0020c2a7c008306170020c13cc0083021b0020c059c008308450020c182c008307e10842400d6188e0035877f800d61ce60035827a800d6000a00358412800d610520035833c800d6098200358322800d614ee0035853c800d60952) (ReplayFast.packedGroup 2 0x106188e004185d980106103a00418410801061c560041827a80106104a0041841480106113e004184368010617ca004182c5801060c2600418619801060c16004183f08010620e60041880e80106108a004185868010613aa004184168010609da0eee801ac1804006b0013001ac0084006b0c47001ac2ecc006b081d001ac2084006b))))
def a6 : List (Nat × Nat) := [(9,0x1c407002c41580a803000b0032011), (15,0xd6065d2aa071422004f0180080022008), (16,0x7142320e005882b00c002c0148080032011), (26,0x70033c17c0b105602a013e0600160080032011), (27,0x5d02aa03c81a80cf05f02ec140092042004401e004), (32,0x38a17c08003fc1e20e006f030417c0bb05b82b010006002400f006c02c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f84228023e011e00cf84728033e102600cf80b78033e077600cf806780376146600dd82308037601ae08788047c2ecc011f0c470047c20ac011f08270047c208c011f008f006ec022c01bb0879006ec180c01bb0461006ec1c9c01bb0c37006ec288c01bb083f006ec0ebc107900d58309803560c2200d5842080356176600d5840e80356104200d5841280356105200d5844f8035610da00d5862380356002600d5879380356095600d58260803560c0200d5801080356012e00d586dd80356000a00d5833c8035614ee00d5833380356153e00d5835c80356115600d5826f8035609ea00d585258035602ce00d5861980356099600d58048803561bae00d583058035609ba00d5825b8035609a200d580208035610ba00d5877f803561c5600d5877d803561ce600d58251803560b1600d5882d80356105600d5841380356104600d585d58035617e600d5843580356077200d5806a80376109600dd8472803760db200dd804780376011600dd84df8037610f200dd83018037613e600dd823580376207200dd818c80376203209bc806ac2ecc01ab081d006ac208401ab0c47006ac13d401ab0021006ac001401ab0a4b006ac025c01ab0679006ac130401ab0a77006ac199c01ab0a9f006ac059c01ab0c33006ac132c01ab0613006ac184401ab0841006ac209401ab0829006ac227c01ab086d006ac3c9c01ab04ab006ac36ec01ab06b9006ac22ac01ab082b006ac209c01ab0823006ac207c01ab0875006ac191401ab1051006ac129c01ab0665006ac03bc01ab0065006ac3bfc01ab0e2b006ac3bec01ab0e73006ac128c01ab058b006ac416c01ab049d006ac004401ab0b97006ac26ac01ab0605006ac1cd401ab00d1006ac291c01ab092f006ac301c01ab0f17006ac034c01ab1063016f4034e178a0a8c8068c12b401a302b30068c414c01a3098f05414033e030a00cf80588033e188e00cf85d98033e103a00cf84108033e012200cf877f8033e1e4e00cf84128033e105200cf844f8033e10da00cf82c58033e20b600cf83098033e0c2200cf84208033e098200cf82718033e1bbe00cf83018033e063200cf880c8033e0c1e00cf84328033e1e4a0180804ec19e4013b0165004ec058c013b0a9f004ec199c14f1001d862380076103a001d8410800761dfe001d84c7800760122001d8715800761ce6001d827a80076000a001d8412800761052001d844f8007610da001d85f2800760cf2001d841580076104e001d84118007614fe001d853e80076003a009d86198027602ca009d80b18027614f2009d85a6802761496009d8592802760cce009d843c802760066009d847280276153e009d88168027617e6009d831c80276013a00cf84178033e039a0a8a805ac13d4016b0005005ac19e4016b00b1005ac02e4016b0a7f005ac29f4016b001d005ac30cc016b0165005ac058c016b0a9f005ac199c14f100af877f802be131e00af8793802be1c5600af8739802be104a00af8414802be003e00af85e2802be21320faa8025c29fc00970df50025c06541865004186238010617660041840e801061042004180098010601220041877f801061e4e00418715801061ce60041827a801060c020041800280106104a0041841480106113e004184368010617ca004182c58010620b600418309801060c2200418420801061056004184138010610460041826080106098e004180208012e131e004b8025802be015e00b58417802d6022600b5808a802d6021600b5843c802d60c0600b58303802d6107600b58192802d60e4200b5878b802d6003e00b58849802d60c1e00b580c2802d603fe00b5878f802d609e600b58186802d6099600b580ac83e82015f06010057c0014015f00130057c0104015f004b0057c0084015f0c470057c2ecc015f081d0057c2084015f00910057c38ac015f0e730057c128c015f08250057c20a4015f089f0057c21b4015f0be50057c162c015f06130057c2014015f101b0057c02bc016b00b50067c2114019f04870067c1214145d00b58278802d6002600b58300802d6000a00b58251802d6176600b5840e802d6104200b58412802d6105200b5844f802d610da00b585f2802d60b1600b5882d802d60cf200b58308802d60c2600b58623802d6105600b58413802d6098200b5805a8033e0c0e00cf85178033e107200cf82418033e003e00cf84168033e026a00cf834284252016b04f3005ac0014016b097b005ac19e4016b0841005ac1304016b0897005ac0ebc016b0d89005ac20ec016b0c33005ac0b8c003d00af8309802be203600af82c5802be100a00af8263802be176600af840e802be104200af8412802be105200af844f802be10da00af85f2802be188e00af8415802be104e00af8411802be175600af8816802be13aa00af84eb802be210a00af843c802be108a00af8087802be169a00af8302802be034600af823b802be10d600af82328403a012307e10048c1f8c1f41004b86238012e1766004b840e8012e1042004b87938012e104a004b84148012e113e004b84368012e0b16004b882d8012e0c26004b83088012e1082004b82608012e10ca004b841f8012e107a004b878b8012e003e004b808e8012e020e004b80ff8012e1d0e004b83018012e064a0e3a8020c131c00830c470020c2ecc0083081d0020c2084008300130020c3c9c00830e2b0020c1804008300050020c2094008308290020c227c0083086d0020c2f940083058b0020c416c008306790020c184c008306110020c21040083082b0020c209c008308230020c207c008308750020c1304008310530020c00d4008308650020c20fc0083083d0020c3c5c0083001f0020c0ebc0083011d0020c045c008301ff0020c0874008302350020c3a1c00830e3b0020c0c94008308770020c3bd4008301010020c03ec008301090020c1814008306170020c3bdc008300410025c132400970fa10025c1f8c009710730025c4074009708450025c2c34009709d70025c07ac0097082d0025c13ac1251) (ReplayFast.packedGroup 3 0x970067c02c4019f0a9d0067c2844019f06630067c0784019f06b50067c38ec019f0ddf0067c180c019f03250067c04c40c0d008f806f8023e012e008f80208023e0c02008f80098023e0042008f86238023e1766008f840e8023e1042008f80488023e1dfe008f87938023e1df6008f827a8023e000a008f84128023e1052008f844f8023e10da008f85f28023e0b16008f882d8023e0cf2008f83098023e0c22008f84208023e0956008f84158023e104e008f84118023e0982008f853b8023e1496008f86dd8023e0cc2008f83338023e09a2008f825b8023e153e008f826e8023e02ce008f835c8023e1866008f83058023e1156008f86eb8023e01aa008f834d8023e0346008f834f8023e0d3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d82c58007620b6001d8623800761056001d8413800761046001d840f8007610ea001d826080076003e001d841d800761072001d843280076075e001d81ce80076006a001d800e8414a019f0bb30067c2074019f08210067c2094019f08290067c227c019f086d0067c162c019f105b0067c184c019f06110067c2104019f04c10067c04d4019f) (ReplayFast.packedGroup 1 0x760082001d8300800760026001d801080076000a001d85d980076103a001d841080076104a))))
def a7 : List (Nat × Nat) := [(14,0x2200e005882b01500600160080032011), (32,0x1c00b105602a00c003f0160080032011), (37,0x1ac0cba1c508801c406002000c804401c008), (71,0x4441c00b105602a00c002c010006402c011), (72,0x358197438a0e5), (78,0x250118028812408a0300148080032008), (87,0x3ab1c0cd6065d2aa07141c004f01f00c005e02000f8064022008), (90,0x1ac0cba1c50978460060029010006402200e), (103,0x8883801620ac03381900c003e01c00b00520260100044010004), (104,0x1740aa811e05d827413603e0100058022004), (105,0x1abc23c0e006a015009e03e010007c02c00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3840e8000e1042000382c58000e20b6000382fe8000e188e000384158000e104e000384118000e103e0003843a8000e0982000382638000e0cea0003803f8000e073a00038001800d6006a00418829801060082008f84188023e1066008f841a8023e106e008f80188023e0cf6008f81bf8023e0262008f843b8023e026e008f86458431a008310530020c2094008308290020c311c00830e730020c38ac00830eff0020c20e40083001d0020c263c00830bc50020c019400830be10020c02340083002f0472400d600060035803f800d60cea00358255800d617660035840e800d6104200358412800d610520035844f800d610da003582c5800d620b600358309800d60c2200358420800d60bfa00358623800d6105600358413800d610460035840f800d610ea00358263800d6214a00358793800d61dfe0035841c800d6003a00358603800d61e2e0035809a800d6016200358098800d60cca0035848e800d618c6003581c0800d6070a0035843c800d610ee00358840800d6213200358669800d6155600358053800d6012a08aa8001c01fc000706750001c2ecc0007081d0001c2084000708250001c20a40007089f0001c21b40007058b0001c416c000706130001c1844000708410001c17f400070c470001c20ac000708270001c208c0007081f0001c21d4000704c70001c001c00070c3b0001c000c006b00350020c429400830f270020c20e400830c330020c301c00830c210020c04d4008300b10020c04c40083091d0020c0e04008303850020c21e4008308770020c426400830cd30020c2aac008300a70020c0254115500358001800d6187600358003800d600fe00358412800d6105200358623800d620a6003584c7800d6004200358739800d61c560035841c800d6186600358046800d600ca0c208010c01fc004306750010c20d400430d930010c19ec0043013b009840076003e08388009c004c003b007f000e4004e188e001385d98004e103a001384108004e00260021877f800861e4e00218739800860c0200218002800860cf20021825580086104a0021841480086113e002184368008617ca002182c58008620b600218309800860c2200218420800860bfa0021841580086104e0021841180086103e0021843a80086098200218263800860c0e0021841d80086062e002186038008610ee0021884c800861bbe00218059800860172002180738008601ee0021805a8008600da002188298008606de002181ba8008606fa002184378008610f200218417800860cb200218044800861b960021806d80086153a0021835280086042200218840800860cc6002185f980086172e08aa800ec0074004300970010c04d4004300410010c1804004300050010c19e4004304c10010c0084006b039d001ac033c006b0131001ac198c15390021800e80086011e0021825480086188e002185d980086103a0021841080086002600218048800861dfe00218793800861c560021877d800861ce6002184128008610520021844f8008610da002182c58008620b600218309800860c2200218420800861056002184138008610460021840f8008610ea002185d580086006a002188298008600620021801980086005e0021843c80086004200dd843580376102600dd86eb8037608d600dd817280356069200d5838680d2a006b001d001ac023c006b04a9001ac07fc006b00b1001ac0104006b0c47001ac2ecc006b081d001ac2084006b0013001ac3bfc006b0f27001ac2094006b0829001ac227c006b086d001ac162c006b105b001ac184c006b0611001ac2104006b0601001ac20ac006b0827001ac208c006b04c1001ac00d401ab0865006ac20f401ab0f17006ac035401bb0877006ec42641bbd00d581d680356096200d5862380356176600d5840e80356104200d58793803561c5600d5877d80356104a00d5841480356113e00d58436803560c2600d5830880356108200d582c580356105600d5841380356104600d5840f8035610ea00d5826080356064a00d58827803560c1e00d584e8803561d0e00d5812d803561dee06168067c033c01ab058b006ac416c01ab0c47006ac2ecc01ab081d006ac208401ab0013006ac3bfc01ab001d006ac023c01ab0635006ac239401ab0065006ac04d401ab0041006ac38ac01ab0e73006ac128c01ab0825006ac20a401ab0601006ac19e401ab05fd006ac20ac01ab0827006ac208c01ab081f006ac21d401ab04c1006ac0e7401ab0a29006ac20e401ab0131006ac301c01ab091d006ac0e14011900cf82c58033e20b600cf86238033e176600cf840e8033e104200cf80098033e1dfe00cf800e8033e011e00cf831a8033e11ca00cf80328033e008200cf87158033e1ce600cf84128033e105200cf83008033e0bfa00cf84158033e104e00cf84118033e103e00cf843a8033e0c0e00cf841d8033e107e00cf86038033e011a00cf801a8033e06ea00cf81bc8033e10f200cf8044821da011b10530046c4124011b0bc50046c2a2c011b004f05f940086176600218623800861056002184138008610460021843c80086003a00218047800860952002180c280086012e0021809a800860082002183008008600260021801080236103a008d8410802361dfe008d8793802361c56008d873980236000a008d8412802361052008d82c58023620b6008d833c80236103e008d843a802361756008d826080236019e008d825b802360c6a008d8046803560d7200d58360803560d7a00d58472803560c0600d5854f803560cc600d583338035614f200d583508035617e600d584358035601aa00dd830380376107600dd841f8037606e600dd8603803761e2e00dd80b880376006a00dd80c18037603961052806ac2ecc01ab0c47006ac20ac01ab0827006ac208c01ab0879006ac207401ab0821006ac209401ab0829006ac227c01ab086d006ac2f9401ab04c1006ac04c401ab039d006ac04cc01ab0721006ac0c9401ab034b006ac183c01ab0463006ac098c1089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x384108000e104a000384148000e113e000384368000e17ca000382c58000e20b6000383098000e0c22000384208000e0bfa000386238000e1056000384138000e10460003840f8000e10ea000382608000e098e000382558000e002600038001800360c0e000d819980036063a000d845c800360736000d81c9800360c1e000d843b8003609ee000d8739800361e4e000d877f800361076000d8454800361c26000d878b80036006a000d803680036001a004188298010606de004181ba8010606fa004184378010610f200418417801060cb200418680801060cde0041862180106048e004180588010601ce0041807b8010604720041866c801061ba20041854a80106108a0041830a801060f4a004180208023e2102008f84728023e012600da8020c028c008300110020c18e4008308590020c2484008304ed0498400d60b160035882d800d6188e003585d9800d6103a00358410800d611720035877f800d6105600358413800d610460035843b800d61c2600358793800d61c5600358739800d6104a00358414800d6113e00358436800d60c2600358308800d61082003582fe800d6103e0035843a800d6098e0035801a80106000e0041861d801061866004186108010600ca0041805880106011a004186078010606de0604801ac2084006b08b9001ac3bfc006b0e13001ac3c9c006b082b001ac209c006b04c7001ac02bc006b001f001ac414c006b00b1001ac0dbc006b0c0f04374000e1766) (ReplayFast.packedGroup 0 0x385d98000e103a))))
def a8 : List (Nat × Nat) := [(1,0x7002fc1620ac03000b0032011), (14,0xd6065d2aa07142200c00180080022008), (16,0xaa81c4060010407c03000f8064022009), (70,0x1abcba011e070035013c06002a013c07c022010006401c00b), (106,0x1ec0be05b829812c036)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11879380046107200118008800d6213200358607821ba002704c70009c20c4002708350009c42940027066b0009c19ec002710530009c01c4002710c708474004617ea001185f280046103a0011841080046104a001184148004610560011841380046104600118263800461ce600118715800461e4e0011841c800461e2e0011884c8004619a600118555800460022001383188004e10f2001384728004e0702001381c18004e014e001383208004e0c86001388298004e105e001384558004e00e2001385e28004e0d820013856d8004e030e01828006c2ecc001b081d0006c2084001b08250006c20a4001b089f0006c21b4001b058b0006c416c001b06130006c1844001b08410006c311c001b082b0006c209c001b08230006c1304001b04c70006c22e4001b039d0006c0c5c001b0f270006c3bfc001b083b0006c21dc001b0bf50006c4264001b000d0009c004c006b0c0f001ac0044006b0605001ac0dac10f1001380068004e0936001382c58004e20b6001385d98004e188e001384158004e104e001384118004e062e0013843b8004e103a001384108004e11720013877f8004e17ea001381ce8004e107e0013841d8004e1c560013877d8004e1ce6001381c98004e07320013840f8004e10ea001380018004e20be001383948004e104a001384148004e0c26001382608004e098e0013805b8004e01ee0013801a8004e0c42001384098004e0082001388298004e178a001380098014610de00518026801461516005185478014600d2005182548014614c210508020c1ca40083081d0020c208c008304c70020c0dbc008303750020c1efc008310330020c0a6c0083086f0020c21e4008308110020c2734008300a30020c1964008310510020c12b40083067d0076400d601ce00358006800d60936003585d9800d6188e00358415800d6104e00358411800d6062e0035843b800d6073a0035845c800d610760035840e800d610420035877f800d61c5600358739800d60726003581cc800d6103e0035843a800d600060035882f800d60e5200358412800d610520035844f800d610da003585f2800d60b160035882d800d6175600358260800d6098e00358622800d611ca00358604800d60c0200358318800d60c5e00358319800d60c1600358619800d6066600358307800d6006a004188298010606ea004181be801061f860041843c80106105e004184358010604260f34801ac0624006b0205001ac02dc006b049b001ac311c006b0bb3001ac2074006b0821001ac22e4006b0f27001ac2094006b0829001ac227c006b086d001ac184c006b0611001ac2104006b1099001ac3c5c006b058b001ac416c006b0eff001ac2fd4006b0e2b001ac39cc006b04f5001ac20ac006b0827001ac208c006b081f001ac21d4006b04c7001ac2f14006b0013001ac034c006b0a8f001ac060c006b086f001ac01a4006b0051001ac05d4006b016d001ac4144006b0bf3001ac2a24006b08ab001ac269c006b06b7001ac13441675001385d98004e103a001384108004e104a001384148004e188e0013845c8004e1ce6001387158004e178a0013824d8004e1e4e0013844f8004e10da001383098004e0c22001384208004e21320013878b8004e0b160013882d8004e1dfe001385fa8004e1df6001383948004e17ca001384158004e104e001384118004e103e0013843a8004e098e001381b58004e06e20013843c8004e105e001380088004e016e001380738004e031200138009800d611ca0035801c800d6012600358319800d6151e0035879a800d6030600358109800d60d4e0bf28009c128c002706210009c1274002708130009c004c006b1051001ac01a4006b0045056d4004e0dfa001385308004e0952001381518004e151e001383a78004e095a001385f88004e13560a468008c2aac00230a810008c18c4002300950008c2394002300a7045540036188e000d85d980036103a000d8410800361172000d8793800361056000d8413800361046000d818b8003610ee000d8412800361052000d844f8003610da000d8309800360c22000d842080036073a000d841d800362132000d878b800360b16000d882d800361dfe000d85fa800361c56000d877d800361ce6000d827b800360732000d840f8003610ea000d80018003620be000d85f2800360bfa000d881080036102a000d826080036098e000d80068004620a6001185e2800460026001181b58004606e20011843c80046105e00118008800d6016200358555800d615020035804a800d6012600358455800d6014e08e48008c2fd40023105f0008c1ca400230a950008c3c240023049f0008c4144002308a30008c41e4002306fd0008c0adc002302b90008c212c00230b6b0008c0044006b063b001ac1344006b0bef001ac2164006b0a81001ac2114006b041f001ac0894006b0671001ac35741059001386238004e1056001384138004e10460013840f8004e10ea001388298004e0b160013882d8004e17660013843b8004e17ea0013882f8004e0e52001382518004e103a001384108004e104a001384148004e113e001384368004e17ca001383098004e0c22001384208004e0982001384378004e181e0013805b8004e0162001380b58004e152a001387848004e093e001388288004e11460013883c8004e0dfa001382568004e0ec6001385478004e1106001382548004e093a0013836c8004e14c20013849d8004e1a5a001384728004e1642001382688004e17de001384248004e0c6e001381998004e108a0013855a8004e03ca060e8006c311c001b08210006c22e4001b0eff0006c2fd4001b08250006c20a4001b0e2b0006c39cc001b085b0006c3c9c001b0efb0006c227c001b086d0006c2f94001b082b0006c209c001b04c70006c0dbc001b037d0006c21bc001b082f0006c303c001b00b10006c03dc001b0a950006c3c24001b049f0006c4144001b08a30006c12b4001b02b10006c0ad4001b084b0006c2e74001b00a30006c08cc1241) (ReplayFast.packedGroup 3 0x6d840f801b610ea006d8098801b61802006d832d801b6217a006d8472801b61812006d8317801b60c16006d8069801b61a3a10528028c01e400a30ff70028c30f418650041833d8010612560041824d80106098e0041849e801061f62004185288010609660041803c8010620a2004185308010609520041814d801061af2004183188204a006b0825001ac20a4006b04c7001ac3bfc006b0625001ac188c006b0831001ac20cc006b0835001ac428c006b10a5001ac42d4006b066b001ac1964006b067b001ac20bc006b1053001ac2114006b0071001ac008c006b0d9b001ac423c006b0d45001ac1b3410f50011825f80046103a001184108004610560011841380046098e001185fa800460026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8390020c0144008310510020c1bf400830f170020c38ac00830efb0020c39cc008304f50020c126c008304c70020c24ac008300410036c21e400db006d0047c12cc011f00710047c284c011f02ad0829401b60c0e006d833d801b61766006d840e801b61042006d8412801b61052006d82c5801b620b6006d8623801b61056006d8413801b61046) (ReplayFast.packedGroup 1 0x830c470020c20ac008308270020c208c0083081f0020c21d40083058b0020c416c00830bb30020c2074008308210020c181c0083))))
def a9 : List (Nat × Nat) := [(6,0x70030417e0b10560180058011), (8,0x3ab1c0cd605f92e8155025c0e006002fc0820300178044012004), (9,0x5d02aa071017e04101800bc022004), (26,0x3b59ac0cba5d007903c41c00c005f82480820300178044012005), (32,0x1c50a004e826c11e08803801800bf05c02b815809903000ec06002c0088038012004), (40,0x1ac0cba5540e2844009e041018007402200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd841480376113e00dd8436803760c2600dd830880376108200dd841580376104e00dd841180376098e00dd843b80376213200dd866980376181e00dd8555803760c0a00dd81c08037610f200dd804a80376012600dd845580376014e08e48012c0044004b000d0012c181c004b0bb30012c2074004b08210012c2094004b08290012c227c004b086d0012c2f94004b058b0012c416c004b06130012c311c004b082b0012c209c004b08230012c207c004b08750012c0374004b0e2b0012c0094107100dd803880376094600dd840e80376104200dd841280376105200dd826080376098e00dd841880376106600dd841a80376214600dd801a803760cd600dd833d803760cb200dd84178037610ee00dd851580376211e00dd8011803761b3600dd800980376216a00dd809a803761a8a00dd832680376108a00dd853e803760d9a00dd8313821ea004b000d0012c181c004b00710012c2ecc004b081d0012c2084004b08250012c20a4004b089f0012c21b4004b0be50012c311c004b082b0012c209c004b08230012c1304004b0025006ec037401bf0e73006fc20c401bf0833006fc428c01bf0fad006fc20bc01bf0877006fc07441b3500dd8006803760c0e00dd803880376176600dd840e80376104200dd841280376105200dd862380376105600dd841380376104600dd85e28037601ba00df877f8037e106200df84198037e1f5a00df885c821da01bb000d006ec181c01bb0071006ec004401bb0bb3006ec207401bb0821006ec162c01bb105b006ec311c01bb082b006ec209c01bb0823006ec207c01bb0875006ec130401bb00dd006fc007c01bf0013006fc3eb40c0500dd801280376001a00dd83038037600e200dd85d980376103a00dd841080376104a00dd841480376113e00dd8436803760b1600dd882d803760c2600dd830880376108200dd862380376105600dd841380376104600dd826080376098e00dd809a8037600ca00dd80588037617c200dd85458037600da00dd843c80376008200dd843b80376011e00dd8418803761e4e10988047c334c011f0aab0047c1904011f06350472401060c0e004185d980106103a0041841080106104a0041841480106113e004184368010617ca0041826380106071a004181bf80106105e0041848e8010200db00390036c00f400db08e50036c013c17e500118006800460c0e00118623800461056001184138004610460011840f8004610ea001180018004620be001185d980046103a0011841080046104a0011841480046113e001184368004617ca001182c58004620b60011830880046098200118263800460022006d8301801b60622006d8185801b6006a006d827a801b61ce6006d8715801b61dfe006d841c801b61e2e006d80368023e011e00dd81c280376070e00dd882980376105e00dd803880376178a00dd8067803760fae00dd82798037604b200dd812d80376108a00dd871d803760e5e00dd885880376064200dd87fa803760c0200dd800482122019f0c070067c04d4019f013b0067c3004019f0be10067c2a2c019f062f0067c18e411c900af8417802be0cd600af8416802be209600af8342802be04aa00af8422802be04160cfc8047c2ecc011f0c470047c20ac011f08270047c208c011f08790047c2074011f08210047c00d4011f08390047c3c5c011f083d0047c3bfc011f0e2b0047c3bec011f04f50047c126c011f06070047c2094011f08290047c227c011f086d0047c2f94011f058b0047c416c011f06130047c207c011f08750047c131c011f086f0047c2474011f008f0057c12cc015f00710057c01e4015f10530057c4144015f07bf0057c0e44015f082f0057c025c015f0ff10057c4114015f082d0057c412c015f060d0057c23341089009783a78025e21ba0097814f8025e077e09c68047c1964011f0fb10047c04d4011f01430047c0514011f0c010047c42f4011f08e50047c3154011f062f06bc401b60b16006d882d801b6188e006d85d9801b6103a006d8410801b60022006d8301801b6006a006d877f801b6001a006d841c801b6180e006d8715801b61ce6006d8303801b6104a006d8414801b6113e006d8436801b617ca006d8415801b6104e006d8411801b6103e006d843a801b6098e006d81c5801b6071a006d81bf801b620a6006d8417801b610de006d848e801b600e2006d85e2801b60082006d809d801b601a6006d8545801b60c5e006d802682392008306070020c2ecc0083081d0020c2084008308250020c20a40083089f0020c21b4008306110020c1304008301310020c1f5c008306730020c096c008306010020c0c841c7500358419800d606fe08368008c126c0023000d0008c181c00230c470008c20ac002308270008c208c0023081f0008c21d4002300030008c417c002304a30008c2ecc0023081d0008c2084002308250008c20a40023089f0008c21b400230be50008c162c0023105b0008c184c002306110008c210400230bab0008c1304002304c70008c12fc00230a290008c28ac0023072d0008c0bc4002300350008c2fd4002300130008c0044008304f50020c39cc00830efb0020c38ac008308390020c0504008300b70020c02c4008300e70020c03dc00830f170020c0144008310510020c1bf4008300410036c181400db006d0047c3004011f008f004bc21e4012f0381004bc414c012f0bc5004bc034c012f0a8b004bc18bc012f063904724023e0c0e008f83eb8023e09e6008f83098023e188e008f85d98023e103a008f84108023e0122008f841e8023e204a008f841c8023e09ea008f82c58023e20b6008f83358023e127a008f87d88023e0cba008f83428023e0c2a008f85628023e0c1a008f85fe8023e0c62008f83178036a00db081d0036c208400db08250036c20a400db04b30036c01c400db0a130036c276c00db10530036c12a400db029f0036c0a6c00db04d10036c0a7400db03890036c21ac00db08130036c21e400db082f0036c073c00db015b0036c084c1675) (ReplayFast.packedGroup 3 0xdf82638037e062600df81858037e071600df81c88037e10f200df84178037e188600df844c8037e015e00df839f8037e1fe200df83a78037e21ba00df804b8037e077e00df81378037e04da00df87d08037e145e00df820f8037e07f200df87fc8037e07ba03f48020c003400830c470020c20ac008308270020c208c0083081f0020c21d4008300250020c414c008310a50020c20e4008300110020c181c00830bb30020c2074008308210020c162c0083105b0020c1304008304c70020c007c008301350020c02c4008300dd0020c010401bf0385006fc21e401bf091d07d8403760b1600dd882d80376188e00dd85d980376103a00dd841080376214a00dd877f80376180e00dd879380376104a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe9832c803a6217a00e98425803a611ca00e98158803a6012600e984e6803a609520d788070c0b0c01c3073505234037e103a00df84108037e214a00df877d8037e107a00df88198037e1c5600df83df8037e107200df80488037e1e4e00df87398037e09ee00df82518037e17ca00df84128037e105200df84158037e104e00df84118037e0982) (ReplayFast.packedGroup 0 0x3a610f2))))
def a10 : List (Nat × Nat) := [(8,0x7002fc1620ac03000b0022009), (18,0x7002fc1620ac03000b003e011), (26,0x71017e0af), (32,0x7002fc1620ac03000b0040011), (54,0xd5e55407001800a803700f806c02e004), (71,0x2aa04b80dc04101f00c005e01b00b804401c004), (75,0xf206d035019e0a6050027c13a0990490238110084), (87,0x1dac1fc0fc06001b80bc04101f00dc060011), (103,0x5540a081780a004f02280f806002000f8044012004), (110,0x97038017e0ae056027c0c004f02080c0058011), (111,0xeac70335817e41e40e006002fc1620af056028013e09d04c8248082011), (112,0x2fc1760a004f827412808c), (116,0x31b17e4aa813a09b03781740b6050027c13a08e042010407c03c01d80bc01a004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49830080126145a0049814c801260092004d8036801361516004d85a0801360966004d824f827aa009308330024c24ac0093066b0024c3e7c009300db0024c2a3c0093006b0024c130c009304ad0024c41440093073501b04011604d2004586238011617660045840e80116104200458419801161c5600458739801161056004584138011610460045843c80116104a004584148011617560045819a8011605c20045830780116138e00458792801160952004581518011603060045879a801160d46086a801dc311c0077082b001dc209c00770823001dc207c00770875001dc2ecc00770879001dc162c0077105b001dc207400770821001dc20cc00770eff001dc3bec0077089d001dc209400770829001dc39cc00770e2b001dc2f14007704c1001dc184c00770611001dc21040077089f001dc21b400770f27001dc426400770025001dc02dc00770d55001dc417c00770269001dc24ac00770189001dc039c0077066b001dc2eac007704b7001dc0224007709c7001dc1804007704a9001dc0a8c00770335001dc034c00770a8f001dc21ac0077060f001dc01ac007704ad001dc3c9400771051001dc060c00770735001dc2404007704c301b04009615560025854080096012a002580498009611560025805382392001b0bb30006c311c001b082b0006c209c001b08230006c21dc001b06070006c207c001b08750006c000c001b10650006c2074001b08210006c2094001b08290006c227c001b086d0006c2f94001b06130006c1844001b08410006c1304001b04c70006c0034004b10530012c009400770383001dc20bc0077003b0022c20c4008b08350022c3224008b066b0022c19ec008b08450022c0964008b09970022c333c008b0dab0022c0504008b02490022c38ec008b0db50022c0cd4008b08ab0022c39040c01003b8623800ee1056003b8413800ee1046003b840f800ee10ea003b8829800ee0c0e003b85d9800ee103a003b8410800ee104a003b8414800ee113e003b8436800ee0b16003b882d800ee0c26003b8308800ee1082003b82fe800ee1ce6003b877d800ee1c56003b8793800ee1dfe003b841c800ee178a003b844e800ee2132003b8020800ee0116003b86a9800ee151a003b8026800ee20be003b8845800ee20a2003b8022800ee0092003b8472800ee00760bf28045c181c01170bb30045c2074011708210045c2094011708290045c227c0117086d0045c162c0117105b0045c184c011706110045c2104011704c10045c04ec011700b70045c1f5c011710cb0045c096c011706010045c0cd41c75004d882980136178a004d854680136011a004d8017823920083006f0020c01ac0083105f0020c422c20a100258623800961056002584138009610460025840f8009610ea002580068009620a6002585d98009610ee002583038009600060025883280096103a0025841080096104a0025841480096113e00258436800960b160025882d800960c26002583088009610820025826080096098e0025841b8009610de0025851f800961ce60025877d800961c5600258793800961dfe0025804880096107a0025841c80096100a0025880d80096178a0025844e8009621320025881180096181e0025805b800960022002582598009600de002580358009620be00258828800960dfa002580128010609520041815280106054200418547801060e9e0041880880106095a0041813f8010614ae0041820b801061f42004182008010604ee09ea8012c1bf4004b07250012c162c004b0c470012c2ecc004b081d0012c2084004b0efb0012c408c004b105b0012c3bfc004b089d0012c38ac004b0e730012c2094004b08290012c20ac004b0bab0012c298c004b07b10012c24ec004b049b0012c09dc004b02690012c0a54004b06010012c3e84004b08490012c204c004b10110012c022c004b03d70012c055c004b03f50012c2cfc004b07550012c00ec10d5001185eb80046151a001185458004617e60011802680046007608e48006c2ecc001b0c470006c20ac001b08270006c208c001b08770006c181c001b081f0006c21d4001b00030006c4194001b081d0006c2084001b08250006c20a4001b089f0006c21b4001b0be50006c162c001b105b0006c184c001b06110006c2104001b04c10006c131c001b10a50006c0ab4001b03810006c0e3c001b0e730006c3bec001b0e2b0006c3c9c001b0eff0006c20f4001b08390006c24f4001b086f0006c2474001b082f0006c216c001b089d0006c4264001b07bf0006c310c001b0c0f0006c0504001b02470006c35b4001b06150006c0034002307d70008c04c40023025b0008c19cc00230e3b0008c0cd40c01000d842080036113a000d884c80036181e000d807b80036048e000d881e8003617ca000d825980036139a000d80068004620a20011803b8004620be001183928004600220025815e80096173a002581198009615a6002585488009609d60025810b8009609e60025812d80096108a0025871d800961cce0025821e82ca2002304ad0008c212c002310110008c2ba4002300a30008c09a4002307690008c1d8c002309090008c284c002310af0008c1c540023071d0008c13cc1435000d8256800360562000d815a800361096000d85ce800360146000d81198200a00070bb30001c2074000708210001c2094000708290001c227c0007086d0001c162c0007105b0001c184c000706110001c210400070c470001c20ac000708270001c208c0007081f0001c21d4000704c10001c131c000704a30001c000c001b105f0006c0034002306070008c0044004b00250020c414c008310a50020c3bec00830e2b0020c3bfc0083083d0020c20e400830f170020c301c008307bf0020c40cc008300410058c12cc016300790058c4144016306fd0058c037c016308770058c28a4016300dd0058c02c401d300e70074c03dc01d30a950074c127c01d300e10074c21bc01d3091d0074c03a401df02ad0077c34a401df09cd0077c0ac42021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x825001dc20a40077089f001dc21b400770c47001dc20ac00770827001dc208c00770877001dc003400770879001dc20cc00770f27001dc3bfc00770839001dc3bec0077089d001dc426400770025001dc039c007700b7001dc207c00770875001dc000c00771065001dc20f400771023001dc38ac00770e73001dc181c00770bab001dc414c00770a53001dc294400770bc5001dc0da400770d55001dc417c00770045001dc204c007708e5001dc00ec009302690024c136c009300950024c0124009b04a90026c00f4009b006d0026c21ac009b0a8b0026c0efc009b04b30026c01ac009b09c70026c4144009b0af70026c0ba414c10049879a80126151e0049810a80126009e0bf28022c2f14008b0d550022c417c008b06210022c00e4008b00d30022c2a3c008b006b0022c12b4008b0e390828400ee0c26003b8308800ee1082003b85d9800ee103a003b8410800ee104a003b8414800ee113e003b8436800ee188e003b8419800ee1e4e003b8455800ee09be003b8048800ee1bae003b8415800ee104e003b8411800ee103e003b843a800ee10f2003b82c5800ee20b6003b841c800ee1dfe003b843b800ee1df6003b844e800ee0c0e003b8739800ee1c56003b85e2800ee0982003b884c800ee004a003b805b800ee1aaa003b882f800ee0312003b8073800ee0282003b841e800ee2046003b8409800ee11ca003b836c800ee04d2003b81e0800ee014e003b80b9800ee15e6003b801d80116008a) (ReplayFast.packedGroup 1 0x7704c7001dc130400770613001dc184400770841001dc162c0077105b001dc2ecc0077081d001dc20840077))))
def a11 : List (Nat × Nat) := [(1,0x38017e0b10560180058011), (6,0xe006002fc16e0b105702b00c002c), (8,0xd5e55408f03800c005e02a013c07c03b010007c01c004), (18,0x3ab1c0caa812e037019007c03701800bc01c004), (29,0xe006002fc1620ae05602780c002c), (32,0x5d005d82dc124091042010404201f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39801c800f600da003d84cc800f611ca003d8276800f601460920801dc180400770bb3001dc311c0077082b001dc209c00770823001dc21e40077066d001dc21dc00770089001dc207400770821001dc22e400770f27001dc209400770829001dc227c0077086d001dc184c00770611001dc2104007708a9001dc3c94007704c7001dc3bfc0077058b001dc416c00770efb001dc227400770c11001dc081400770f1f001dc0624007700e7001dc02e400770091001dc38ac00770e73001dc13d400770be5001dc207c00770875001dc2eac0077082f001dc310c00770dbd001dc094c00770845001dc1854007707a5001dc00ec007b036f001ec414c007b003d0026c0844009b0b590026c197c01b1003d8454800f6104a003d8414800f61156003d86eb800f6009a003d8275800f608be003d879a800f6007a086a8026c299c009b0a250026c2124009b04dd0026c324c009b0a110026c1b14009b015f00c1400ee0f4a003b8410800ee104a003b8414800ee113e003b8436800ee17ca003b8417800ee188e003b8793800ee1ce6003b827b800ee1056003b8413800ee10de003b87b3800ee09d6003b8109800ee0422003b8533800ee17e6003b8455800ee1f42003b8269800ee09be003b8573824c200230c470008c2ecc0023081d0008c2084002308b90008c3c9c002308250008c20a40023089f0008c21b4002306130008c1844002308410008c183c002308a90008c3c94002306010008c131c00230eff0008c162c0023105b0008c3bec0023089d0008c3044002302050008c3c7c002300f70008c091c002300b70008c024400230e2b0008c39cc00230be50008c20ac002308270008c208c0023081f0008c21d4002303750008c0dac002303770008c414c0023086f0008c20bc00230bc50008c004400770b31001dc095c00770615001dc2114007707a5001dc00ec009b04db0026c0784009b0a890026c1384009b0a1d0026c13b4009b07bb0026c13ac009b0a670026c27041449003b83d2800ee0122003b8793800ee1156003b86eb800ee014a003b8118800ee08c2003b8490800ee14ce003b8256800ee00a6003b87d0800ee1a9e10508006c311c001b082b0006c209c001b08230006c207c001b08750006c000c001b10650006c2ecc001b081d0006c2084001b08250006c20a4001b089f0006c21b4001b0be50006c184c001b06110006c2104001b04c10006c131c001b06070006c003400770327001dc0c7c00770035001dc183c00770601001dc3bec00770f27001dc024400770839001dc3c9400770673001dc2bb40077003b0026c0e34009b037f0026c20bc009b086f0026c096c009b08b30026c081c1d0d003b801a800ee1766003b840e800ee1042003b8623800ee1072003b8792800ee1e4e003b8412800ee1052003b844f800ee10da003b8309800ee0c22003b8420800ee1152003b8739800ee0c0e003b85f2800ee1056003b8413800ee1046003b8263800ee10f2003b801d80136105e004d86218013604b6004d874380136049a004d854880136190e004d8549801361156004d810980136045e0bf2801dc2ecc00770c47001dc20ac00770827001dc208c00770879001dc00d40077081d001dc208400770839001dc3c9400770f27001dc209400770829001dc227c0077086d001dc184c00770611001dc2104007708a9001dc3bfc00770e2b001dc3bec00770e73001dc181c00770be5001dc162c0077105b001dc207c00770875001dc131c00770387001dc0e440077086f001dc247400770d05001dc414c00770da7001dc2f1400770893001dc21140077003b0026c04ec009b02070026c3554009b00110026c3c7c009b105f0026c01ac009b025f0026c1cbc009b10510026c1854009b06fd0026c1cfc009b07a5038f400ee0c0e003b8623800ee1056003b8413800ee1046003b840f800ee10ea003b85a3800ee1f62003b812f800ee00de003b8035800ee0c2a003b882f800ee20a2003b83d2800ee0e5e003b837e800ee0e7e071e8006c181c001b0c470006c20ac001b08270006c208c001b081f0006c21d4001b00030006c4194001b0bb30006c2074001b08210006c2094001b08290006c227c001b086d0006c2f94001b058b0006c416c001b06130006c1844001b08410006c1304001b04c70006c21dc001b000d001dc20cc00770879001dc39cc00770efb001dc38ac00770f27001dc3bfc00770091001dc20f400770839001dc19ac0077089d001dc426400771023001dc009400770141001dc039c007700f7001dc06240077003b0026c1efc009b00450026c01340117086f0045c247401170a4f0045c1964011710af0045c13c40117101b0045c13cc0117004f0045c0224011700950045c024c011706010045c22ac011708e50045c0cd4011701730045c2e5c0117060f0045c2fcc01170f250045c3ebc0117090100c14013e0cd6004f84198013e1af2004f87b38013e0952004f82758013e139a004f84cc8013e095a004f827682e0a009b0c470026c2ecc009b081d0026c2084009b08330026c38ac009b058b0026c184c009b07bf0026c131c009b04c10026c1844009b08410026c416c009b08250026c20a4009b089f0026c21b4009b082b0026c209c009b08230026c21dc009b08790026c3c9c009b0eff0026c3bec009b089d0026c4264009b00250026c039c009b00b90026c0814009b02470026c207c009b08750026c000c009b10650026c408c009b066b0026c0244009b0e730026c13dc009b0be50026c2eac009b02c30026c0e24009b082f0026c310c009b09cd0026c12a4009b00490026c38ec009b02990026c0cd4009b06010026c0224009b0f350026c036c009b02130026c0844009b020b0026c197c009b086b0026c375c009b08450026c35c4009b0a9d0026c1d64009b03bd0026c4334009b060b0026c126c13e5004987938012621320049827a8012604b60049879280126124e004985488012619ee00498361822aa008b04b30022c0b1c008b0fb10022c1a0c20a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x384158000e104e000384118000e103e000382608000e098e0003843a8000e1766000383098000e0c22000382c58000e103a000384208000e20b6000384108000e104a000384148000e113e000384368000e17ca000380018003620ca000d80068004606620011819180046066e0011814b800461172001181ce800460736001181cb800460726001183008004610ee00118307800461ce60011877d800461c5600118793800461dfe001180488004610760011841f8004611520011844e800461822001180738004601ee00118008800e610f200398044800e60cda0039801d800e609e2003981b8800e6100a0039880d800e606fa00398437800e620a60039832c800e61ece0039806d800e609d6) (ReplayFast.packedGroup 2 0x1cc20ac00730827001cc208c0073081f001cc206400730873001cc003410f1002d8238800b608ea0fbc8013c1d74004f0757080440046004e0011870980046005a0011827e8215a001b06510006c027c001b04f50006c3fbc001b08f90006c30cc001b00b906b84000e188e))))
def a12 : List (Nat × Nat) := [(1,0x1c00bf05882b00c002c), (6,0x1ac0cba1c503700f807603701800bc05a029), (8,0x2c0027812409002780bc01e004), (19,0x1ee0d70608280132094), (22,0x7f83ec1b60bc05d028013a094), (28,0x3581974ba21c505b02a00dc03e01d80c005e02d), (34,0xba0140060028413e09102080f806e030), (36,0x3ab1c0cd6065d0e285f82e007f038817809e04101f00c005e00e), (39,0x76b09d04d82000ee06f02d814009f04701f808203e01e00ec06e026)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117839d8045e0e7a01178750804361f2a010d87c583882019b00c70066c20e4019b072b0066c20ec019b04f70066c1d34019b06d70066c1d14019b07810066c1de4019b07ff0066c3ccc019b03a50066c1cec019b03a70066c0e8c019b03950066c0324019b10470066c3a84019b0e210066c3e541f1500c983f1803260fc200c984c1803260b6a00c983d682e6a018f08390063c1cac018f083b0063c13dc018f09830063c1d24018f04c10063c3b8c018f00c70064c1dac019300910064c3c4c019307ff0064c2084019307390064c0e9c0193081d0064c3b6c01930fe10064c2ecc019308090064c39d4019300c90066c1f2c019b0d070066c2bec019b0451048f4031e098200c7841c8031e0e5600c7841d8031e09ee00c784c18031e0e9a00c780668031e092600c787958031e10ca00c784128031e104200c7840e8031e021a00c7808a8031e12be00c782848031e207e00c780638045e1d22011787458045e1656011785d98045e07ce011784dd8045e0e060ede808ac124c022b072b008ac3b8c022b04c1008ac1d34022b06d7008ac1d14022b0115008bc3b6c022f103f008bc3a44022f0b23008bc10140e850115874b80456092601158395804560e920115836b804560e8a0115864d80456195a011583a180456142a10868086c260c021b08650086c2094021b08210086c2074021b04c10086c20e4021b083b0086c13dc021b074d0086c1b5c021b07450086c1f64021b0fc50086c3f84021b00cb0086c40fc021b07390086c1424021b0b190086c3b040e8500cd841d80336019a010d83ec804361f12010d808683b72019b00cd008ac20ec022b0839008ac1cac022b0ee3008ac1d34022b0749008ac1b6c022b0111008ac0434022b0eb7008ac03bc022b1019008ac0a34022b0801008ac3b4c022b03fb008ac0b74022b07c3008ac403c022b080b008ac1e7c07dd010d8066804361072010d839c80436160a010c8088c13040223074d0088c3acc02230ecf0088c0bd4022307390088c2ddc0223100f0088c10dc022302dd03e240336107600cd841c803360e5600cd877180336098200cd827b803360e9a00cd836e803360dae00cd83a28033601e200cd839c80336022200cd83b880336019a011583ec8045616ee01158753804561c220115838180456204e01158462804560e86011587128045611d20115806f8045601ce0115816482542019b04c10066c1d34019b00cd008ac3b44022b0edd008ac171c022b1019008ac0a3411d90111841c80446107601118395804461dc601118078804460e7201118260804460226011183ec804461da20111808883b7202270ea70089c1c0c1721010d841d804361072010d8395804361dc6010d83a6804360e92010d836e804360e8a010d80868044e201e011380878044e022601158578804561da201158759804560f66011583ec804561e0e01158753804561d2e0115838180456086e011583fd804561c4a0115824380456012a01158656828520227083b0089c20e40227072b0089c3b8c0227010d0089c1d340227100f0089c043c022704c10089c1b74022706d70089c044402270edd0089c1f6402270ea70089c3804022707030089c26e4022708e904d9404460e9a011188078044610760111841c804460e56011187718044609820111827b804460e960111836e804460222011383ec8044e019a011382e38044e1d7a0113880c8044e051a011387708044e0ffa011384428044e0f1e03ee8088c1d34022307450088c3a9c02230e010088c1c0c022302dd07ee4043e0dba010f85798043e1d9e010f87c48043e01de010f816e8043e08ae08008086c20ec021b08390086c1cac021b0ee30086c13dc021b07490086c1b6c021b07710086c1e64021b079f0086c1e74021b0f070086c24ac021b010d0087c3adc021f0ecf0087c3e24021f00ef0087c0a34021f0ed30087c0fec021f07c30087c202c07dd010d836e804360dae010d83a28043605ea010d8768804361d66010d83ec804361ca6010d8381804361c4a07428078c1d3401e30eb70078c3b3c01e30f890078c03bc01e310190078c0a34162900ef82e3803be019205868074c130401d306dd0074c1b5c01d307450074c26c401d30c410074c231401d307910074c1d0c01d308e90074c0a4c01d30e250074c37bc01d30ed103ec4039e025200e7808c8039e0e2600e787718039e024600e782608039e0e8a00e783bf8039e15ca00e7838d8039e0e2e00e784c18039e105600e784138039e104600e7840f8039e103600e783a68039e0e9200e7836b8039e01be00e784a88039e1e4200e781698039e076200e787598039e1d9e00e7876e8039e1d8e00e783ec8039e1c0200e783a18039e1c0e00e7876a8039e09d600e7825b8039e05ba00e7816d8039e201e00e7857d8039e1d9200e7817a8039e208200e787cd8039e0cb200e7806c8039e136200e7858a8039e028600e780718039e0f2600e782508039e13aa00e7826b8039e1aaa00e7868d8039e0aee00e7865b815c201bf0495065140376096600dd84a883e2a016f0325005bc124c140500b1837d802c60df200b183d9802c606da03628053c1a14014f02550053c2cbc014f022b0053c0944155900a381ef8028e07b203ee804ac1cac012b0487004ac116c1445009380d78024e00860093810e8024e13260b5a8046c37d4011b0dc5083c401e600fe0079803c841e2011701df0045c098c0117020d0045c067c141d00698003801a60066006980d08292a00cb00910032c38ac00cb0efb0032c41dc00cb03eb0032c0fb400cb0fa10032c0f5400cb03d70032c403c00cb03c108084014e0122005387158014e1df60053827b8014e204a0053847d8014e20ee005381f58014e07da005387d08014e07aa005381eb8014e201e005381e084042009b01ed0613400f609e6003d85f2800f609e2003d812d800f604aa003d812c800f6149e003d871d800f6105a003d8422800f60f4a0a68801dc3c5c00770069001dc005c00770cd1001dc019414f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1298807804a6133e012983c982902024707a50091c0334024708390091c1cac024704f70091c1d340247074b0091c1b74024707450091c277c02470a250091c0474024707c30091c0f24024703c50091c28340247099f0091c2904024707930091c403c024708850091c1e240247045b03fb404760f4a011d85128047613be011d83a5804760e92011d836b804760e8a011d83a180476142a011d8157804760232011d83c6804761c52011d83c48047608b6011d851a8047613f6011d856e8047607be011d81ec80fca023306d7008cc1d1402330743008cc24c40233074d008cc1d24023306db008cc403c0233080b008cc0f5402330793008cc11bc02330797008cc2904023303df03fb4045e074a) (ReplayFast.packedGroup 2 0x4ae1eca012b8095804c60aa2013182b3804c6122e01318023804c61fc60131813382b7a0257067b0095c1f3402570ce30095c1964025702670095c03ac025705590095c4184025700f30668404a60f4a012983a6804a60e96012983a2804a60f860129821a804a6141a))))
def a13 : List (Nat × Nat) := [(29,0x6b032e87140bc04f01f00ec06002d00f807402200e), (30,0xe060eb06002fc16c0ae04081fc0e4041), (38,0x9601ac09a03c01800b4048011), (41,0xd6065d0e283c81e20de067824811c04e), (50,0x1ac0cba1c507903b81bc0d0067824811c04e), (52,0x4600ae049010007c032011), (60,0x17401b80c10460104042011), (69,0x5e00f2071033815c092041), (70,0xba0554088037018208c04201c40a0049018008002200e), (73,0x8882000f20710248080032008), (74,0x1fe0f9074039c1b00c1), (81,0x77037419e0cd063031411c04e), (83,0x3f81f40ec07402f017008203b), (88,0x3e81820bc05d82bc126041), (91,0x3e41e20ee07603a01820af), (99,0x1c507c824c09c031), (100,0x1c5072833812604e), (102,0x1c507c839412604e), (110,0x3f01c00bc04f024c082021), (111,0x3e41c20c105f02e016009d), (115,0x1f80f5078031418209e04e824c082031), (116,0x7c83c01d60e4062830417c0bc05682a81480a104e024c082031), (119,0x3c019c0ac0498138082031), (120,0xf007202f81580aa0498138082031), (134,0xfc07c83c018209e04e024c082030), (135,0x1e00ea07382f81580ab0498138082031), (136,0x1f20f007203041560a90498240082031), (137,0x1f20f007503901780b005682a8152093), (138,0x18d01f20f107203141820a90498244082031), (139,0xf9078033c1820be05e824c082030), (140,0x8003f41e80e6072038019e0c806282f012604e), (142,0x8003f41f20e8072038019e0c806282f01700b0050827812604e), (145,0x38a10007e83e41d00e006782f01600a104f027012604e), (148,0xe284001fa0f907483901c00c906082f0138093), (149,0x3d81c00ba05c02d814c09e04e024c0f407102f017008203b01800a804000e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159827a8056613060159841580566104e015984118056620fa0159848d805661032015981fd8056605160159840e8056610ee015984f48056610420159824f80566050a01598412805661e4e0159861980566123201598414805661e22015986f9805661e5a0159804f80566195601598101827e2023b0e21008ec13dc023b06d7008ec1d14023b07e9008ec3dfc023b011d00acc1d0c02b30e4900acc043402b309a1048d404760e96011d83a2804760f86011d87ac804760826011d86f48047607fa011d829f804761816011d803782df2022f083b008bc20e4022f001b008bc0e7c022f04c7008bc0334022f00c7008bc1cac022f04f7008bc260c022f07cd008bc1d24022f06d7008bc1d14022f04ef008bc1e94022f0117008ec1fa4023b0f7f008ec3e0c023b011d00acc1d0c02b30f8100acc216402b3106700acc14fc02b30a6700acc1fb402b3041300acc0ff402b30f5300acc209402b3067500acc01dc02b3048100acc2bec02b309e500acc13b402b3082100acc170c02b307cb00acc135c02b30f4100acc096c02b301f7057040476072a011d81cf804760e96011d8498804760836011d852080476101e011d82228047615ce011d81b683e1a022f0839008bc1cac022f0f33008bc1e94022f001b008bc0334022f04f7008bc1d24022f06d7008bc1d14022f0117008ec047402b3074300acc056402bb0f9100aec2bb402bb043700aec3a5c02bb0a1504ef4056609ee0159841d805661072015981ca805660f4a0159836b80566019a015983a280566023a015983a180566126201598395805661c52015983b8805661e66015981cf805660e96015983a4805660262015987c78056608b6015983c48056615ce015981b78056606da015984fd80566130a08d28098c3a141d5d011d841c804760e56011d827b804760f860158808bc20e4022f072b008bc3ccc022f07a5008bc20ec022f0395008bc0e7c022f00cd008bc13dc022f074d008bc1d2c022f0749008bc1bd4022f06f9008bc403c022f0119008bc056c022f07c3008bc299c022f0fc9008bc055c022f0a47008bc0364022f0afb008bc0dd4022f0373008bc0cfc022f09fb008bc03cc022f0e77008bc2614022f106d008bc2874022f0797008bc0fa4022f03c301f6403ce0e5600f3836b803ce0e8a00f38582803ce15da00f3875a803ce11e60a34806cc1cac01b30f33006cc1e9401b3074d006cc1b7401b306db006cc1b5c01b30745006cc0dec01b30ad5006cc120401b30aef006cc287401b3106d006cc2bb401b309ab006cc3ad401b308f3051a4006e019a001b80638006e1072001b83958006e1076001b827b8006e0e9a001b808b8006e0766001b82598006e1c42001b83d28006e1e66001b80988006e01e6001b86528006e126a001b81648006e023a001b83e18006e02b2001b88078006e02b6001b800d8036615fe00d9859680366078e00d981e5803660f9e00d980ae8036620da00d98237828720037083b000dc20e4003700c7000dc045c0037072b000dc0ecc003704b3000dc3884003707a5000dc1d34003700cd000dc13dc00370131000dc03cc00370935000dc0b240037011d000dc1f0c00370159000dc403c0037015b000dc3da400370a67000dc13ac003704c9000dc3294003706db000dc1b5c003704d1000dc0f24003703c5000dc0f3c0037015d000dc406c00370ad5000dc11bc00370cb1000dc0fbc003703f3000dc3d940037099f000dc2874003704a1000dc2614003704d7000dc135400371031000dc41b4003704b7000dc006c01b30571006cc257401b30cf502d34006e1eca001b833d8006e0f9a001b800d803660cb200d9806c8057e0286015f80998057e04ce015f868a8057e19ea1060800dc168400370937000dc385400370583000dc06440037001b00afc099c17b5015d83a5805760e92015d84fd805760fee015d81f88057608aa098480adc1e5402b7079b050e4056614ce015983a5805660dba015983b8805661c520159821a8056608b6015983c480566110a015984ef80566079207f6808ec1e94023b0119008ec047402b304370757403ce107600f3841c803ce018e00f3808b803ce0e5600f381d9803ce096600f38710803ce026200f383d2803ce019a00f3827b803ce0e9200f383a2803ce01e6015981668056602ae015983e18056602320159850a805661d5e0159821b82bfa02af04f700abc20e402af015500abc1e9402af00cd00abc1cac02af074d00abc1d2c02af06dd00abc1b5c02af074500abc1d0c02af0a0d00abc299c02af012900abc290402af09df00abc1e4c02af03c900abc0f1402af100f00abc221402af045b00abc1e240fed015583d280556133e015584988252a026307a50098c0334026308390098c1cac026304f70098c1b5c026307450098c04c402ab0f5300aac24c40e850131841c804c60e56013181d9804c605b2013183d2804c6019a0131841d804c609ee013183a6804c60dae013183a2804c6024601318095804c6201e013183c9804c60f2e013183cd804c614820131820d804c6085601318218804c6085e013183a1804c607e6013181e382bfa025707e90095c1e940257072b0095c1b6c025706d70095c1d14025707710095c1fb402570eb10095c1d0c025709dd0095c2b7402570f870095c10dc025702dd051a4048e2036012382378048e19760123822d8403a01e708390079c1cac01e700c70079c20ec01e701170079c0ecc01e704b30079c388401e70f330079c1e9401e700cd0079c13dc01e706d70079c1d1401e701230079c04a401e707430079c046401e709310079c10dc01e70b570079c38a401e707830079c1e1401e707870079c13b401e707cf0079c3abc01e70add0079c113c01e702d70079c135401e700a30079c0f9401e703df0079c0f6401e704a10079c261401e709b50079c1fdc01e703f30079c12ec01e702f30079c3d8401e704d70079c19ec01e70f650079c04ac01e7055b0079c15c401e705a70079c011c01e70cd10079c03cc1705) (ReplayFast.packedGroup 3 0x4cb00aec045c02bb039500aec031c02bb0e2100aec033402bb011d00aec037402bb036f00aec3ab402bb037500aec3a7c02bb095100aec13dc02bb03fb00aec0a2c02bb07b100aec27a402bb07d900aec3c6c02bb049f00aec02b402bb082100aec209402bb015d0788402b6103a00ad85d3802b6174a00ad85d9802b61a5600ad805682c1a02bb098300aec209402bb0c3300aec20a402bb01e900aec30d402bb0b8100aec25ec02bb007d00aec065c02bb098d00aec32840a99015982658056610720159800d8056610760159808b80566072a01598063805661c420159806680566073e0159808e8056601ba015981b7805661d5a015981be805661d3e015984a8805661ea2015983958056609ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37d00acc0dd402b3094500acc057402b3028b00acc056402bf074300afc100402bf0e0f00afc232402bf08e100afc26bc02bf03d100afc277c02bf0a2300afc1c6c02bf0afb00afc1dc402bf0af105c8405760a16015d803e813ea02b306f700acc20ec02b3083900acc006c02b3039f00acc1bd402b3072b00acc056402bb0a1300aec126c02bb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x83b000dc13dc00370749000dc1b74003706d7000dc1d140037001b008bc0e7c022f0395008bc045c02b30e2100acc047402b300dd00acc254402b30e9f00acc0dbc02b3) (ReplayFast.packedGroup 0 0x3700cd000dc031c00370839000dc1cac0037))))))
def a14 : List (Nat × Nat) := [(13,0xe284001f20f006782c012604e), (86,0x31a02d815c0ac01d80a4018008), (108,0x10007f83f41f20f707303901c00cc062830417e0bc058026012608d), (121,0x3e41c80cc06283041600a60528274126091), (142,0x1c508003f01f20f0072038419e0c1050024c082030), (145,0xff07e83ec1f20f2072038419e0be), (149,0x4001fc0fd07d83e41ce0e407083141820bc058024c120041), (152,0x8003e41e80f0070032018a0b80540280126090), (170,0x2000fd07d03e41c00c506082f0138093), (171,0x7142000fd07c838019e0cc05e027012604e), (173,0x2000fd07a03ac1960bc), (174,0x3801380930480104042010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3300acc056402bf074300afc104c02bf0f5300afc2cb402bf012300afc1f3c02bf0f3900afc0c6c1bcd015981ce8056607460159837d805660df2015981fb80566083601598526805661482015984078056615ba0159853280566088a0159880180566063a015983ef805660f6603648095c20e40257083b0095c031c025700a50095c006c0257039d0095c0e8c0257092f0095c03340257072b0095c13dc025709830095c1d340257074b0095c1d24025706f70095c1be4025708650095c2094025708210095c2074025708190095c04ac02b307e900acc3dfc02b305bb00acc392402b3107d00acc388402b307a500acc3ccc02b3041b00acc3ca402b30a4100acc2b7402b3044500acc0f8402b3031d00acc0bbc02b3100f00acc293402b30f4900acc289402b3045b00acc273c13f9012b841c804ae1076012b8063804ae014a012b800d804ae0746012b8497804ae0e56012b827b804ae0dba012b837a804ae0dae012b837c804ae0256015987248056612a201598523805661e6601598181805661e5209aa8095c1714025708390095c20ec025700c70095c02940257001b0095c0e8c0257092f0095c03340257072b0095c13dc025705570095c01f402570e210095c1e9402570f330095c055402570f290095c045c025707c30095c3e4c0261011783a58045e0e8a011785068045e1482011781828045e0f2609a8807bc13dc01ef04f5007bc243c01ef0149070e40296092a00a581d080296091600a5824380296076200a581d38029612a200a580868029612aa00a58750802961cae0946800dc20e40037083b000dc260c0037001b0052c2194014b08250052c2084014b081d0052c2064014b01170052c04ac014b0e490052c155c014b00a5007bc01f401ef107d007bc1fa40b8900a5841d80296003600a5808b80296107200a58095802961c9200a582ab802960d0600a5806680296175e00a5861a8029609ea00a5827b80296099600a5870e80296029200a5842e80296028e00a580a5802960b8e00a58063802960e5600a583a6802960e9600a583a4802960e8a00a58710802960e7a00a583d280296126200a581d98029609da00a5826380296014a00f782e7803de1bda00f7812d803de01ee0159857380566088a01598520805660836015982e28056617f20159870182a4201ef04c7007bc2ebc01ef0839007bc20ec01ef036f007bc0dac01ef056d007bc168c01ef0e89007bc19ac15c100a582638029609da00a582be80296130600a5843280296104a00a5841080296103a00a5840c80296204200a5840a802960e9a00a582e480296108200a583958029606f600a581be8029606e200a5873f8029608de00a585c6802960ada00a58756802960cb200a58427802961d3200a5866680296014a00f7807b803aa025701170095c1f0c0257001b0095c171c025700cd0095c031c025708390095c1cac0257083b0095c13dc0257074d0095c1d2c025707490095c12cc025703a50095c0e7c02570e210095c1e94025709310095c04ac02b3046f00acc422402b3100f00acc116c02b3099100acc289402b309d700acc10dc02b3042d00acc3abc02b302cd0443404ae09ee012b841d804ae1072012b81d2804ae0f4a012b8498804ae09da012b81cf804ae0966012b827a804ae0996012b870e804ae0292012b80a3804ae1306012b8432804ae104a012b8410804ae175e012b8066804ae018e012b8395804ae0e9a012b82e7804ae1bda012b80ac804ae0b8a012b816c804ae0836012b80958057e1482015f82228403a02b3025b00acc1d2c02b3074900acc1bec02b306f700acc1d1402b30bf900acc380c02b30a9100acc2ac402b3010500acc13ac19390117800d8045e0b8e011780668045e018e0117841c8045e0e560117841d8045e09ee011784c18045e0e9a011783a58045e0dae011783a28045e0e86011785cd8045e1efe011784878045e0b8a011781338045e03220117808b805660966015981d2805661c42015983d28056614ce015980ac8057e02aa015f82ab8057e141a015f80948057e037e015f85208057e13be015f82708057e0f26015f82688057e201e015f85508057e08b6015f81048057e1bda0a8480acc20e402b3072b00acc13dc02b306d700acc033402b3074500acc1d0c02b307a500acc299c02b304eb00acc20ec02b3039f00acc0e9402b304b300acc260c02b30b9b00acc3dfc02b305c500acc064402b3026700acc13d402b3014f00acc053402b3090f00acc15f402b3086500acc209402b3082100acc207402b3081900acc408402b3081500acc2ebc02b304af00acc24d402b302c900acc25f402b3054100acc15b402b30f0f00acc385c02b30e9d00acc056402bf0f6100afc39fc02bf003100afc355402bf00e306b140566175e0159870b805660e9a015982e7805661bda0159873e82a4a022f001b008bc171c022f0983008bc2e6c022f083b008bc20e4022f0f7f008bc1714022f0191008bc099c022f090f008bc13dc022f06d7008bc0334022f0745008bc1d0c022f00c7008bc1cac022f074d008bc1bd4022f06f9008bc2dbc022f0541008bc020c022f0e21008bc1cf4022f07a5008bc3ccc022f03b3008bc299c022f04c7008bc13ac022f011700acc291c02b3049f00acc036402b300f300acc142402b30e7700acc2ddc02b3030700acc1f6402b30a1d00acc39b402b304ed00acc120402b3024100acc173c02b30ded0557403660e5600d9836b803660e8a00d983a1803660f4a00d98533803660e7a00d983a480366067e00d983c68036601b20afa808bc20e4022f072b008bc13dc022f06d7008bc0334022f0745008bc1d0c022f07a5008bc299c022f04eb008bc131c022f073d008bc20ec022f0983008bc2e6c022f0f7f008bc1714022f0267008bc243c022f057d008bc2194022f0825008bc2084022f081d008bc2064022f1021008bc34ec022f00c7008bc1d34022f0155008bc155c022f04ed008bc1204022f0e6b008bc173c022f0ded008bc0924155d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6dd008ec26b4023b0e85008ec124c023b0749008ec1f0c023b0be9008ec2854023b0967008ec403c023b0095008ec288c023b0a01008ec1e2c023b03db03fb4006e019a001b80638006e1072001b841d8006e014a001b800d80476125e011d81d180476073a011d8095804761d42011d808e804c60262015784a8804320263083b0098c20e4026300c70098c0334026300a50098c006c0263092f0098c04ac0263011d0098c0e8c0263072b0098c13dc026307a50098c3ccc02630f290098c0564026301570098c1f0c02630f930098405660dea0159837c80566148e01598181839da023b039d008ec0294023b072b008ec13dc023b074d008ec1d24023b06d7008ec1d14023b011d00acc1e9402b3) (ReplayFast.packedGroup 2 0x12b8339804ae0b7a012b8283804ae0b82012b82c2804ae0b2e012b82aa804ae04c2012b8328804ae002e0d98808ec0334023b001b008ec1d14023b04f7008ec1b5c023b08fb008ec1d34023b1025008ec20e4023b0337008ec24bc023b083b008ec0e8c023b032d008ec39dc023b074b008ec1cac023b0333008ec2bb4023b0f33008ec2224023b))))
def a15 : List (Nat × Nat) := [(13,0x1c507c83c012604e), (82,0x4041f20f0060824c082030), (108,0x2000fd07c83901c00cc062830417e0b0053826012608d), (123,0x1c5067024c0ca04e), (139,0x10007e83ec1e80f007203801980bc0588294138093), (142,0xe283e41c00cf06682c412604e), (149,0xfc070033015c0ac04e024c12004c02080ec052020), (172,0x6082f01620a50500274126090)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57d00afc260c02bf086500afc209402bf082100afc207402bf081900afc408402bf08f500afc020c02bf067500afc205402bf0baf00afc031c02bf072b00afc097402bf015f00b1c077402c701d700b1c058c02cf040900b3c3a3402cf0c4f00b3c254402cf091300b3c0b2402cf049f00b3c3a6c0ad90163821d8058e0e96016383a28058e0e92016382498058e1e56016385d78058e1216016385f28058e0e56016383a68058e1d22016387dd8058e207e016383c88058e0b32016388078058e1266016383c48058e0d0a01638594820b202c306d700b0c1d1402c3074300b0c10ec02c3049300b0c3cac02c305bb00b0c12bc02c3098300b0c219402c3082500b0c208402c3081d00b0c206402c305c500b0c1cac02c304cd00b0c064c02c3101500b0c142402c3097d00b0c386402c303cf00b0c329402c30f1d00b0c279c02c300d9051a4057e16f6015f80808057e099a015f80bb8057e202a015f826882a8a02030b7b0080c307402030fc70080c06c41a1900ff841c803fe015600ff839d803fe095e00ff841d803fe003600ff827b803fe092600ff808e803fe1e5600ff82e2803fe0afa00ff84c1803fe10ca00ff8412803fe104200ff840e803fe103200ff8810803fe11ea00ff8041803fe102a00ff83a5803fe0e8a00ff83a4803fe175e00ff8485803fe17ca00ff8063803fe0e5600ff827a803fe099600ff8450803fe1c3a00ff81cf803fe059200ff84be803fe035600ff80a3803fe029600ff8003803fe033200ff82b6803fe1d3a00ff870b803fe14fe00ff8021803fe03ae00ff85a6803fe192e00ff8657803fe04ba082e8055c20ec0157001b0055c13dc015708390055c124c0157011d0055c3cac015705c50055c15f4015709830055c2194015708250055c20840157081d0055c2064015710210055c23d4015700830055c19d40157074b0055c1d14015707490055c2ebc0157090b0055c2f94015700cd0055c031c0157072b0055c13d40157074d0055c23dc015706830055c02ac01ff00f9007fc3a4401ff07e7007fc40fc01ff082f007fc166401ff025d007fc24cc01ff0139007fc04dc01ff01dd007fc03fc02030e1d0080c2e6c020304c90080c3e9c02030a150080c421c0fb100ff8322803fe09ee00ff827a803fe029a00ff80df803fe180a00ff85bd803fe02f20fc6807cc1b5c01f30745007cc101401f3040903a1402ae107600ab800d802ae09ee00ab841c802ae092600ab808e802ae1e5600ab82be802ae130600ab8432802ae104a00ab8410802ae103a00ab840c802ae204200ab847b802ae0d0600ab82e2802ae11ea00ab8041802ae0cea00ab840a802ae019a00ab8063802ae0e5600ab8627802ae015600f9839c803e6025600f982e6803e604c200f98098803e6026600f98263803e6076600f984ec803e6020200f985c6803e602ae00f9807c803fe01fe015f86578173a02af06fb00abc1be402af0ead00abc0bcc06c90101826380406097e010180808055e195e09468098c19140263083b0098c020c026306750098c13dc026304f50098c04e4026301370098c359c026308e3070e404ae0e72012b825e804ae0926012b83a6804ae0e96012b83a2804ae0896012b83d2804ae1482012b8746804ae141a012b81f28410a0157001b0055c13dc015708390055c124c0157011d0055c3cac015705090055c155c01570baf0055c30d401570be50055c1714015700cd0055c031c0157074d0055c161c015700ab0095c20b40257073d0095c3a34025701550095c04ac0263103f0748404ae0036012b827b804ae019a012b841c804ae0926012b808e804ae1e56012b85d7804ae186a012b85f2804ae018e012b82e2804ae0a12012b82c3804ae0156012b8416804ae1d1a012b8395804ae1306012b85c6804ae0256013183ec804c6087a01318594804c613c2013184f1804c60f26013183f3804c60f120a448055c005c015706450055c20ec015700830055c13dc015704f50055c098401570abd0055c01640157005b0055c02ac026302370098c32a402630db7070e404ae0036012b827b804ae1072012b8249804ae023a012b8795804ae0b0e012b8284804ae0b8a012b841d804ae0106012b833a804ae0afa012b84c1804ae10ca012b8412804ae1042012b840e804ae1032012b8810804ae102a012b83a6804ae0b92012b8420804ae175e012b861a804ae01ee012b8066804ae018e012b8395804ae09ea012b836b804ae0972012b8002804ae0ca2012b8576804ae1e32012b86e0804ae1e66012b854e804ae1e7a012b82e6804ae01360acc808ec006c023b00c7008ec20e4023b072b008ec20ec023b04f7008ec260c023b06f7008ec1be4023b092f008ec0e8c023b039d008ec0ccc023b032d008ec0cdc023b0325008ec3d1c023b07d9008ec3a14023b0e77008ec379c023b09cf008ec246c023b011d0095c161c025705090095c2e34025705410095c155c025705a30095c15b402570017017b404761072011d8395804761076011d81d1804760df6011d837a80476019a011d800d804760666011d836b80476065a011d8576804760e3e011d8274804761e66011d819b80476125e011d873b8047609ee011d8742804761236011d81ce804760df2011d837b804761e8e011d84e780476064a011d86f3804760fd6011d8756804760fb2011d824980476018e011d827a804760f9a011d83a6804760e8a011d88128047611f6011d808e804ae0e86012b821d804ae1402012b8270804ae136e012b83ca804ae07da012b826b804ae0256013180988055e0ab20157868a8055e0baa015782c58055e0b36015783228055e038a0ff28098c260c0263082b0098c209c026308230098c3bb402630eb90098c246c0263013100abc157c02af054f00abc154402af053500abc13ec02af026100abc06f419dd013180988055e04c20157877e8055e0b56015782a48055e0a260157800c8231a026301bf0098c19cc026307cd0098c04cc02630fdf0098c04e4026310690098c355c0a71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14d8595805360f8a014d82b6805361b2e014d827180536207e014d825b805361d3a014d864a8166201ff06f7007fc1bd401ff0415007fc27c401ff03cd03e8402ae003600ab827b802ae107200ab8249802ae023a00ab8795802ae019a00ab8395802ae0e9a00ab836e802ae0dae00ab83a2802ae015600ff839d803fe01fe014d83a180536029a015f82e78057e0fce015f85ec8057e1d82015f87e08057e1d1a015f81e48057e1226015f86f08057e1356015f82218403a029b04f700a6c20e4029b00cd00a6c006c029b011d00a6c02ac029b00ff00a6c0584029b06d700a6c1d14029b074300a6c10ec029b04f500a6c124c029b0f2b00a6c16ec029b014d00afc1cec02bf083b00afc171402bf) (ReplayFast.packedGroup 2 0x14d82be805361306014d843280536104a014d841080536103a014d840c805362042014d840a80536189e014d8249805360e56014d83a6805360dee014d836d805360dea014d836b8053613e2014d849d805360936014d84e480536073e014d8166805360972014d821e80536200a))))
def a16 : List (Nat × Nat) := [(85,0x38a0f9070026012604e), (124,0x1e20e40688314126091), (127,0x10007c83c41920c505c02c0132093), (128,0x1abc2c009304001fc0c20540280134040019), (142,0x38a0f907002c412604e), (149,0x1fa0f907883901c00c506082b4138093), (152,0x38a141067024c0fa0610270074032011), (166,0x1f20f107603901b00ce064030416009904982400a004e02080c0040004), (171,0x17c0bc05782b412603a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783f48001e1efe0007800380026065a0009819980026064a000981d180026075a000981ce80026066e000983f5800261e8e000983ec800261bce0009873b8002614be0009848d800261d5a00098339800261de60009803b8002611f6000980af800261d2a0009841080026104a00098619800261dfe000984148002612160009868180026203e000980048058609f20161828180586126e016182808058600160161801880586011201618695805860cb2016180728036a00130eb90004c3bcc00130ead0004c246c0013000900b0c047402c3054d00b0c154402c3086300b0c153c02c30e9d072e404760ce6011d875680476029a011d80238047202bf06f900afc1bdc02bf0a5f00afc1d3402bf074900afc1b6c02bf074500afc2df402bf056b00afc108402bf0f3b0837405360f9a014d882e805360b02014d82c9805360aca014d80028053600620dce808ec3bcc023b0ead008ec260c023b082b008ec209c023b0823008ec207c023b07cd008ec0474029b001700a6c2524029b106900a6c21d4029b0e7102c1404761d5a011d83e6804760212011d8834804760a72011d817b8160a021306510084c027c19f500778756801de0b0e007782cc801de0a12007782ab801de1ec60077800b801de0ca20077804f833ea000f083b0003c20e4000f00010003c3dfc000f07e90003c006c000f04930003c0334000f00c70003c1cac000f04f70003c13d4000f09830003c1d34000f074b0003c1d24000f07450003c3cac000f0ac10003c3e0c000f057d0003c2194000f0baf0003c1504000f0e1d0003c2e6c000f08250003c242c000f06750003c051c000f014b0003c100c000f0b8b0003c2084000f0be50003c3a44000f05570003c2074000f07e70003c40fc000f06450003c01dc000f08190003c20bc000f05990003c4084000f01090003c2054000f007d0003c02ac000f0c4f0003c001c023b0f3d008ec0474029b02cf00a6c15b4029b0e8900a6c3f94029b002f00a6c3a4c029b098b05e84047609ea011d827b804761076011d841c804760002011d87bf804760036011d8249804761e56011d870e804760296011d8066804760e9a011d84c1804761736011d8201804761d22011d881f804760b32011d82be8047610ca011d8412804761042011d840e804761032011d881080476102a011d8395804761582011d803e804760156011d8627804761e7a011d83f4804760a82011d8003804760e96011d83a2804760e92011d85d7804761216011d85f2804760fce011d8417804760212011d85c5804760aae011d803b804760c8a011d80a3804760cea011d87c180476023a014d84fe805360ada014d859380536198a014d87448053609aa014d8268805361fca014d8713805361d26014d802d829c2023b001b008ec13dc023b0839008ec124c023b0f2b008ec1b6c023b00cd008ec1d34023b0001008ec20ec023b0f7f008ec260c023b0b9b008ec100c023b0e91008ec40fc023b06dd008ec1cac023b0ac1008ec01f4023b00ab008ec2954023b074b008ec1d14023b0749008ec2ebc023b090b008ec2f94023b07e7008ec20bc023b0599008ec0424023b07e9008ec1504023b0b8b008ec155c023b0077008ec138c023b0675008ec3e0c023b00c7008ec1f4c023b0e4b008ec135c023b05af008ec3a3c023b05cd008ec0954023b022b0570402ae1efe00ab836e802ae0db600ab816c802ae193e00ab872c828f200fb0403003ec1cac00fb0ac1003ec124c00fb0f2b003ec3dfc00fb07e9003ec1b7400fb06db003ec1b5c00fb0923003ec277400fb043d003ec0b6400fb08c3003ec29ac00fb0e59051e4000610720001800d8000609260001806680006018e000183958000610760001827b8000609ea000184c1800060e9a000183a5800060e920001837b800060dea0001836b800060e8a0001837c80006023a000187958000601ee000182e4800060afa000182e28000610ca000185d780006108200018412800061216000184108000617ca0001840e80006103200018810800060156000182558000601fe000182da800060e86000180a3800060296000187e58000611ee000183418000600fa00018000805361d22014d8271805360fce014d881f80536105e014d82cc8053604ba014d85bd805360212014d80a68057e0936015f80af805860332016180b2805860a12016184bf805860f62016183ec805861e320e0480afc01f402bf05b500afc12ac02bf057d00afc260c02bf086500afc209402bf082100afc207402bf081900afc408402bf081500afc124c02bf072b00afc1bdc02bf06f500afc057c02c3050900b0c25fc02c307b100b0c269402c307d900b0c134402c3067300b0c2a9c02c301dd07354057e0936015f836d8057e0dae015f82518057e1e7a015f84e48057e1e12015f821e8057e03ae015f880a8057e09a20c9680a6c2ebc029b0b7b00a6c12ac029b057d00a6c260c029b086500a6c2094029b082100a6c2074029b081900a6c4084029b081500a6c1bdc029b06f500a6c2c2c029b09f100a6c284c029b056d00a6c1344029b097f00a6c3a74029b0cdd00a6c0664029b0e7b00a6c092c15250001841d8000600360001827b8000610720001824980006023a00018795800060b8a000182be8000613060001843280006104a0001841080006103a0001840c8000620420001837c8000601560001836b800060e8a00018066800060e560001807f800060e86000187e58000611ee0001803e8000609ea000182da8000602960001840a80006018e0001837b800060dea0001826680006080a000187468000607c2000181f180006189e000182e68000604c2000180e080006029a00018268800061542000180eb8000602be00018585800060ada0001874e800061d360001853f800060002098a80afc15f402bf098300afc219402bf082500afc208402bf081d00afc206402bf102100afc205402bf0c4f00afc1b6c02bf06d700afc126c02bf09c900afc29b402bf099d00afc005c0b0d) (ReplayFast.packedGroup 3 0x6510066c027c019b088100764031e1de600c7875c8031e1d5a00c7808e8031e004600c782a68031e0aa200c7829a8031e000a0e5c800dc260c0037082b000dc209c00370823000dc207c0037081b000dc345c00370d1b000dc159400370563000dc159c00370005000dc3cfc1cb90009841c800261076000981ce80026075a000987a3800260f920009840e800261d2a0009840c82582000f09830003c1d14000f08250003c30cc000f08590003c1324000f041b04784000610760001841c8000609ee000184c1800061056000184138000610460001840f800061036000183a5800060e920001837b800060dae000183a2800060df20001839580006018e0001806680006003600018249800060002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98576800261cee00098742800260fb2000986f3800261d5a000983e4800260e3e0009875c800260ce6000987798002609d2000980048006e1042001b877f8006e003600cd8066804760a9e011d80a68140a019b0ef30066c19cc019b0eb90066c3ab4019b00c70066c13ec019b04f90066c24dc019b05010066c011c019b06450066c1964019b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9827b800260746000983ff80026073a000981d6800260982000984c1800260df60009837a800260dae000981968002606660009819280026066e000983f5800261e8e) (ReplayFast.packedGroup 0 0x2610720009841d800260752))))))
def a17 : List (Nat × Nat) := [(0,0xe283e412604e), (3,0x197438a10007e83e01c20d0050026012604c), (4,0x38a0f1058824c09c020), (59,0xce05d02b815809e04e024c12004e01f00c0052020), (62,0x3e41e20e106683141820b0057024c112041), (85,0x38419c0cd06403041600ae0498244110041), (99,0x5d02d815c0ac04f0270130093048010406002f014808003e011), (132,0x2e807c03b01800bc05a029010007403400c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10782878041e09f2010782818041e12d60107827d8041e1082010780838059610320165809980596103a016580ee80596040e0165811380596104201658412805961e4e0165841480596121601658457805961e0a0165826680596028a016585c0805961efe0165861980596000e109080a2c2094028b082900a2c260c028b0e7300a2c385c028b0ad700a2c065c1865011d8004804761076011d841c80476075a011d81d1804760982011d8000804761306011d83ec80476023a0145818d805161cee014580a2805960a22016582868059609f2016586278059612d6016582808059609f60165813180596102a0165840c805961b12016585b980596103a016583e18059610420165828380596104a01658739805961efe01658414805960a160165870b8059603220f9880a2c20e4028b011d00a2c0c6c028b083b00a2c0eb4028b03a300a2c39dc028b0eb900a2c13dc028b03a900a2c0004028b07ff00a2c1b5c028b0aed00a2c3d7c028b07d900a2c19cc028b000900a2c0ebc028b039d00a2c1304028b04f500a2c1d34028b06fb00a2c1bdc028b014500b2c1f2c02cb07f900b2c2d5402cb0f3100b2c0d3402cb100f00b2c12dc02cb030f00b2c3c0c02cb0f6100b2c13ac02cb04df00b2c03f402cb016300b2c04cc02cb016100b2c04f402cb022700b2c001402cb054500b2c36fc0a8d016380b18059604c601658132805960ba2016582108171a02c7074900b1c1d1402c7074b00b1c2f1c02c7095900b1c172c02c705d700b1c25ec02c7042100b1c099c10d9016183398058602660161870280586027a01618358805861eda0161854e805860ca2058e80a2c20e4028b083b00a2c0ea4028b06f500a2c1bec028b03a300a2c13dc028b07ff00a2c1b5c028b011d00a2c0c6c028b0aed00a2c1c7c028b04e900a2c0eb4028b0e7700a2c3ae4028b000100a2c3d7c028b07d900a2c0024028b04c100a2c260c028b014500b0c14ec02c305a700b0c16a402c30ba700b0c3ddc02c3026300b0c362402c30c3304104051610720145818d8051610760145875c805160ce60145800480516073a014581d1805160002014580a2805861eae016187aa805860fde0161800280586006201618322805861ec2016186e78058614ee016182c7805860b1a0161809b82432028b083b00a2c040c028b083900a2c0c6c028b0eb900a2c19cc028b000900a2c0ea4028b04f700a2c0e8c028b07ff00a2c0ebc028b039d00a2c1304028b000100a2c13d4028b074d00a2c04cc028b016100a2c3d84028b104100a2c051402c7053900b1c153402c707f500b1c19141f7d0145832c80516028a016380a18058e027e0163809e8058e0206016383398058e09ea0163836e8058e0db60163836b8058e0ca20163865f8058e10f6016383158058e02c60165827580596143e0165827680596170601658023805960a6a01658659805961aee084c80b1c196402c7010300b1c260c02c7082b00b1c209c02c7082300b1c207c02c7081b00b1c1b7402c706db00b1c1b5c02c70f6700b1c358c02c70b7500b1c193c02c7003100b1c213402c7101f0430405861d72016183398058602060161809980586044e0161809f805860272016180b08058e0ca2016380b28058e002e016386ba8058e02c6016782708059e09da016784cd8059e1e0e0167826a835ba02cb055b00b2c157402cb056100b2c079c1971016383288058e044e0163809f8058e0206016383398058e0e92016383a28058e0e96016385e38058e18360163800b8058e1c12016380a68058e0d66016383638058e02c6016582ec805961a42016584bc8255a02c70f6b00b1c092402c7013d00b1c1d2402c7074500b1c1d2c02c70bc700b1c2abc02c70e0b00b1c3de402c7095b0482405860b1e016182c8805861972016180f381632029b06510568404761076011d83ec804760ce6011d8004804761072011d81ce804760752011d81d6804760746011d8260804760002011d827b804761306011d841580476104e011d8411804760e96011d83a4804760df6011d837a804760e8a011d837c804761472011d86f3804761de2011d808e805361d5a014d87838053606ca014d8276805360976014d817e8053605fe014d838f805361ebe014d85238053609d2014d87b0805360fde014d80a680586116e01618281805860b26016182ce805860a9e016182cf8058603ce01618341805861fa601618113832e2029b000100a6c20ec029b07ef00a6c19cc029b098300a6c053402c3002300b0c057c02c3055100b0c14ec02c305a700b0c16a402c30ba700b0c1a0c02c30f7100b0c3e1402c30c3304104057e0046015f83398057e0112015f848a8057e0282015f80598057e0172015f80998057e04fa015f8341814d2029b051100a6c1434029b093700a6c1454029b008900a6c3c54029b020b00a6c367c155d011d84c1804761056011d8413804761046011d841d804761de2011d8339804760012011d8260804760002011d833d804760036011d808e805360a22014d82868053609f2014d849b8053604c6014d8044805360cb20f44808ec20ec023b0839008ec1ecc023b03ad008ec0e8c023b04c1008ec1bd4023b06f9008ec008c023b00cd008ec2084023b081d008ec2e9c023b0819008ec39c4023b096d008ec258c023b02f7008ec127c148d00cd801180336001200cd841c80336107600cd81d48033609ee00cd81d1803360ffe00cd826080336000200cd827a80336130600cd83a6803360e9600cd83a4803360e8a00cd8412803361e4e00cd841480336121600cd8683803361c3600cd84bd80336108200cd84ac80336115e00cd813180336121a00cd86e480336040e00cd8785830ca00370001000dc20ec00370983000dc20ac00370827000dc208c003707cd000dc1d2c00370749000dc1d14003708b7000dc417400370ba5000dc15e400370877000dc140c0037059d000dc001400370821000dc20640037090d000dc3bfc00371021000dc04d400370815000dc3a740095) (ReplayFast.packedGroup 3 0x167837d8059e0dba0167837c8059e1d5a016787838059e06ca016783ce82bca02cb083b00b2c20e402cb0f7f00b2c0ebc02cb039d00b2c0eb402cb04c100b2c000402cb098300b2c1d3402cb074b00b2c1d2402cb04a500b2c1d1402cb082500b2c3c9c02cb0e7300b2c30cc02cb082900b2c219402cb085900b2c132402cb01e500b2c066c02cb090b00b2c386c02cb03f700b2c286402cb097b00b2c340c02cb084100b2c001c02cb09e500b2c135c02cb042100b2c329c02cb0f2300b2c2e1402cb0c3f044a4041e10760107833b8041e00120107841c8041e07520107827b8041e0746010783ff8041e075e010781d68041e0982010780008041e1306010783a68041e0e96010783a48041e0e8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10781ce8041e02ce010781d68041e1cee0107875c8041e020e01658486805960272016580b2805a610420169840e805a61032016985d9805a612da016984b1805a6002e098080b2c20ec02cb00fd00b2c130402cb098300b2c1f3402cb082500b2c39cc02cb016500b4c033402d3082900b4c166c02d3105d00b4c06b402d30e1700b4c06742141) (ReplayFast.packedGroup 0 0x41e10720107841d8041e0746))))
def a18 : List (Nat × Nat) := [(13,0x1c507802b8130093048013807603001700a404001f), (102,0xcba1c5058824c09c03b017808003e011), (131,0x1c505882b81580980498240100079038813804001f), (142,0x38a0b10540278130093048013804001f), (162,0x197438a16004982000e2061028808003e01d), (166,0x4b008202d01500a403a011), (175,0x138098049820008203e01b80c005e02a014808003e011), (176,0x3e01e00ac04982000d404502080f80780300148098040008), (177,0x7f83e01e00df049820409c041), (179,0x17c0bc05702b012603a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b001fc268c0aa10023840e8008e174a002385d38008e1bfa002386288008e17660023869a8008e0cb2002386738008e0ca2002380728008e01ea0023843f8008e1b4a0023806d8008e01da002380758008e0c520023802a8008e1db20023801f8008e0d32002386928008e0d520b088004c20e40013083b0004c0e74001303a90004c0eb4001303a30004c1304001300010004c260c001306dd0004c1b6c001300090011c008c011307c90044c3a84011304a10044c171c011308650044c172c011308250044c19dc011308210044c0224013f0a55004fc1664013f032b004fc0cc4013f0167004fc1f64013f0de7004fc079c1f690089841d802261072008981d680226073a00898011802261d42008982be8022613060089843280226104a0089841080226103a0089840c8022620420089840a802260002008982e5802260012008982e38022604c6008981d48022609820089827b8022609ea0089825f80226063a0089819180226189600898742802260fb200898627802260d020089847a802261bc6008986c483872004700090011c20e40047083b0011c0ea4004703ad0011c1304004700010011c13dc004709830011c20ac004708270011c208c0047081f0011c206c004700230044c2584011309890044c15d4011305710044c2064011302630044c2074011308210044c0224013f031b004fc0c74013f0323004fc158c013f0e85004fc1f64013f0d1b004fc1a04013f08f5004fc378c013f0d890619402260e96008983a2802260e92008980118022612c20089840c80226103a0089841080226104a00898414802261216008984c1802261dfe008983a6802260ae600898420802260012008982b8802261312008985bc8022610720089841d80226075e008981ce802260752008981d68022609820089827b802261056008984138022610460089840f802261036008982b280226115e008980448027e1bee009f86f88027e1a36009f87428027e0fb2009f86f38027e1e7e009f847a8027e1dea009f82b38027e18de009f8059802d2011300230044c2de4011300090044c15c40113074d0044c15cc011308410044c1d2c011307450044c1d24011309610044c20640113081d0044c2084011308250044c20a40113090b0044c1594011308af0044c260c01130eff0044c20ec011300010044c15d4011302630044c19dc011309890044c2054011308390044c0e74011303a90044c0e8c011304c10044c158c011301670044c1a040113009f0044c03ec011301330044c050401130a810044c3cf401130c4f0044c0cc401130de7001c4008e00120023841c8008e1076002381ce8008e0752002381d68008e0746002382608008e00020023827b8008e1306002384158008e104e002384118008e0df60023836d8008e0dea002380118022606560089819880226064600898794802260fb2008986f38022602ce0089838f8022615f200898778802260cf60089827480226008e00898044802e616e200b98683802e60b3a00b982c6802e60b4e00b9840a802e61c6200b98328802e6013e00b9874c802e6122a00b9805c802ee0176011d85b083ee20113067b0044c19cc011309830044c1bdc011306f50044c098c011301e70044c04cc0113013d0044c04fc011301430044c089c01130a9b0044c2a64011304d10044c13ac0113093b0044c0224023b0581008ec2e94023b0b87008ec1944023b0821008ec25e4023b0cbd008ec3c9c12c90089833d802260ce60089804480476114a011c8044c160c011307f50044c02241af1011d832880476013e011d85b0804761f6e011d865e8047612d20fb88023c13d4008f07490023c1d14008f074b0023c2f1c008f09590023c22dc008f058f0023c175c008f05a90023c25ec008f06510023c027c008f090b0023c2f24008f09390023c23e4008f0fef0023c02e41f71002380048008e10720023841d8008e07520023827b8008e0746002383ff8008e075e002381ce8008e075a002380008008e09ea002383a48008e0e8a002383a58008e178e0023837d8008e0dee0023837a8008e0dae002380238008e0956002385098008e1caa0023849d8008e16de002387428008e05d6002381768008e09a2002383a18008e06520023818e8008e0e3e002387af8008e17160023820d8008e02ce002382748008e01fa0023808e8008e0b960023845b8008e0b1e002382888008e0aba002382eb8008e1ef6002384078008e0046012780cd8049e0292012786f283752023b083b008ec0004023b0839008ec0eb4023b03af008ec0024023b04f7008ec1b5c023b0745008ec0ea4023b03a3008ec1ffc023b0743008ec0334023b039d008ec059c023b00fd008ec2e2c023b0eb9008ec3dfc023b04c1008ec1bec023b06f7008ec19dc023b0133008ec0504023b0227008ec2acc023b0a9b008ec13ac023b06b7008ec0d3c023b0107008ec171c023b080f07c64041e09ea010783588041e03ca010782ca8041e0a0a010786188041e004601078666825a2019b07ef0066c203c019b05c70066c098c0b95004780048011e10720047841d8011e07520047827b8011e0746004783ff8011e075e004781ce8011e075a004782608011e0002004783a68011e023a004781948011e063a0047873b8011e02ce004783d98011e008e00cd8093803361ea200cd83f78033602c600cd80838033604c600cd82e3803360a1a00cd82ce80336203600cd80668059613aa01658276841fa020f07ef0083c172c020f05d70083c3dbc020f02670083c16fc020f05d30083c106c101d0047841d8011e1072004781d18011e073a004780b38011e01fa004781d68011e1cee004780008011e020e004782c78011e0a22004782ae8011e0a8e00478023805960cea0165832283392020f083b0083c20e4020f03a30083c0e74020f01670083c03f4020f03ad0083c39dc020f0eb90083c0024020f04c10083c19dc020f010700b2c04cc02cb050d00b2c151402cb055b00b2c163402cb013900b2c005c1301) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x83b0011c0ea4004703a30011c000400470f290011c3d7c004704ef0011c1bd4004706fb0011c1c7c004704e90011c1304004703370011c0cac004707d90011c0e7400470de70011c00240047011b0011c059c004700470011c1ecc004701210011c0494004703ad0011c13d4004709830011c20ac004708270011c208c004707cd0011c079c00470023001fc2084007f0825001fc2194007f0ea1001fc0154007f003f0037c417400df08770037c159400df0e550037c206400df006b0037c268c12c5003f841d800fe0012003f827b800fe1072003f81d4800fe0746003f8000800fe1e52003f87af800fe075a003f81ce800fe1306003f8412800fe10ca003f8750800fe00aa003f83a6800fe1052003f8793800fe1c36003f8420800fe0e96003f83a2800fe0e92003f8485800fe115e003e802ac12ac00ab0083002ac01bc1e19003f841d800fe1072003f81d6800fe073a003f84c1800fe104a003f8432800fe1d42003f827b800fe0752003f81d1800fe0002003f8794800fe1ebe003f8195800fe0946003f8004800fe1056003f8413800fe1046003f840f800fe0f9a003f801f8015620d20055843a8015600d600558797801561346054c801fc20ec007f0839001fc0eb4007f039d001fc260c007f0825001fc2194007f0ea1001fc13dc007f03a9001fc0e8c007f0001001fc3ca4007f0f5f001fc128c007f07d9001fc0024007f011b001fc1304007f000d001fc00e4007f0567001fc3cbc007f) (ReplayFast.packedGroup 0 0x4704f70011c20e40047))))
def a19 : List (Nat × Nat) := [(4,0x1c5058824c09c020), (17,0xe282c415c0a804982440e204e), (35,0xe283e01e00b605702b012607801f00ec060029), (42,0x3f413c0930488104042019), (102,0x4001f00f0070837019a0a0049820409c041), (131,0x71425c0c8057024c12007903881a40cc04c01f00ec06001f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f80658027e0ce6009f83a58027e0e92009f87bf8027e0032009f80bb8027e0366009f82a18027e1cda009f85ce8027e000a009f83228027e0086009f84338027e161e009f8350829da00c3009f0030c3dfc00c300190030c174c00c30b810030c150c00c305c50030c15fc00c308290030c3a7c00c308250030c008c00c308210030c01840167081d0059c20540167081908104027e0ce6009f84c18027e0b7e009f842c8027e1736009f829f8027e0af6009f84128027e1d3e009f80028027e0c8a009f84108027e0046009f840e8027e1032009f88108027e102a009f80308027e002e009f84c58027e1766009f80178027e0e72009f853b8027e00b6009f85998027e1d5a009f81b68055a00c306450030c001400c306830030c032c00c306730030c29bc00c300590030c016c00c3009b0030c04e400c30a7d0030c2c3c00c30a770030c3a7400c30061004fc18b4013f0133004fc086c153d007f82ac801fe1efe0554801fc13dc007f0839001fc01bc007f083b001fc01ac007f07d9001fc19cc007f0009001fc0004007f04f5001fc1bd4007f06f9001fc12bc007f073b001fc2284007f0e77001fc291c007f0a5b001fc127c007f04d5001fc00fc00ff007f004fc008c013f00b9004fc032c013f00b3004fc055c013f03b3004fc19ec013f00fd004fc13cc013f0133004fc04d4013f00bb004fc027c01b70497006dc123c12a1009f804f8036e09120088805dc032c01770983005dc20ac01770827005dc208c0177081f005dc206c01770e9b005dc39b401770537005dc407c10c100b3841d802ce019600b3837a802ce0df200b3841c802ce0e7600b3852d802ce09aa00b38523802ce093e00b38450802ce095e00b38339802ce001200b38000802ce09ee00b38263802ce06da00b381bd802ce074200b38059802ee1d5a00bb805a802ee026a00bb833d802ee0fde0132805cc142c01730f7f0283402ce107600b38773802ce0ce600b38004802ce000200b3841c802ce09ee00b3827a802ce130600b38415802ce104e00b38411802ce103e00b3840d802ce016600b9874d802e61cda00b9829b802e6203e0860805ac1b5c016b0745005ac2284016b07ff005ac1d0c016b06f5005ac1be4016b0a47005ac1d34016b103f005ac3b0c1d8900b381b6802ce1d5a00b38773802ce074200b381bd802ce098e00b3836b802ce0e8a00b383ff802ce0e8600b383a6802ce099a00b3804f802ce207e0ec4804fc19ec013f07cd004fc1fbc013f0133004fc08ec013f0089004fc3dfc013f05bf004fc3e04013f0b1d082a402260ba2008980ca816f200ff0839003fc20ec00ff0001003fc002400ff07d9003fc13dc00ff006b003fc00fc00ff06f5003fc1be400ff073b003fc296c00ff04d5003fc291c00ff049f003fc1ffc00ff0e77003fc228400ff006f003fc19cc00ff07cd003fc136400ff007f0044c131c0113036d0044c0dec011303730044c0e8401130ee70044c3ab401130b7d0044c1f940113067b0044c04cc011301350044c050c011301dd0044c01c401130e810044c020c01130089004fc0674013f01930833402260f8200898736802260392054a8041c260c0107082b0041c209c010708230041c207c0107081b0041c14440107050d0041c24dc01070d190041c1454010705070041c064412e9007f841c801fe0e76007f826c801fe12a2007f8000801fe09ee007f83e3801fe1076007f8004801fe0fb2007f8035801fe007e007f836b801fe0e8a007f8450801fe0ffe007f83a1801fe0dea007f837c801fe14b6007f826a801fe148e007f824f801fe1cee007f836d801fe00de007f84df801fe0ce6007f84c1801fe1056007f8413801fe1046007f840f801fe1036007f83a6801fe0df6007f80ab801fe0766007f8727801fe1ca2007f833d801fe1cf2007f8247801fe16fa007f8798801fe196a007f838f801fe1dba007f8099801fe0602007f809a801fe0286007f80ee801fe00e2007f880c801fe11a2007f8476801fe15ea007f83c7801fe0942007f83c3801fe13e6007f8266801fe14f6007f8550801fe0a22007f80d68346200e30f4302e7400fe0dea003f837c800fe0e76003f852d800fe1142003f837b800fe06f2003f874f800fe007e007183e4801c60f6a007182e5801c60a12007182dd801c604ca00718250801c609ae00718065801c603260ef88037c1ca41d09006b8259801ae00d6006f839483a1200d704b30035c260c00d7082b0035c209c00d708230035c207c00d7081b0035c3e7400d7091b0035c3d6c00d7073b0035c228400d700230035c0de400d70ea10035c142400d7007f02a0400fe0dee003f837c800fe0766003f8750800fe0f6a003f821481712004707cd0011c418400470f7f02b54002610760009841c8002609ee000981d180026075a000981d480026001200238011800fe0636003f818e800fe0646003f873b800fe1d0a091a8011c0024004708390011c20ec004703a90011c13dc004703a30011c1ffc004703af0011c0e74004703ad0011c0004004706f70011c1bd4004706d70011c1d1400470023001fc0ca4007f0331001fc39dc007f0f49001fc246c007f07c9001fc284c007f0e55001fc2dbc007f07f3001fc0bb4007f0743001fc3d7c007f041b001fc203c007f0b7d001fc01ac007f0071027d4008e00120023841c8008e1076002381ce8008e0752002381d68008e09ee002384c18008e1056002384138008e10460023840f8008e1036002383e68008e0046003f87a4800fe1d0a003f83e4800fe0fe2003f84b9800fe1eb6003f87ae84182004708390011c20ec0047039d0011c0ea400470de70011c1f64004700090011c046c004703ad0011c0e8c004704c10011c0004004704f70011c1bdc004706f50011c0cac004703370011c3ca4004701670011c3d7c00470023001fc2dc4007f0d07001fc171c007f059d001fc1634007f05a7001fc2054007f0e31001fc3a84007f0055001fc15c4007f0545001fc3a64007f0a13001fc126c1cb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9f0019c216400670b9b0019c14fc0067057b0019c209400670e9f0019c0014006706450019c2084006700230019c2074006708190019c4084006708150019c00cc00af0a77002bc016c00af0137002bc010c00af0067002bc017400af0017002bc18a400af00570059c2ecc01670e9d0059c2a0c016707390059c131c016700fd00ab401760c8a005d83418017614e6005d84c08017614fa005d802e802ce1d5a00b38099802ce0e6200b381b6802ce09e603b28019c260c006708590019c2094006708210019c2ed4006704f50019c1a5c006700090019c0004006708390019c00c4006700330059c3d0401670ba70059c343401670f310059c06d401670e5102e04027e0e8a009f834b8027e175a) (ReplayFast.packedGroup 2 0x2ec03f400bb0683002ec016c00bb0137002ec2ccc00bb0133002ec135400bb04f3002ec393c00bb00cd002ec100c13ed0057836b8015e1d5a005783988015e0766005780ab8015e15da005782c58015e09220f5e8019c20ec006700cb0019c12fc006706730019c0024006700010019c20e4006704f50019c260c0067007f0019c01840067))))
def a20 : List (Nat × Nat) := [(4,0xe282c412604e), (17,0x33018209e049818008201e), (25,0x1c506602e015e0a004e026012606002700a4040011), (31,0x1c505c02bc1500a004e824c12004e), (43,0x1f00e4062830417c0b805802bc1500a0049818007402c), (46,0x4641f00d8066830417c0b8058028012604e02080ec070030010007c03a014), (53,0xc506082bc1500930480138082021), (55,0x3141820a80500264126090), (56,0x4d81fc0f806702d8130093027010407601f), (63,0x33018209c049818008201c), (65,0x3f81f00f006602d8130093048018403e010), (68,0x3c01c00cc04981800a2011), (90,0x4001e20c505e02e01600af056828013a093), (92,0x3301820930480180082010), (93,0x4401300930280114082029010007c02200c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338065800ce13120033840c800ce0216003380e4800ce103a00338735800ce1042003380ee800ce1d5200338755800ce03260c32800bc0004002f083b000bc002c002f04d9000bc1f94002f003f000bc1f64002f0673000bc20e4002f04f7000bc13d4002f00170019c172c006705090019c155c00670ea50019c06b4006706830019c191400670b7d0019c332400670033070e4005e00020017841d8005e00160017826c8005e0fca0017827b8005e0f8e0017801f8005e1072001780378005e00d6001783ec8005e0ce60017827a8005e1306001784158005e104e001784118005e103e0017840d8005e0dee0017836e8005e0db60017836b8005e1d3e001785be8005e002e005d83e18017600ba0061827f801860a22006186278018609f60061828a801860a0e0061880f80186035a006187ec801860d06006180e480186029e006180df80186102e006185518018603b6006180ec801861586006187318214a00bb0001002ec20ec00bb04d9002ec1f9400bb0673002ec1f3400bb00cb002ec001400bb005d0030c1a0c00c306450030c018400cf05bf0033c176400cf00190033c064c00cf01c90601401860c8a0061834180186035a006185a88018619920061809b8018620aa00618085804ca00bb0001002ec20ec00bb04d9002ec1f9400bb04f7002ec13d400bb0983002ec20ac00bb0827002ec208c00bb081f002ec206c00bb0cb3002ec157400bb0555002ec158400bb01ad002ec053c00bb0193002ec072400bb0e9d002ec2a9c00bb01d708064005e00020017841d8005e09b2001783f28005e0fb2001783398005e002e005d806580176000a005d802e801860aba006182a9801861b4600618333800ca00bb0001002ec20ec00bb04d9002ec1f9400bb0683002ec191400bb0033002ec16dc00bb05b9002ec2d4400bb010b002ec04dc02650033827b800ce09ea003383a2800ce028e003387e8800ce175a003380e4800ce1c3e0033841782f92002f0001000bc20ec002f04d9000bc1f94002f07d9000bc0024002f0839000bc13dc002f04f5000bc1444002f04fb000bc1454002f0505000bc2534002f0683000bc042c002f0b4f000bc07ac002f0ddb000bc144c002f0edd000bc1cf4002f0d0907664002e007e000b827b8002e1072000b80378002e1076000b80358002e0fb2000b83398002e0012000b80008002e09ea000b84c18002e1056000b84138002e1046000b840f8002e1036000b83a48002e0e8a000b800b8002e0a12000b82888002e189e000b84b58002e1286000b868c8002e09f6000b82858002e0172000b840a8002e1032000b87bf8002e07ee000b81da8002e16e6000b840e8002e1432000b80d78002e0016003380f5800ce10420033802b800ce161e0033875d800ce043e00338774800ce0a26003382488001a002f083b000bc1f64002f0673000bc0024002f0001000bc20e4002f04f7000bc13d4002f0983000bc20ac002f0827000bc208c002f081f000bc206c002f0749000bc1d14002f00cb000bc00cc002f03b5000bc0edc002f0a19000bc005c00bb0535002ec155c00bb055d002ec156400bb0553002ec001400bb0e9f002ec07ac00bb0f83002ec0fdc00bb01af002ec344c00bb0057002ec368400bb0561002ec3aec00bb010b00994005e0002001783a28005e0e920017827b8005e09ea001781da8005e1432001781db8005e1076001783ec8005e0196001783398005e00120017841c8005e1306001784158005e104e001784118005e103e0017840d8005e0f9a001783418005e002e005d829b801760a82005d847a8017612da005d868a801760a7a005d880f801761d3e005d840c8017607ee005d80a3801760296005d8430801761312005d840e801761d3a005d841080176104a005d84148017600ae005d82a5801761d76005d8085801761d12005d8099801760276005d8546801761d260a8a802bc108400af048904f24005e1076001783418005e0002001783a28005e0e920017827b8005e09ea001781da8005e1432001782658005e0fb2001780658005e10720017800b8015e00ae005d802e801860ade006182b6801860912006182108331200bb0e9f002ec1f540b890057841c8015e1076005780178015e0fb2005780008015e09ee0057827a8015e16fa005787988015e1d3e005782e58015e1c3a005782e78015e0b46005780f58015e035e0057812c8015e020a0dda8017c0de4005f037b05be4005e0c8a001783ec8005e000a0017841d8005e0d06001780008005e0e8a001783a48005e09ee0017827a8005e076a0017850c8005e0196001783398005e10720017800b800be098e002f81b6800be06f6002f81b9800be0742002f8756800be005e005785998015e09aa0057802b801760266005d809b801760286005d853b8017600e2005d8018801760b4a005d81fb827da00af07e5002bc1fbc00af040304fb400be00b6002f809c800be14ee002f8099800be00620f4c800bc0004002f0745000bc1d24002f04f7000bc13d4002f03b5000bc2864002f03b7000bc1f64002f0009000bc20e4002f06fb000bc1bd4002f06d7000bc1be4002f00170017c00bc00af0ead002bc015c00bb0731002ec0d8c00bb04bd002ec0ecc00bb0aed002ec1c7c00bb047907af400be0c8a002f8002800be1076002f8341800be0002002f83a2800be0e92002f827b800be09ea002f81da800be1432002f8065800be0ce6002f8004800be1072002f807e800be1302002f802e800be00b2002f804d800be0272002f853b800be0176002f8099800be0062002f8266800be013a002f8279800be1c9e002f82da800be1f4a002f821082792002f0645000bc1f64002f0005000bc13dc002f04f5000bc0edc002f03b5000bc20ec002f00cb000bc19cc002f0009000bc0004002f0839000bc005c005f00570017c0174005f0b0f0017c29dc005f00310017c00bc00c3098b0030c205400c30b730030c06bc00c3058f0030c16a400c305d30030c1ce400c30f310030c12240765) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d841d801760ce6005d8000801761072005d84c1801761056005d8413801761046005d840f801761036005d829b801760a82005d82a38017609f2005d847a8017612da005d829a801760a92005d880f801761d3e005d8065801761312005d840c801760382005d83658017610c2005d840e801761042005d8412801761dfe005d8739801761052005d874e801761c2e005d8019801761866005d80d4801760332005d80f5833b2006700190019c064c17b5001780058005e09b20017801f8005e09ee0017841c8005e00de0017841d8005e00d6001783ec8005e0ce6001780008005e1306001783f28005e002e003382a0800ce0a8e0033827c800ce11ea003384b6800ce0a6a003382a5800ce1d3e) (ReplayFast.packedGroup 2 0x5b802d8017e026e005f86938017e00be01328030c191400c300010030c20ec00c308390030c260c00c3074b0030c1d2400c306f50030c1d1400c30fd10030c30cc00c30c310030c208400c3090b0030c207400c3097b0030c206400c309590030c263400c310830030c2d4400c301c10030c07641545))))
def a21 : List (Nat × Nat) := [(5,0x1c505c02bc1500a004982400c004e), (11,0x1c507f02e015e0a8050024c12004e), (23,0x1820bf057824c08201e), (25,0x10006102f017009a030010007402200e), (43,0x3fc1c20d8068033c1820a0), (45,0x8c82000be05c02080f0070030010007c03a019), (46,0x38a0fc0578280138098049824010006102700a4040018), (48,0xe283f014009304402000c205e027013007002000e8064022008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0xbb1019002ec114c1e9d00318018801761aaa005d86ce801761fca005d809d8017601c6005d8330801760266005d810c8035a000b0005002ec00c400bb04f7002ec13d400bb014b002ec06bc00bb0da9002ec2e4c00bb0e9d002ec026400bb0815002ec308c20410007841c8001e1d3e000780218001e0012000780008001e10760007827b8001e09ea000784c18001e0e92000783a28001e104a0007877f8001e0122000784148001e1702000787bf8001e10b2000786198001e076a000785c58001e07ee000780d78001e14320007802b8001e1d76000784fb8001e000e005d855f8017616fa005d826a801761e46005d85b6801761f2e0f728021c00040087083b0021c20e4008704f70021c13d4008709830021c1f34008707490021c1d14008705410021c151c0087096d0021c34540087053b0021c206400870f7f0021c20740087053f0021c2084008703b50021c0fdc00870c330021c2864008700570021c2794008700070021c152c008704d70021c3c8c00870d8502a44005e10760017802f8005e0ce6001780048005e00020017841c8005e09ee001784c18005e1056001784138005e10460017840f8005e10360017837a8005e0df20017801f8005e002e0043829b8010e0a82004382a38010e09f2004384b68010e0a760043880f8010e1d3e004380658010e1032004384308010e1a2e0043840e8010e0206004384108010e0266004384128010e1dfe004387398010e0276004380ee8010e10520043874e8010e1c2e004387378010e1d520043829a8010e1866004380c983be2007f04d9001fc1d24007f0745001fc1d2c007f0bc7001fc306c007f074d001fc099c007f0265001fc1f6c007f0ffb001fc3d2c0b950017800b800fe1076003f802f800fe0002003f841c800fe007e004380218017609ae005d802e801860b960061874f815d200bb083b002ec032c00bb0839002ec13dc00bb04f5002ec1bd400bb06f9002ec016c00bb004b002ec208400bb081d002ec206400bb0961002ec3a7c00bb07c9002ec15f400bb0e1d002ec128400bb1021002ec064c00bb0ea3002ec3be411ed004b802d8012e000a004b841d8012e0ce6004b80048012e09ee004b84c18012e0e9a004b836b8012e0e8a004b84128012e1866004b84148012e10ca004b80c98012e1b86004b826e8012e03ce004b88238341a008700050021c20ec008700cb0021c0024008700010021c13dc008709830021c1d34008707490021c1bdc008706d70021c1d14008706f90021c1ed4008710530021c15b4008705750021c2df4008708190021c06b4008704590021c275c0087081d0021c13ac00870aeb0021c1e14008708210021c37ec008710470021c1284008705710021c079c0087004b0021c0874141d003f8002800fe1076003f8065800fe00be003f8339800fe0002003f83a2800fe0086003f8099800fe026e003f8646800fe175a003f801f801761c3e005d870b8017612f6005d84148017612b2005d841280176035a005d841080176169a0ba6801fc20ec007f00cb001fc19cc007f0133001fc04f4007f013b001fc04dc007f0005001fc0024007f0001001fc1d34007f074b001fc1d24007f0745001fc00fc00bb0959002ec172c00bb05a9002ec25ec00bb027d002ec355400bb090b002ec12dc00bb04a1002ec3c4c00bb101903fe4010e10760043802f8010e02160043807e8010e02060043802e8010e0b5a004387b08010a00bf067b002fc3ab400bf0157002fc261c1d71005d807e801760206005d87568017602ae005d84c381542007f01ad001fc04cc007f10a1001fc04dc007f0193001fc2d34007f0f7d001fc22840b41001780008005e10760017841c8005e09ee001784c18005e1056001784138005e10460017840f8005e1036001783a68005e0e96001783a48005e0e8a001782848005e0a22001784b58005e12860017849b8005e1d3e001781328005e035a0017840c8005e1a360017840e8005e0206001784108005e104a001787938005e1ce6001784148005e12160017870b8005e002e003f827d800fe1142003f873b800fe0a0e003f80ab800fe1d02003f833d800fe1dba003f8716800fe032210a0800bc24dc002f0103000bc19cc002f0683000bc3dd4002f0d31000bc055c002f0137000bc3b5c0265000b836d8002e0dae000b827b8002e1072000b80378002e137e000b841d8002e00d6000b83ec8002e0012000b80008002e09ea000b84c18002e1056000b84138002e1046000b840f8002e1036000b837b8002e007e000b80058005e09b2001783e38005e002e005d81bd801761c9a005d8728801761c9e005d802e8017e00be0061827f801860a120061828880186189e006184b58018609f60061828980186203e0061874f80186035a006185a7801860d96006187ec8018610320061868d801860a0a0061840e801860f8600618410801860a0e00618412801861ce6006187068018610520061870b8335200bf0001002fc20ec00bf0839002fc260c00bf082b002fc209c00bf0823002fc207c00bf081b002fc032c00bf0005002fc016400bf0cb3002fc23dc00bf0557002fc157400bf0963002fc157c00bf0e9f002fc06b400bf0819002fc262400bf081d002fc208400bf0825002fc3bfc00bf0e73002fc20a400bf0e9d002fc385c00bf005b002fc30cc00bf0193002fc2fec00bf01d708064016e03320dac802cc001400b3083b002cc19cc00b30001002cc13dc00b304f5002cc1bdc00b306f9002cc010c00b30019002cc018400b304d7002cc1ed400b30575002cc15dc00b3056b002cc2d3c00b303b502b4400660c8a00198065800660032005980c980166180a0059802c839b20087083b0021c032c00870043002dc006400b70193002dc06fc00b70b49002dc01641cd9004380028010e1076004380658010e0ce6004380308010e00be0043809b8010e0086005b802d8018e0266006380ea8018e00c60a7e802fc323400bf0fa7002fc385c1861
def a22 : List (Nat × Nat) := [(2,0xba01c504981e40bc04901f00e006e030014807c032011), (3,0xcba1c5080033c17c0b6057828013009304801e40c005e02700f0052020), (5,0xe282e015e0a8050024c12004e), (11,0x7142000be05e02d815e0a004c024c1200880308138052020), (12,0x6102681040780290100074032011), (24,0x16c07902f010407c03c01c00dc06002000f806401c008), (31,0x7c0314160093040818409c041), (33,0x38a10005f02d8140098049818009c018), (37,0x65d0e2840012608003c81840bc04e0148080032011), (44,0x7141f80be050024c11008003081380780290100074032011), (45,0x8003c81840bc0490148080032011), (46,0xf2077833c1820af0498204090041), (47,0x5f02f015e0a0049824008203d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2163 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2163 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2163 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2163 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2163 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2163 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2163 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2163 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2163 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2163 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2163 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2163 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2163 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2163 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2163 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2163 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2163 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2163 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2163 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2163 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2163 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2163 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2163 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2163 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2163 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2163 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2163 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2163 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2163 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2163 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2163 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2163 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2163 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2163 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2163 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2163 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2163 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2163 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2163 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2163 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2163 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2163 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2163 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2163 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2163 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2163 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2163 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2163 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2163 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2163 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2163 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2163 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2163 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2163 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2163 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2163 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2163 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2163 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2163 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2163 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2163 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2163 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2163 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2163 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2163 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2163 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2163 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2163 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2163 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2163 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2163 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2163 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2163 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2163 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2163 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2163 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2163 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2163 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2163 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2163 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2163 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2163 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2163 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2163 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2163 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2163 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2163 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2163 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2163 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2163 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2163 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2163 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2163 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2163 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2163 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2163 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2163 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2163 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2163 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2163 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2163 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2163 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2163 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2163 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2163 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2163 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2163 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2163 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2163 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2163 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2163 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2163 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2163 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2163 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2163 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2163 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2163 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2163 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2163 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2163 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2163 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2163 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2163 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2163 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2163 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2163 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2163 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2163 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2163 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2163 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2163 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2163 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2163 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2163 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2163 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2163 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2163 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2163 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2163 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2163 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2163 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2163 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 46, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2163 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9134) : outRef i%2≠0 → outRef i/2<2163 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he71_107 : i<6848
    · by_cases he71_89 : i<5696
      · by_cases he71_80 : i<5120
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
              · by_cases he78_79 : i<5056
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
        · by_cases he80_84 : i<5376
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
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
          · by_cases he84_86 : i<5504
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
      · by_cases he89_98 : i<6272
        · by_cases he89_93 : i<5952
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
        · by_cases he98_102 : i<6528
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
    · by_cases he107_125 : i<8000
      · by_cases he107_116 : i<7424
        · by_cases he107_111 : i<7104
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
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
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
        · by_cases he116_120 : i<7680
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
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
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
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
      · by_cases he125_134 : i<8576
        · by_cases he125_129 : i<8256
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
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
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
              · by_cases he132_133 : i<8512
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
        · by_cases he134_138 : i<8832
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
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9134 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9134 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9134 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9134 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9134 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9134 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9134 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9134 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9134 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9134 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9134 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9134 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9134 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9134 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9134 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9134 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9134 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9134 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9134 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9134 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9134 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9134 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9134 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9134 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9134 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9134 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9134 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9134 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9134 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9134 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<9134 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<9134 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<9134 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 51, newAt (2112+i.val)<9134 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2163) : newAt i<9134 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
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
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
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
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
