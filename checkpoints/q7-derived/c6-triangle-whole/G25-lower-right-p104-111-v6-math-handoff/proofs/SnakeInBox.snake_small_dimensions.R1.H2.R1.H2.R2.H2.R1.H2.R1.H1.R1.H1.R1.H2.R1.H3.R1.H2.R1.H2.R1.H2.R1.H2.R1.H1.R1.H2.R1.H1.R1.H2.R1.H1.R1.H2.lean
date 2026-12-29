import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x18b062b3d0461241046213c8e3728d8e3488c2e3628d1e30a0ae82b90ae0fa43e8e3468c24f5d39c4e6b39a4e6817e097816a05a730685d9176094925205928c8e3080aac2aa8c187ee05d07e31f807df05c45f610f842f10a03430d1028209ec27a08c424008c822c08ac153053814d else (if page < 2 then 0x58fa311107445d11716ce58116b75ac63778d363100d8035f0b095f957e230f093824d558824b555d589045411355ac110558d5618e023758d2e30e321116332c0c8630bcc2730c8c2830b4c3a30a4c2e44613aa30c511d8c34f8d8d247b01f1863a186cf571868627416c6263cd460c else 0x4b2d2d24b297584b518218f863a08e1237a8daa31344f56e15b716de41bd06e41ed656595183360a0f733dc8f7b57b8f7957b4f78606e3c98f1239f8e0e3698d3e32c8c48c4b3120c4931296ca5e2cb2459316482cb977b591d76a26789aa26755e626995e4195065319315da194163f)) else (if page < 4 then 0x7dd5f9f7e6df9a7b05c627185e3e78f5c477ad5eb4716de317be5bc57b09ec06d5da5c6cf5bbb6ee5bb56d11b586d1db45540d7da541550c5f6d7de61dd50d5f7151561e58b28fc63f08fba3e48f223a38d4e3ef8fb63e38f1e37c8c553c64f5978360e23ec8f8a3c68ee237b8cba314 else (if page < 5 then 0x7d35f487d41f4a841df4c828e1677c2e06c7c0df0e7c120ce81a5f1581c60d07c2a06a8485f0d81ba0cd84893824e2127e4a1527f7eb5cb87259c94729203b7f55fd472b606772b1fdf7245fde80cdca180c9fce8195fa27e85b5e6d85b5d6d71b5f805e012803dfec69f9f9d69f5f76 else 0x88722b87ff5ffc80121ef7fee1ee7d622667c89f2188aded97b89ed879dde76879dcca7326224730e1df8779cc68819bb05bb56ec5bed6e95bd56f45ba96f75bc96eb5be96f95bcd6f66d9db6686c5b6586ba1ac87cda876a1a1aa6a161a8869da84868a1a186f958055f957c53a94da))) else (if page < 9 then (if page < 7 then 0x5f8d7a75e497735c5165757c1472509132247dd15c41f8fbc3df0e8238d0d453188b3126b8724198845f0d90254863e190864e2918652292865a294864a1958a4e1978a561988b262d68b5627e8a0228289fe2818a0e2d384f61408af610a89b62b48b460df837a0e28aba2bf8132056 else (if page < 8 then 0x57155be56a94bd52e54af52a549b521147c498d261497925b495d24c48e122f48910f643cd0ec43990dd43050b942a908e40d103040b502a409901d40290003fd4fde3f34de33784dde3744db5368cd9736248bf4ee619e55518e763658d162f58ba628189b6201853611183960b180e else 0x27fd77d1ff878e55bd56e4191413418d39d417d39b265cf65262130e2658f642644f614a9079138cc7881e34e2e4c78e2d4c2478b481ce2335b82be0ab82ac09f80f703682b405f010490ce42f62ad8a56231865618585b5f257c55f017bd5ee163758d563258bd621573d5cd572d5c8)) else (if page < 10 then 0x57662d2807e0238aee02187f62b98addfae7ec5fb08ab1faf8aa61b986e22aa8a7a29a76d1db00005daf652ded27b19ed17b2de6e7fcde5f8425e6d7fca0ca799a0c9772df85855610e7e021067de1d9a74b5d157451acc679d9746260fba58298323a0181c38bd5723754dd4374c9fe else (if page < 11 then 0x908e421908241f907a41d90624068ff63f58fcde2d53601ad8801b1b0f2dc19722202c7685ba3766da2349dd4dc47d137a74e587e61f58e363921ec634d8c6548c41a3c45d4e325dc2374d1dae7541b837569a6176d5a6d7581b826e05d54877518f33c481633b52fe33bd4b2460dc37 else 0x80dd184254990241550f07e7863346193fa5b5cc376c51d3860910545b6185445086733eb51388279fea77a5aaa895d5f25c0540947f17635d88e1e5e6d79c4a590f9611d4ec5f6175006e58195ffd7fe5de163b615983160c003157498aa620588353be17552416a4635e42d9096424)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x76dc21a528d07890c17654b409ac254d532243056d75c97eb76b10df74f8ad530011ca61cd8af7061d367609d3b26add83380d2e476e11488825a533d358eb825124b61bd8b874f549e637d4cd0fe5b0676298e53de98e10d15ffe0d19a62408565189157ef6544c1269a9d336ea4576 else (if page < 14 then 0x7ec9bf56ce626484160fc5e16284859a14d8529e2878961d278901fc5d822016e35a0f88e209b7bd032d6951a2968a1a196839af47cf9f42827e09d83ed8e985821616e2d8ea7f15fbf7f018e8880e02a6cb1b2863fa02b7069c297509c2e6a95b2b89ec1ea63218a475145da3d79bb1 else 0x6955b787b342154fe43f733c16fd33b8e050c7831d07d81f30c8d2fa4bec338065819850ed43d0ec83b90f303f146496fe46551960fc040306c41950b401c91cb01c66dd419e6eaa04183c9a2a68bddc36c35b0c88dc1cc6c2e17985e22908525ee86fbd9a76fd9a476911a3c7e5600a)) else (if page < 16 then 0x37ad2f40b389e14ef4ce730d542f7fe5113813df435fa1d1d059dc2263893cb4c09b00729d4c57b114e40ca5c21709dc1f6c160e07f45d3f8436188748dd1b6c29ec5709a0c583119bc66f9aa666fe0c38462270845a115892019b3208cb9324cf67331096d16a5d184624729462e20a else (if page < 17 then 0x3a8542b37a642e23012ae7aee22d1ca857417b96db0de9d480238e4690c542d321528315fd7e53b082cf82543db7afc19d7cfdbf00f3420a08bd8115afe24658f503b5cdd77953b929843ed5d45dd1d4142358d443497d449f1aa376655d061c5d25707127174ad4db6c38dfc77c81d4 else 0x174f2f10051610fa09980fd896b4fd019232e01bd0a7c63d0f103a50e48f6c3318cc376543b74ef81f7382e15b3c99e1b30ed27945d898530f10535b890575b8cc9a25a05f306b05a183ce12946283ff382581660fd3ff527dc3b3ed4fd118c46377b546303a195ac56b46361750602))) else (if page < 21 then (if page < 19 then 0x1668cbf083019306b815625981940dc437e0b58c23189061307a0cde16645ff336c17a183d2820a6919453992ce06c05804b193c40f18605419d2f1752d64e82589544c51e2e83094e888b9dea8101a48630986a7f41e5b43d50f85219867430d7187479f8763158724940dea06902e9 else (if page < 20 then 0x310174877382037481d6544fcfbd74f03f3615c1195ff0fbf0de1df153494ca45e917b304ccd74a183900e55b7a0cadfe845dccd433494633d54f8e3a0cf1b6ebd44f7d7c37b6eb16e05b521d87591fb954957f325f437532211810e7037432502e13294321079036e101c2cc165c1a6 else 0x47211b97641a4a4699af57dc11d556dd1d475c1d7747251aa74dd4165f4c1334dd58e04de56ba0df54347619d6d354c5a07529d475145d9776613f355900a55ff4f4f6f7c36d0dc03730dddd8549094e249d587c49d1d7549e17e101fd27a0f783dd5ad0a1b74e8c446f91d6f7535273)) else (if page < 23 then (if page < 22 then 0x5ae0490020d07c4dc5d96603cf515ae537f2b4db7144c4e7450a1373444913244bc6556f962a6313cc4c305159870a14c0487063546c83ba0f7d2cf4df11077679a3f046141976810720e7cc3e4ec12fc475d8ae7f960c082490376fa91cb75fd1c26a49d876e2187082fdb77474cf5c else 0x685498e26494dd15d54c607ec05a53383ca82346410bb098c268c98d6dd89463818df84be4656463518c48c21d081d1c354de008949b18b601d14a84749d174c4d2527da53ad3dd57f54ded3ab6ead37e755d8de6c20ac80d242de76911305d296d14dc84040b497aa7561d76767527d) else (if page < 24 then 0xee22a40b742090dfd93e18f864a1980669198466a3241d62833c39d44e836f420d2f52688957339832c31e9e2b2579455814d62b723d47d58e4c0419ac3c86525f948128d6b7ffe23181f62981881862773c2df0dd832083fc41907347c90dc8f530f154de1f0c3c331a439878a82a6 else 0x243619205d717586471754055015005617ac5e41999d4374903a175005a5488d31d4c805f77468646405cd0a45951283dad488521d64962dc98918b56cb3380ce33389b09689439670953ac4e0188e173d3612c1ccf27cc06586f80f4a4dd13776f8a1441645281)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x7601331322462f16603e25351c417141d4100e97d032e4c0d325d306311221516593824efdc0410043e93d683c630717f9538039e4249536476c61f190c39a6ea11e417bc0ad71202d0489ddad32e895830297fa75ad7fb30386023261ddb7760c961961c064a251e577114d375a94e1 else (if page < 2 then 0x919a466919a466919a466757646691994de1929b4c919a466750a2874946466919a466919a4664012466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a4667bcd27c3156466919a466919a466919a46630e8000 else 0x919a466919a466919a466919a466919a466722a466919a466919a46625aa466919a46604b24665f22466919a4669199068919a4660eee466699a46625c1d85919a466919a466919a466919a466919a46652554fe919a46691981e9919a466919a466919a466919a466919a4660f14957)) else (if page < 4 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a4669199c44919a466919a466919a4669199b9f9199b8c919a466 else (if page < 5 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else 0x530e466919a466547e466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466))) else (if page < 9 then (if page < 7 then 0x919a466919a466919a466919a4669199dc2919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a46691983f0919a466919a466 else (if page < 8 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a46691985da315a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466)) else (if page < 10 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a4667689c0163e6466 else (if page < 11 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a46616b6466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else 0x919a466919a466919a466919a466919a4669199c36919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a4669199b8d919a466919a466919a466919a466919a466919a466919a466919a466)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a46691991b8919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else (if page < 14 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466)) else (if page < 16 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else (if page < 17 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466))) else (if page < 21 then (if page < 19 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else (if page < 20 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466)) else (if page < 23 then (if page < 22 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466) else (if page < 24 then 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466 else 0x919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466919a466)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x1c406202f008c101880bc023c406202f014e202f0148047880c405e02dc405e02d008e202f01680a65e12d9784a65e11f9784465a12996847e5a111ec05e02b005eb01680ac017d80b405600bd602f01680afb01780b40572908fca4223c40d2031014fe037017809f380dc052027ce02f014809f701780a404f84082021008e1020808403384042019008c101080640238408202100fe1010807c0230404201f008e1010807c0330404201f00cc201f00c80463e1198f8446d807c03600bec03e01b005c642235c06e01f00bee01f00b801eb80dc032017ae01f00c805f700f806402ff00c805c00f04062021008cf017807c01f3c05e011007cf00f804401f880b402200d9a02d0088036680b401a00b9a011006802ed0088034017880a40220099202900c8026480a4022009920190088026900c804401324052009003c9008802400f48044012007,0xa4d0a1f09f109c309960968093b090e08f808e208cc08b608a0088a08740847081907ec07be0791077b07650737070a06dc06ae06810653062505f705c9059b056d053f051104e304b604a0048a045c042f041903eb03be039003620335030902db02ad027f0251022401f601c8019a016d0140011200e400b60089005b002d0000) else (if page < 2 then (0xc205102781369e111a701b80bc050027812808c00ecf037813c01f9e05f027803f3c0de05f027e781bc09e04bcf037814409f9e05f028813e9a12da6847e9a111da04d0228036e813408a00d9e04d025802f5813c09a04bb604f026812e92111d20490228026c812408a009d205902481164811c08a009d204902381173813c092047c502a811400b8a04d0228017140aa04d022e2812408a005c5032812408b8a05502481168212fa084b68211fa08446800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c01c0082800c004001040780380180083f80fc06e01ffc06e02f00fff01f80ec03ff80ec05e01ffc07603700fff02080fc03f0407e02f00fc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f3b088ce817407a01f00f00760320154dc23f3605b00f8070037019009802d3605b01d807c03801b80c802dc4082031008f101880a4023c4082031014c101880a4023c406202d008f102080c405b0406202d008f101880b4053880b4052011,0xc300c020bec0b880b590b2a0afb0acc0a9d0a6e0a580a420a2c09fe09d009a2097409460930090208d408a60878084a081c07ed07be078f07600731070206ec06d606c006aa064605e2057e051a04ec04bf049104640437040903db03ad037f0351032302f502df027b02650201019d016f0141011300e500b70089005b002d0000) else (0x7f03b815c06ffc0ee06701bf903b815c06fe40ee06702bff03c81dc06ffc0f2077033dc42c3710a0dc425f71096dc425371088f1037813c05ffc0e206f027f1037819c09fc40de06b027fd036813405bc40da04d016fd03881b405bf40e206d026f103681ac09bf40e206d035c081e40e2069f206902480a7881a4092029f207103480a7c81c40d2049f206903380a7c81a40ce049e206903380a7c81c40d2067b0853ec214db08506c212fb084a6c211fb08466c2111fe05f027807ef815c09e01fbe05b027807f0817c09e01ffe06102f813e040fa06102ee102e813403bf40c205d026fd02e816c09b840ba05b00efd03081740b7840ba05b026c081e40c2059f20590248067c81840b2019c20590248067c81840b2049c205902b8067081640ae049e205102780470814409e011a204f02480470814409e049a204f02680478814409e04d,0xa330a0509d709a9097b094d091f090908f308dd08c708b1089b086d083f081107e307b507870759072b06fd06cf06a006720644061605e805ba058c055e0530051a050404ee04d804c204ac049604800452042403f603c8039a036b033d030f02e102b302850257022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0xb1054829c14bce0b7054829f9c15e0a9053db82bc1520a7e1060828413bc20a104e82470414209d048f0828413a099c105082741334209d04c82478414209f04ee0828413e09da104f82741234209f04e82670417e0a104fdf828413e08fe106e828413bba0bd05082777414209d046d8824411a089b1048823c11ba20cf048823f3c15e091047e7827c12208fa104e824411b9a0ad04e82373413a091046d6827412208d810388184083020790388186040fa061020c081f40e20418103e81c40c30207d03c8186040fa079038c081fc0e20418103f81c40c30207f03e8106040fe07d038c081fc0fa079bf85f6fe179bf85c6fe161bf8536fe141bf847efa179be85c6fa161be8536fa12dbe8447e81ec0b603bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8586f214dbc8526f212dbc8466f2111,0x9c80999096a093b090c08dd08ae087f0850082107f207c3079407650736070706d806a9067a064b061c05ed05be058f05600531050204d304a404750446041703e803b9038a035b032c02fd02ce029f0270025a0244022e0218020201ec01d601c001aa0194017e01680152012400f600c8009a0084006e00580042002c00160000) else (if page < 5 then (0x4041820b9050e082e41620a180830417e0a1c105f82c41430106082fc173820bf05c82870417e0b9058c041fe0c105fff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb04fdf82ec15e09fff05f82ec16f7e0bb05b82bffc1820bf04fff830417e0afff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bff83ec17e0bbbe05e02ec1640aa04d00ebe817c0bc05d82c813403abe05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00dbdc17e0b7053f88304162091f105882a4123820b10548247c41620ad048f883041620adf105882b4153820b105682a7c41620af048f883041620afc105882bc123e20b105782a6c415e0a9048e082c415e0a9f105882bc15b620af0568247041620af056d882bc15a0a9c105f82c415f7e0af055829ec415e0ab053f682b414a08ded05882b411b620ad0528236b41560a5046d882b415608deb05d82bc157d60bb05682afac15e0ad055f883a41620a9b9054829c113d20b1054829ec41520a7044f482a414e0a5,0xc870c570c280bf80bc90b990b6a0b3b0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec0796074006ea0694063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1e20ed0758337f41e20ed075fc83a41920a9f10748324153f20f107482a7e41e20e9064f4839c1920a9f9074839c1930107083641430107083741b3fe0df067827f841be0cf04fff83841be0cffd06e833413bfa0e106e8277841ba0cd04efc8364192099e106c8324133f20e106c8327c41a20cf048f0834419e091f1070834419fa20cf0648247c41a20cf064f0834419e0c9d10678334123c20d10678337b81bc0d0067832818c08eef067823c09fbe0cf047813fbc1be0cf027e7831c11e04fef067831c09fbe0cf063813f3c19608f027ef833c19604fcf065831c09fa20cf047813fbc1a20cf027ef834419e04fd1067831c09fa20cf065813fb419a0c5046ee833418a08ded06e833418ba20cd0628237741a20cd062ee83341960c5eb0678334197d20c90628227641920c5044f483641920c5d10648314113d20d10648317641a20c9062e4831c18a089e9064831c18bb20c906383179c19e0c9063f2833418a045e5064831408b9a0c90628116000c105f02f01700b00204001820bc05c02c0140040,0xc390c0a0bdb0bac0b7d0b4e0b1f0af00ac10a910a610a320a0309d409a509760947091808e908ba088b085c082d07fe07cf07a00771074206ec06bd068e065f0630060105d205a305740545051604e704b80489045a042b03fc03cd039e036f0340031102e202b302840255022601f701c80199016a013b010c00dd00ae00570000)))) else (if page < 9 then (if page < 7 then (0x7081877c0bfba05dd902ce881473409b92049bf01fde80f6e407362031af017d680b6ac05752029a7013d28096840433e01f9d00ecc80664c027220118f007c68036240130107883841830107c83841830107c83c41830107c83c41c30107e83c41830107e83c41c30107e83e41830107e83e41c30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41c30107f83f41830107f83f41e30107f83f41f30107f83ec1effa0f50768376020fd0768376020fd07a8377f41f60ed06efe83ec1ea0dd8083f41f60dd8083f41f60f5fd07d83ac177fe0fd07d82effc1fa0fb075fc83dc1b20b9f907b83d41b3f20f707a83a6020f907b83d7fc1ee0e705bfc83dc1ce0b7ff07c83dc16ffe0f907b839e020fd07883b7c41da0cd056fe83c41da0ad,0x933091e090908f408df08ca08b508a0088b08760861084c08370822080d07f807e307ce07b907a4078f077a07650750073b0726071106e106b106810651062105f105c1059105610531050104d104a104710441041103e103b203820352032302f402c4029402650236020701d801a9017a014a011b00ec00bd008e005e002f0000) else (if page < 8 then (0x78032012607002470032012606002466032012604c0247f030012607e0207e030012607c02060024c0e6040f0060024c0e0040e0060024c0c0040cc060024c098040c8060024c090040fe05b024c0fc036fc05b024c0f8036f805b024c0f0036b604981cc06de00b604981c006dc00b6049818006d980b6049813006d900b6049812006d800b6049810006dfc0ae04981f805df80ae04981f005d5c09303980bbc015c09303800bb8015c09303000bb3015c09302600bb2015c09302400bb0015c09302000bad815c09301b00bbf815809303f00b3f015809303e00b3e015809303c00b2b01260730167802b01260700167002b01260600166602b012604c0166402b01260480166002b01260400165b02b01260360165702b012602e0167f024c0fc023fc04981f0047f009303c008f80126060011e0024c080023b604980d80475c093017008eb012602c011e0026012604000c67831417604f02280ef8a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ca065,0xc2b0bef0bb30b770b3b0aff0ad00a940a580a1c09e009a40968092c08fd08c108850849080d07d107950759072a06ee06b20676063a05fe05c20586054a050e04df04a30467042b03ef03b30377033b030c02dd02ae027f0250022101f201c30187013e0128011200fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1740b601bf605d02dd902b805ea811402b740aa045b2055022fd01e80b7e810407b0407a02dfa03d01dfa03b016c101e80efc80e4033e4072029e4052019f204101cc101c8066080e4053c80dc033c80dc05304072037ea015ea0259402be8057d012f501cf2025f407398057b01b80ced01480967011cb015802e5806c0175806c017b006802e2805400b140120058c0171801e3002f40396f16381ff03e012607e03c7e03e012607c03c7e024c0f8073fc078024c0f8070f8078024c0f0070f004981cc0e1fc0e004981f80c1f80e004981f00c1f00e004981e00c1c00930398183c01c00930380183f819809303f0133f019809303e0133e019809303c0133301260730267003301260600267f032012607e0247e032012607c0247c032012607802464024c0e6048,0x94d092c090b08ea08c908a80887086608450824080307e307c207a107800760073f071e06fd06dd06bd069c068806740661064e063b06270614060105ee05ce05ae059b057a05590539051a04f904d804c504b2049f0487046f043303f703c8038c0350032102e502a9026d023e020201c6018a014e011f00e300a7006b002f0000))) else (if page < 10 then (0x1c50268127f41f20f5eb06582afec1d60abfb07783afb41d60abed075832fec1da0ebef07683af9c18e0a7f7073829fbc1ce0a7f7077839fa41ce0a7f7074839fb41ca0c5e90728317ac1cfd60e5e7072f9824f6c127ae093d5049f203501980c80628213f417a09dbd05682770417a09dbd05d8277e4172099f905c82a6e4152099f906082e704172099c105c82a7e41720b7b905b8267041720b7f405e02e01640a404a7a8297d417bea0b9b9052de82e6b41520a5b3049cd824e5c1272a09393045c9821e4c10bf40f2075f606b015fb035812f781b40d7dc0ce027ee069033e502280974819408bac0479c047940476c09601b,0x7a507820760073e071c06fa06d806b6069406720650062e060c05ea05c805a605840562054d05380523050e04f904e404cf048604640442042003fe03dc03ba0398037603540332031002ee02cc0283026e02590244022f021a01f801e301ce01b901a4018f017a016501440123010200e100c0009f007e005d0049003500210000) else (if page < 11 then (0x344197f4319772f18df2e18d71b17ef1a17e6d315fff41e6eec34fc905fb7e0b577018209d04d0266000c105682a41400408801c40c2029010004401c0088003f01c20de06d03601a80d00666e02e413a09a0464001840bc05802800f804001f00d003b6016e0990498247b819e0be05782a414c091fc076839c1980ace506282f0170093ee05f02c015e0a604774839c17c0b805b824fe01900b804c824c111ce0be05c02dc12603680030417c0bc05b8280081820be05e02e0102031fe07e02f81780bb04980eb701780a004e824ff81f80c004982040e3f00e0060024c102071fe07c03c0180093040ff03e01e00e004982078a0e5064f141fc0cc064024c0fdc507e033019009303e7f03f01f00930408107801ba0cc06002f015809304801780b005002000c001d500930147f833c15e09f049d0018008002080f8060020dc05e0274126091fd070827c13a093f1077839019e093ff070830413e093de050027c12608ec505602a014a093c8054024c120089aa8093c80540260126089e605702a014e093ff067828013e0930475f028013e0930477c03801b20c505c0280127c50668326e007903881b80d006102800c2c008003081780b805001060028413e09302000700316003081780b80580280082f007903b01d00e205801c5800f207103081780b00500107c030011408604201e00817004001c40dc06c0278134061520a004c8258128091,0x105a1042102a10120ffa0fe20fca0fb20f9b0f840f6d0f560f1a0ed00e6c0dfb0dbf0d420d060cb00c740c380bef0ba60b5d0b140abd0a740a1e09e209990950090708be089b0851080707be070d06eb06af0658061c05e005a40568052c04f004b4049c0460042403db039f0349032602c2026b021501be0167010300ad00490000) else (0x7883b01d00d006782bc15b7004001fc0e206c02781340610007903b01840bc05001b807c033a00c805802a014009804882301097004001c40dc04f02680c005bf00da06b035015c0780177903a81c80b7054829ee008003881b80d604d0180046e008003881b80d004d0185f010007d03a01b00b803ceac70303881bc0c804fbf02000fe07d037017807601fc104e826813208ccd05e028013a093eac70307201e40e206a034f5638185c01c808003881b80a004901800b7ab1c0c1c807f037819009fd042020f206081f80e4070e80717037813c05ffc0f207203881b80d006402f01500a003e01d80c0044012eac72d06682f015a0a404600ec05e02beac70307201bc0c804f017fc83c41dc0ec06802c3c41d80e7068033c1600a9d805c027c13a09904b7503681980cb0457f03e01ee0e606b4341fa83401940500254321fa83400a1e60e8c17803ce886ee0b805900e006517886a0d802c45c21983600b1a70c9414802493445d06f017a2f83780bd8d8bf20b601b6362fc82b805d26c1dc06ecbc6350600103811bb41c0060db06c306b015ad4047022001c008e58717073019b961c0c1c8064e2c6ed0720193811b641b405ad606870660133b51cfc1e40f003901c3ab1cb41d406ae8071707501aabf022810c0840050018009a20cba0c802476907e03e00f8078ed073f07901cbab83c80e5c506701038a0ce06071409c040e2830009ddac1fc07ee286edd60689d5c687,0x10ab10550ff10f810f110ead0e570e0e0daa0d530cfc0cb00c4c0c100bd40b7b0aee0a950a3c09fd094008c00867081e07c8077f0743070706bb06890658060d05db05a905780546052104ef04bd049804660434040203c403920360032e02fc02ca027e024c021a01c1018f0150011e00f900d600b30090006d0048003000180000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x1ac41275f81260190088028013f809303e01c0081d58e0607d036819805bd00e07abc1c009303c81680b37804001e40e807103380df6d1abc12607902c8067f81e40c205001b807c033c40498106e80260126018ba00930480043f41ca0bc05c02a4127abc12606a0330193c41d40e9064824eb812606a033019005db80cd05d82b413a093ba009c0498072e8027812601ec680ae0498240082031e820f004981c3a083e0126078f906482dc132093048e682ec14009d049fc83941780b8056824ff01c00bc0500274127c00c804981e40b2019fe07b83a81cc0bc05c02b41272c02680f006002d01500938a0b701bec02e014009904b0253a01bb40e206f03200bff41f20f107703a019e0cdf9074038419e0c90630223ab1c0c2e0080038819009e04d01800a72015009804482181090007883b81ca0c50587b03801700a6049818006dc507803301900930387f030012608103cfe83841980ac04e824f8a0c00498194081fa0f1072034019e0b004982078a0e5060024c0812e01f00dc06002f01500a401df80cc05e027412608cf907382f816e0af049ff03f01e00e00498207ab1c0c1c807903501a4053f00f00700300126081fd07002f0126060016804401b0007883b81d80d0054fe83801ba09303000b402200df90708364126090044f1415809303280b38a065026f0235783681ac0d4e806ed03501980c9e20e406a034419e0c504258010006102c013c09202000ff203501980c50548244113c20cd05e027c13a093ee05f02c015e0aa0474600c204901c0064028011,0x11dd11c51179113d10f110d9108d10360fea0f950f720f400f0e0ec50e860e4a0e010db80d860d540d080cd60ca40c5b0c1f0bd60b8d0b440ae10a8a0a670a1e09d2097c092608a6085d081307bd0773073706ee06b1064e061105ad0564051b04d20479043003cd0383032002d7029a0277023801f901a3013f00e900a000570000) else (if page < 14 then (0x3c01800b105702b0151800b105702b0150090ec06e034019a0ca0464001f20f607a03a01b10007c83d81e80e805c4001f20f607403601717c04001f40f406c02e4001fe0fa07b03b81bd0007f83e81ec0ee05f4001fa0fa07a03b01790007e83e81e80dc05e7c03801b20d606a0263e01b20d606a0320131f00e006c83581a80c8e006c83581a80c804c4a00d003001480980117804001e40ec06802c7e03801ba0da06a03337817c09f04d025811da00b004882381180888003c41dc0ec0740343c41dc0ec0740340161fc0e006f83681ac09e9601b006002d0150033a01b00d00648318111b00b804c8258128088d8050026412c0940446802c01400910470223401400910470230111a00b0050024411c08ce106f03701b00d00504001c20de06c03401410007883b81d80d00584001e20ee07403401610007c83d01d00d805c6402601200890430212000ff07b03b81bc0be8003fc1f40ee06f02fb7814009f04d025811d900a8048022410c084f807803a41cc0e40547803a41cc0e406402a3e01d20e6072032015150098048022410c084fc07803b41d40e40667e03b41d40e406602b3b01780b005682a8119d80bc05802b414808ccc056024011a08a0427e03c01da0e406602b3601700990498247f41c209d0498247f41c20c104e824f8419e09f0498247a81740ac055822bb01820ad0548232000fd07d03b01b91803a816004001900474107e024c0f9d042020c104981f00f1c404e824f80130093010807c023e00ac0498240062029ae04f024c12008f,0x11b21169112010d7108d10430ff90faf0f650f1b0ed10e870e3e0df50dac0d630d190ccf0c860c3d0bf40baa0b610b180ace0a850a3c09f309aa0961091808cf0885083b07f107a7075e071406ca0681063805ef05a6055d051404cb0482043903f003a7035e032202e602aa026e023201f601b9016f013d00f100ce0085003c0000) else (0x1f20e706c034019e0c90446803241820a9050024411d0007e83d01d80e105d82769006802c01400920460045f00fa07a03a01b00b803c9701b807c030017809801d6004001840bc0580280082c008003081780b805802858010006102e01600a00209601b007803001680a80492c03600f005a02a01200325803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f007903b01d00d005801c5e010007903a01a00b0038a601b00b8050026812801910028008002200e006002220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f008003e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b806002f015009801d7003881b80d806802800c2e008003881b80d80680285c010007103701a00a0030b802000e206e03601400612e01f00c005e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500119e0c905802801320910474400a00300100044018008ee06082ec15e0ad0474001fa0f407582ec15b0007c83d81e80c905c7082e013209604a0222e014009d04c8258111b80bc0500274134094dc05e02741340940466e028013a09a04a0232000e106f03701b00d08c016004001900b0022f014009d04d02501190107f03f01f00e00604041fc0fc07803801810107f03f01f00f00704001fa0f40760370179fc0c005f82e815c09ee0060028413c09804857027812008f045021bc01620ae05602a0121d00b805802a414c088e805c02c01520a40447402c01520a60520223d81dc0e8073831814df40ee07603ac1940aa,0x1475141f13c91372131b12c4126d121611bf1168111110ba1063100c0fb50f5e0f070eb00e590e020dab0d540cfd0ca60c4f0bf80ba10b4a0af30a9c0a4509ee0997094008e90892083b07e4078d073706e00697064d060305ba0571052804df0496044c040203b9036f032502db0291024801ff01b6016d012400db009200490000))) else (if page < 16 then (0x4a009203801800a404c024bc02000f207603a01240711002480c00400110070032c207a02f01700b604a00d5f00fe07d03c81c409a03bb001fc0e206102c013c0417e03f81f40e204f01d807efc07f03b01c40c204f01f4001f20f406c0324153e00c0056024c06202f8003c41dc0e806802b7e41c20de06e0340141f809303e01a80cc064f807002a4140099049c600b001f00c804400ff80cc0568274126091fc07c03c0180093040df00fe07d03c81700777804001e40e606801c7602f015a0a90488232000f1077033415a091c105f02a413a0910207603341820ad0548276000c105d82bc1520409600ec05e02d01480330415a09d0498247f419a09d0498246b414009d04982477017609d0498233fc1fa0f907402dfb01760af05682a78419a0ad04e824e000fd07d03b0173fa0f90740360183f20e10500264127f20e104e8264127fa0e104e824c119e20cd05682a413bc20cd04e824c123fc0f807b835816dfc0f7073035816d6c0ae054029c10dcc0b6054029c10dd40ba05702ac115cc0b6057029c10df00f7073035816dfc0fc07d8368175fc0fc07d83a81b5fc0fb0750368175f80fb0750368175f80f807a83901a98005002080f8078038018008002200c0044001fc0f406e02f010407c03c01c00c00410007903b01d00c205e02c0140070020c004001840bc05c028010407c0300106002000e206e028012408203e01e00a7e81e80e206102f0134078020b002000c205e0278124040019ff070830017c09301080640230007f83e41e80e005b82601277006782000e206c02f813c0611802480e004001900b0052e008003881b00d004f0184001fa0f107703a019e0cd,0x133312dc1285122e11d71180112910d2107b10310fe80f9e0f550f0c0ec30e790e300de70d9d0d530d0a0cc00c770c2e0be40b9a0b5e0b220ae60aaa0a6e0a3209f609b9097d0941090508c9088d0851081507d9079d0761072506e906ad0671063505f905bd058104f7046d03f0037302f60294023001cd0169010500ae00570000) else (if page < 17 then (0x7802f812607001b00b80517e04001fc0fa06e02d813c07dd00dda023e7c6ede283e41980c0050024c080018bf02000fe06e03581780760378003841b00d0067827c13bf20f107703b01d00e1067c001840bc05802800e004001900b00523005802480e004001900a00475785801a809303f81f40c205e02a0140092020008f4037681fc0de064027c4009e049018008003201100770833c15e0a004f824ebf0440114086042013c092030016808002200497013c07c03b01800bc05a026ed4703e0617e07f039010007f03e81980c805e02780fa800c003f81040780380180083e41ce0b705902bc12c0368f017809e03e010007c02c011e060e403901a80cc064c680f907883b81a00af01b00a2000c205e02e01400600200088038019fe0f907883b81a00c90584780b604f01f00ec04001f0077f83c41c20de066828013b1002780c00400110060023fc1c20dc06c03401410007083781b00d006002781300908f01fc0c203e010007c03400e9401c40ca03801800a40117e01e20d8068032418c01900880275707140cbabc12607f02f815009fbb01b40d606a6ae0660132fc02b0059b081a8054db60da02d65c06001031a02d806d8d015c02ed0c0c80246d907003680c005ae1066830413a093f605c02b814c09301b00bba083f812607ee282b81260550176af070024c0c17e41ce0c105f024c06dda0ae05602ac1150007e83c41c80cf06682c012769c1900930245a7078024c0e1c20c90548264127c20c904c824c1237c0b705782a4126036e106c030413209380030417c0b005001038417809d04d025011928038819c06e03001480938a0c105b82c815e0a604b4600b0037010007c032008,0x135b130512a1127c12641200119c114510ef1072100e0f670f1b0eb70e6e0dd40d700d580cbe0c5a0c040ba00b540aee0a710a1b09b70961090a08c1085007ec0795072206fd06b1067f065a0635061005eb05c605a1057c0557051804dc04860454041703e50399035d02f902c702950259021d01d40198014e010500ae00570000) else (0x25c0ae03901b80c803e01b80c005e02d00900380097106802b014009104701b00d003c01c00c005a029c004001b808203e01e00e006002f015003b0010007103701b00a004101f00f0070030c004001b808203e01800bc04c0200076002000c205e02e014008203e01e0066000e206e036014007c030017809801dfc0fa07a03c81840bc05c01e00800330007d03d01d00e206e03601a00a003ce0060029013009004001100700300110007903a01a00c205e02c0140070020bc05802780f803e01900b00440117403c01d80c805e02000f80580177e01d80bc0568230082031008c780ae04f01f008003e0190074b80dc04101f00bc05401100744009e04901800a40400110075c01000710370140092041014ff03b01c40c205802780f8041f40e8071030817809a03c0107e83e41e20d006783141600938f017807602000f805801d7c04001fc0fa07402680ee5007902480c00520240044b00e206b01d80c005a024ff07c83d81dc0e106782fb701b007603701780b4053c507c839c1ac0be05c02dc16409e04c7f02b412604101f807f1a03fc1f20be05c024c06d7004001c40dc06c024811406128038812407003001680a4033fc0ae049810407e01fe285c01f809304001c40dc04f02480c005bc506402b8126071037813ee008003e81c40d004f01800b7ab1c5c1d40e603881bc09ff80cf06002000fa071030813c09a04101800830010006102f013c09204101f00f0040019b002000c205e02c0124040011dc05001f00c005e026010004401c00888013c0920300178080032011ff07e83e41ec0c905c7e83d01d60dc06682eee008003881a00ce06102780c25c07103700f806e02f014803a5807d03880ec05e02d01275638181f40e206d0337f033015807e03e81c40db7c03e81e80e806c03080f35803301800ac03e81b4081f80e006d03501780a004e8268128091c680ae05600ec0578d01820b101700b2e008003881b80ce0490180046e008003f81c40d804f0180046000fc07083781b00d4068033013bd58e0617004001f40e206e0320124060011c680cd05d80b8058028d6065d0e28130091ab838a04c0245c010007d03881b809a030008d8023c11005c0278132094040018409e03e018008003e0119601b009a03c01800b4048011,0x1a06196118bc183217a8172b16ae163115b5153814bd144013d1136112fb1297123311cf116b110910a710440fed0f960f3f0ee80e920e3d0dbf0d760d1d0cb90c550c0c0b810b2a0ac60a6d09d6094c08e8086c080807bf0776071206ae0657060b05b5055e050504880449040a03a6034202d1024401f801b90187012300640000)))) else (if page < 21 then (if page < 19 then (0x5e02c013c09203e01b807c0320118003e81d00c205e02d81400760209404001f20d805c01d40600290046801800a404c0200088038018008e204f01f00bc054020008803801130058028008003e019008803000f0007903081780a00490148080033c5088018405a0200088038018008bc05801f00dc05201f00c804401d50068030812406002900c804401db807c03b01800bc05a02400700332e03e417c09602080fc05001f8882000fa06102680c005a0119701b809e03e01b80bc052011f2071030817809202000c8023e81c40dc068030817809a02088013c09203000f80640232803881240700290120046c007f03e818409e04d0104a006e03001480900320079601b009a03c01680a4023f20bb05b82bc15209601b4b007802f016809002200bb801f40e206e0340140061f20f106082f81780af0205e010007f03c81d00b003788014005a02000880380111e030813c07c01f00b0046f008003e81e40b005701bdf010007d03a01840b603b8f017808203700f806401d000710370124052026008dc00fa071034014008202dbc01f40f207102c0124071fe0f1070837014009f049df00fa07a038818409bf20f107703841920b08c01840aa03700f8066d303e419209302080e7f41c20d904e8268133ee0f107483581920b6ff07e830416e0b00207f83c41d80e8070833f2418a0c104e826412dfe0eb06783341760adf907282a414c088e7e0fe07e01f80f9cfc1fc0f003f01c3341760af05682a7c41920ad0548266aa83f015c07c01755507f02b80fc02eaaa0cc0600130081cfc1f80f003e01c2aa833015c04c0176af04981680ac054c905c0280132093e806082b41520a68083c418209303e6af078024c0e16c09303280db81808f8012006102f01600a004d022808003201600880380119e0c004001fc0f4050027810407c038018008002200c,0x154b14dc146c13fb138c131d12ad123d11cc115d10ed107e10180fb40f500eee0e8c0e350dde0d870d300cd90c830c2c0bd50b7f0b280ad10a7a0a2309cc0975091f08c80871081b07d10788073e06f206a90660061705ce0585053c050004c104820446040a03cb038c034d030e02cf02900254021801db01a9017a016200b10000) else (if page < 20 then (0xc681c506082b815009301f807f58197438a055f405e02dc1640ad0548253381600a004f02480c005e0290047c038018a0c10500264127c506082f816e0ae054024f8b83f812606f02780bf2e02e815c0ac015e6830414009d049cb807c03b01800bc05a02600770307801c80e1ab838a005e060f207803900e0064cb80be05c826807402e0166002400b004f024810407c030010006402200ee283e41ec0e806082e016e0a6050825a000e106082f817009d0204001c20c105f02bc122040d5e170079024c10007d03881900a004f02480c3ab1c0c2e008003e81c40c80500278124061abc2c009304001f40c2054028012404001fd5e16004982000fa06102f01500a00490107f83e417c0b805b82c812c036a082000c2050027813408a030010007c02200e8801c409a02f016808002200ed906483141600a0048823a5806c01e00c005a0290064001f20f606483141700b0054dc0100071032814008a030b002000c205e02a81140416004001840aa05002280831a02d815c04101ff5638185c010007d03881b80a0030014ce817407f03e80f807803b01900ab1a02d815c0a8013cb00fa07101e00c005a02a014fb839c17c0b0057823b1b02d815c07f02080ffa01cc0b805b02c015c0a90524400e204901800800320110077703ac1820be05782b411dc541fc0fc03e01c40de04ffe04981c40de064027c001fe0fc07083681b00d40678330193c505f02e016e0ae054024e000f907a03c01b00c806282e0151cfc1fc0fc07903c0102041eac70307303900cc064be82000f207403400f006403001480900332006e02800f806e02f01480800320110076001f40c205e02801340820380180083ab1c0c2e008003e81c40dc05002480c28208003881b8092045018008002200ea8034014006002901200800320110076001fc0e206702f014008203e01800830012005002080f807802900c80440194104001c40dc06102f013408a0300104001c40dc06c02800f006002d0120032000f206803081780a00380100064011e40a004901b80c004001f00c804401d0007d03881b80a003e01d80bc05a00e9203c01800b4054024010004401c00cb603b017809e03e01b80a403e019008e102780f806001f00b004401c008,0x199c1936190418ae183f17e917921746170716cb16671635161015c4156b14d4145613ff13a8130e128111f411671104106c10080fb20f5b0ef70ea00e490df20db30d330cc20c830c1f0bd60b8a0b270ac30a6d0a1409cb094d08f60885082c07e0075506cb064e05ce055004d3045603d9035b02de026101e5016800ec006f0000) else (0x3c01580930480104063e00e0056024c0c0041018c001e20cf06283041780b8058024fa01700b005682a4111e00b60498240082036018e6030017809e04e82601260900464001fa0ec07583701600ad0527802b815809302080c72e87142e00fc078024c10006a034013c091f20bf05b82a4126041018ff83e41e20cf06282c0152093f9074833018a0a9049f802b812609002080c6fc12604101c80c7f01c00bb05002741277401f80e004f824c12204101ef141ca0e00498182e804b012606c02280f006002d012001a000fd07d03d015809301d7c83941780bb0498206e812603ad5e093030817c0a804fbf05a6088038412605001800800320110076af0bf039012608003f81e40e406e03201780a803efd07c83c41c80cf064831415a093fd07c82b4152093ed67410bf03f81f20cd062830412608003f81b80c805e02a00f806e02280030817809e04901800bc040019008e782f814009f049e7830415e0a004f824f1a03fc1f209e049810407f0007c83c41dc0e406803141600938003f41e20ee072034018a0b0049f5638185f01c808003f81f40e8072033019009a03ceac7030b8039010007903881b80a004f026812c08babcafc09302a011c03e01b00b8013ab1c0cc680e4054824c0fe07903b8193ab1c0cd6065d0e285c0100071032014009e030014e282e01500a004c824c121c40bc05002780f806e029010007c0320110075401c40d005002780e006e02900f806402200e8801c40a002900f806402200e8801c40a0029010006402200e8003c41c80cf062830415a093c68100078839019e0c506082f81700a8049813c06d0006082f815a0a902078839019e0c506082f816e0a904980db8183d412608103f81c71a030415e0a904980da000f1072033c18a0c1054824ff81f00be05c02dc126036d5e0cf062830415209304081fc0c35f812604f00f803c0098d01fe0f906082e0126036d5e17f04982000fe06102f01500a003e010007c01dabc12608003f81dc0dc06102f01600a805001f008003e00ed6065d0e281840a204fba00c1050824c0fe079030813c06e01f00e4041ea0e005e028013a093d5e09302f815009e01fc105e02b014009d0498242000f1077039019e0c505802a4127c20cf06082bc13e093c680be05782a4126036,0x1a0e19c5196f18fe18b5185f17ef178b174216b5165f15fc15b3156a152e14e5147f144213c2136b1322130012b412271180111010d40fec0f6f0f330eea0e910e200daf0d080c610bee0b6e0ac70a7109db094408e0087c08180771072706aa065e061205ae055804e504990440039902d8028c01ff01a8015c01060095004c0000))) else (if page < 23 then (if page < 22 then (0x38a0e004981c40a204fba00f8070031418209300c0042bf024c09e02f00780135783f01e009303680b7f01da0bc055024c0750007c83c419e0c5058024f58197438a065cba1c50b8024c100071037013c060029d6065d0e281c40a204ffe07e030417c09301d5d007c838018a0c1054024c12201ce2833c19a0b005682a012609104760024c0fe040017f5638198d01f20e4054024c0c802f013eaf0bf039012608003f81f40dc06402a013c07dfa0fa055024c075fa0f9078030012607101880bfe018009303f810005f8009304801fc08002fd6065d0e2814409e011fd07c83c41b809d04982435707141cb8d038a12e06082d815c0a804981c409e01fd860e0049817c09e01fd5e160070024c10007902f014009e04d010007fab1c0c2f00eb07202000f2071032016008ffa0dc04e824c123fa0f807803001260800205f81800af054824c100079037010006dd58e0617007202000f20710370134060011e283341800ad054024c0e2040018eaf08f03fc17809303e017804001f00b003a200fd07203701920c004e824c0e2050026811408002000f803afc0bc04982000fe07903881b80bc037fa05f02f012603aeac703358197438a17007202000f2071037014006002f8003fc1fa0ee072037817c0b7049f383241600af0548290111ac0cba1c5002fe02f81780af049810407bc507c83d817c0b7049eaf078024c0da06603200b6f014009d04d025010006102f0140060020008803b1b02d815c04101f807f1b02d815c04101f80eef008003e81e40d005801c5f82bc126041018f141f00cc064024c0f1ec0ee073833c1920af054c041f00f706b02fc16de20ee072834018a0b0e283301900ac04980b3b01980b005682a814809304878039412609002080c78a0fc07682fc1760af056824fe015809304801e0082031ee074839c1600af0560238115e20ed074839018a0ad049f3039019e0b605802bc15a0a8049823b8a0f0072824c0e1ee0e606f835817e0b6e406a033c1980c906282c01520a0048823bc01c80cf06602bc1580a90498104063e00ae0498104062029,0x17e6179c173616ea169e165515fe15cc154c150014b7144413d313971317127d124111de1195114c110010aa10850ff80fac0f120e850e490df30d750ce80c770bea0b1e0aa00a6409b0093f08e908b70861081707be071a06ce0682062b05ef05a5054f050504bc0472040f03c60362030c02a9025301d60199015000c600490000) else (0xd006782bc15a0910460222000fa07403881840bc05c02780b4033ab838a08003f81f40f204f01f00ec06e0198003fc1820bc05b82800810006102f012407001900a0046000c10548274122040fa07103701a00a003001480980115c07203701a00c803e01b80c005e02d014804801c00480030416009d04c81023c06102780f804001f00d003bfc1e20ec068033c1820b0bf40ac05401c40620118003e81c40dc05c02801340940300088032000fa079030817809e04d0168066c008003081780b805000cc001f40f206102f014009a02d00ce8033416009f04e824411dab838a16006002000fa06102080f804001f00ccb00fa06b01e00c005e02d0124a00f206701c00c005e0290125e010007d03c81a00ae038d5c1c5028813c023ab838a17005602000fa071037013c061ab838a17004001c40dc06c02780c38a0fe07c03201820be049812006dac0cba1c50660323fc1e20ec068033c1820aff107703ac1c80cf066032418a0be057824c123fe0eb05f02bc12603ad5e11e04f024c0a804f01f00ec03e0190088013fc1700b7053024c06df00e4070833c19a0c8062830012608103cd7e049813c02200f0027f03c015c0930380103c01580a80498104063c508003f81f20f407803801900c10578260127f00b60498104073fc0b6057024c0de036fd07582f01600af0568293f816c09302080fc077e009303c81a80d2064014ff03e016c09303b81a80c9fa0eb05f02f012603ab604f024c08203f01dfb839c1820be05782b411dfe0fd05f02f012603afc07c03141780b8052024ff41e20cf06282c0126081e1066030413a0930467f038418209303f01f00397401c20bc049813402200dbc05001d80dc06002f010007c0320110064001fc0fd07283141780ba049c981fc08002fd5c1c502ae5d0e2824c0fe05f027fd030415409301d6af04982000fe07103201780a003e01800bc05600eba011005c024c0a00300088038019c80e004981a80cc0640307e83e41820b8052024e000f106783141820a9049f141fc0f806082f816e093c680f606082f8126036,0x17c0176a16ed1660160915a6155c14ed143c13f2138e133812ec126211f2119b112b10d5103b0fd70f730f1c0edd0e5d0dea0d790d3a0ce40c4d0c040b6a0b210a970a4b0a0209b9092108e5089c084607fd07a70751070806bf0669062005ca0574052b04d5047c03f3038f0360033b02ef02b3020c0199014300fa00a3004c0000)) else (if page < 24 then (0x1abc23c0e006a015009e03e010007c02c00ed6065d0e28397701800bc05202000f806402200ceac70308882000e204f02680e00600290044400c2049018006402200efb07c03901ba0d405e02e01640ac05402501097e81580a802080c4023800bf0308154082011f907903c41a80cf06283001600a90420046020f90788300023f20f107703901a80d006283001600ad0420047f81f20f506000470010006102a814008a04101f00c0041ee0ea06282f016e0a7049c001fe0fd07903b81c80de05f02de000e206e02e814009a045018008002200eeac703037819009e02fa80340140060029012007c03201100765e06082fc16e03a01b00ba000fa07903b01c40dc0680278134071c0c2f00fc07c03c00e404900ce5d0e285801c009304001fc09e01f00ceb032e87142c008003081780b004f0104001c40dc06c02800f005a0290064001f40f206102f013c09a02d0107e838417809d04d0266e802400dc05002780f806e02f01480800338d015c09e02080fff41e40ed07302b6aa83c019807002679039819a0bc05682a41235541900c00240102aa83f819807e0265d004f007bf81f80f90600046e8047813c05702780f804402000c803a000f207883a01a80cf06282c0109d58e5a0f607903b81d40e8072031814de40ed073033415b740b4e0228003e41ec0f20750360153fe0f2077839019fe40ef072033c15fe40ea0730392b810007d038813c07c03b01800bc05a011e7e0f807903c00f0070f406082e01640ad05482535783f819e08003c81c40a004f02280a404001900880335783f8100079038814009e04501480800320110074001c40dc05002680f006002d0120032000fd07c83d81b00b8cb812e05d02b815806e01f00c001d1803c818404001900b00232e02e816c08003f81e40dc05e01f005bc81840bc03e01b80a403e019008803ae008003c81c40dc05001800a7701840bc03e01b80c005e02900f806401dfe0fd06082dc140040b603f81e40e206e02f00f8070037019005b7017807c03701800bc05202000f806401d6009602000c205e026811407803001680a404110030813406002d010004401dc20dc05e02741340998f017807c03b017807c03200b,0x19251898186617f8176b1714167d163115e8155e1521148a144e13d1137b130a1280123411b7115e10e1107b0ffb0f7b0f0b0e9b0e520dc50d860d4a0d0b0cb50c760c370c120bd60b560ae50a650a290a0409ad097109350906087c083007da0726067f060205b8054504ee046e03f2038e030502bc023201a9011100ad00640000) else (0xafc1c507c036815c09303c01b80bc050020809804001f008803ae816981fc0c0050827412606e03081780a0039008dd007f03f41f20f406683201700ac04e824c0dc06102f014009e041010007c023fc0f807003001700b704f0264126078030813c082036010007c0237401800a104e824c080039008d7e07f83e01800b8054827413209302f010006c02000f8046bf03fc1d60b7057027412606e02f014006002f013008003e0110070012bf024c0dc05e02800f806002f013008003e0110070012bf03fc17e0b704981b80bc05001800bc04c02000f804401c004ff07c83801800a904e826412605e02000e4040011eac6af07e03c012607d03201840bc054028013c09202d0100047e41e20ee076039019e0c506002a4126011ff07e83e419a09d049fc83241700a904c824ff81f20e006002e013a0990498178080036010004401dfa0cd056827412769838a0ff07c83841800b8049810006c02000c8047e41800b8054827c12604001b5d0060827412609003000e6e8030414009d049824007374013a09301c8084023900c105c0274132093fe07c030014009d04c824c080039008d6027413209303c018005974019e0a904e824c1220410160086e8050019a0c0049820008203e01c00c3f816c09302080fc05ff80f807003201800b605702b0126040014eaf0bf03f818009303e81e409a040d5e17c07f03c41a00cf060024c0fa07902c8134081d58e0617c07202000fa07203301900b604dfc07c03901c20cc064830012608103cf142f00f807083001260740260100052019e821c507f83b81c20cf060024c06202f008f02361824c0c205f027f02361858012608003081700a004f0106af2e807142c00c104982000fa061028013c04197438a16004982000f2061028013c041f80cc060827412608cfc06603141820ad054824c11110066832018a0c1049814009e04801800b40400110077e038018209d04982471a174015209302080fc077fe0fd060824c075abc126073aaa0e005b02600c003e01c00dc060029013008003e011d5e0ff05f02f012607c01d6af0b0024c10007903881840bc05001000772e87142c009304001e40e206102f0140041fe0e106c034019e0c105078038019809303001440238a0c105402801320930487141f00f005b02b815809303c00f8076030014df02f015c0ac04980eaf81780af056824c075820bc058829414009d0498242000fd07a03ac1960bc8c015c09202000f8064023ec0be05b829812c036,0x1c681b9a1af319f1191918b317f2170a1656158814e41416138c134312fa1249120d1166110310aa105110050fbc0f3f0ee90e760df60dad0d230cb00c090b7c0aff0a7409e7099b091b0881080107b8075506a3065a060105c505a004ec049304060379032302cd027701df0196014d00ea00a000490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1595 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9270 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000100000004000000000040000008000001004000400100020000004180024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9271 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9271 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9271 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9271 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9271 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9271 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9271 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9271 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9271 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9271 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9271 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9271 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9271 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9271 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9271 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9271 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9271 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9271 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9271 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9271 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9271 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9271 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9271 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9271 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 59, refAt (1536+i.val)<9271 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1595) : refAt i<9271 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9271, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1595) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9271, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1595
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6550242c0eb4090b0aa10242c19dc090b0bb10242c0b84090b06510242c1f04090b060f0242c15cc090b07210242c295c090b0c470242c2a44090b05810242c2cfc090b034f0242c218c090b057d0242c2614090b00bd0242c15e4090b09f10242c3084090b0a010242c14bc090b026d029b4120e06da048384878120e0a3e048385e08120e07fa048382308120e0f7604028216c1a1c085b05890216c31b4085b045f0216c19ac085b01f10216c0794085b0bbd0216c10bc085b042d0241c04240907081d05aa410be09a2042f8095810be15a2042f840e810be162608328216c31b4085b045f0216c19ac085b01f10216c1174085b05330216c1184085b04570216c1a1c085b05890216c1634085b0c4d0216c0db4085b039d0216c134c085b04d10216c1354085b08390216c135c085b04990216c10b4085f042f0241c2074090705af0241c105409070a5f0241c105c0907083d0241c164409070c5b0241c01f4090705d50241c133c0907085901e8410be085a042f8636810be08be042f8335810be03ca042f85de810be03e2042f822e810be0a66042f8230810be08ae042f8343810be0b12042f8626810be06da042f8269810be09a2042f826a810be1072042f82178120e0caa048381f38120e0cee048386378120e1686048383078120e03f20483841e8120e15aa048382fa8120e0bb605a48217c10b4085f03890217c31b4085f045f0217c19ac085f01e50217c2ef4085f045d0217c14cc085f04570217c1a1c085f05890217c1634085f0c4d0217c0db4085f039d0217c127c085f04990217c1344085f0c5b0217c01f4085f04830217c10c4085f01c30217c10bc090b04cf0242c14e4090b04cd02ab410be0d0e042f82c6810be073a042f81cd810be0512042f821780bfa090705330241c1a1c0907067f0241c1284090703710241c25a409070b4d0241c10bc0905007d822e801f60a66007d822b801f609ae007d824c801f609a2007d81b5801f600fa04858532812160122048585f7821fa05ff0bbb017fc134c05ff04d1017fc135405ff0839017fc21e405ff04d7017fc071c05ff01c3017fc0fa405ff0915017fc2d0c05ff0c5f017fc0bfc0be5048385dd8120e0a66048382c48120e0b1a048381ce8120e0cfe048382c18120e0afe048382bd8120e09ae048382528120e09420483824c8120e09a2048381b88120e014e0483804f8120e13a6048384b48120e07920483852b8120e0b6e048384838120e07ca048381ee8120e07d2048382be8120e13fa0483848f8120e106a048382c88120e0b02048386308120e045a0bee8218c14bc086300bd0218c02fc0863013d0441410be0d0e042f82c4810be0036042f81a9810be073a042f824f810be0946042f8266810be09fa042f8526810be05ca042f862e810be15ae042f8391810be14fe042f81a7810be0556042f8585810be0e26042f805e810be0732042f8297810be06e2042f8054810be117e042f840680faa085b06870216c1624085b0c6d0216c117c085b066b0216c0794085b0bbd0216c006c085b01f10216c1174085b05330216c1184085b04570216c1634085b0c4d0216c0d4c085b036d0216c0e74085b04d30216c1344085b04d50216c20e4085b04990216c10b4085f05730217c2ec4085f04830217c10fc085f04850217c121c085f03ab0217c21ec085f03a70217c0eb4085f06650217c316c085f05810217c2b54085f04cf0217c15f4085f05790217c1964085f02f70217c10bc08630bbb0218c2d0c08630a430218c07e4086308f70415410be09fa042f8526810be18ba0c70817bc071c05ef01c3017bc195c05ef068b017bc0bdc085f0529031f410b6093a042d824d810b60932042d8388810b61762042d8217810b60862042d8216816620e2306870388c16240e230c6d0388c117c0e23066b0388c07940e230bbd0388c006c0e2301f10388c11740e2305330388c11840e2304570388c31340e2303530388c0db40e23039d0388c135c0e2304a50388c12840e2304990388c13440e230a6d0388c20740e230a5f0388c0f840e2304170388c16040e2309e90388c24cc0e23057d0388c133c0e2305790388c19640e2308590388c0f440e230bc90388c319c0e2303610388c09240e230b430388c09140e230be90388c2eec0e2307110454c0c2c115302e50454c22a417510859840e821660b02085982be821660af20859826b82166082a085982c8821660d0e0859841e8216607c20859852f8216609a6085982688216609aa0859841c821660b5e085981a982166094a085982508216610b2099385008264e1342099381b88264e04da0993820d8264e1776099384c9829de05ca0a77856b8104a0cb3045d032cc14cc0cb30457032cc29940cb30a01032c429b618da0a6d822f829b60cd60a6d80f2829b6177a0a6d822e829b60a660a6d822b829b60d0e0a6d82c6829b6189a0a6d81a9829b6073a0a6d833f829b60b060a6d82bf829b60af60a6d826b829b609320a6d8268829b618e60a6d8536829de0b6e0a77859b829de105a0a778499829de0af20a7781ee829de0afa0a778559829de13fa0a7785a6829de0b020a77862e829de07d20a7780e1829de13aa0a77809e829de02660a778594829de06d60a7785f7829da165306870594c16241653067f0594c160c1653057f0594c15ec1653049d0594c126c165304990594c14bc165308630594c0dc416530aa90594c2ca417e3083505f8c132c18110a6d8343829b60b120a6d800d829b608ba0a6d8299829b608c20a6d822b829b606da0a6d81cd829b6094a0a6d8250829b616860a6d81b0829b603f20a6d863a829b612660a6d84e9829b606e20a6d853682fc617e20c65863b8319618f20c658632831ee086608ae863cc135418f304d1063cc134c18f3060f063cc19dc18f30687063cc19fc18f3082b063cc0f3418f30579063cc2d3418f30c5d063cc1a2c18f301c3063cc275418f3013d0297431de0b020c7784f4831de0afa0c778632831de0af2082a863ac135418e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3530241c0db40907039d0241c0e6c090704a10241c28cc090707270241c0d34090704830242c13fc090b00c90242c041c090b04850243c1f94090f03f10243c2074090f03ab0243c1024090f007d0243c115c090f05810243c2ec4090f06510243c1794090f03e10243c15f4090f05730243c295c090f04cb0243c1334090f05790243c2cfc090f0c210243c0ef4090f0bbb0243c252c090f08c50243c2d0c090f006b0243c09b4090f03610243c218407a104858343812160b120485821681216090604858083812160736048581ce81216018e0485827f8121606da0485825081216093e0485832181216121e048582c681216089204858223812160cfe048582c1812160afe0485828f8121609ae0485826a8121609a60485824e8121609360485824c8121609a204858251812160f760485849881216090a048781fa8121e0b62048784178121e0c520487848b8121e0a0a048786248121e0b22048782ba8121e0afa048781708121e1682048783e08121e05ce0487841a8121e0b02048783908121e1096048783078121e069e048781f98121e15f2048782f58121e0112098c8242c128c090b042d0242c0db4090b04a10242c127c090b06430242c24c4090b07bb0242c1a1c090b039b0242c0e74090b04830242c0324090b090f0242c0d4c090b0a330242c1624090b0c4d0242c1124090b04470242c1354090b04d30242c1274090b049b0242c1264090b04d10242c115c090b04610242c2cdc090b) (ReplayFast.packedGroup 0 0x241c10b4090706870241c16240907058d0241c31340907))))
def a0 : List (Nat × Nat) := [(62,0xf9067831418009302080e4062011), (379,0xe820f9072033c19a0a904982040c2041), (383,0x7e03e41dc0e4067833418a0c005c02a4126081030810406c011), (534,0x17401800a104e824c072011), (535,0x38a0e0049817c09e01f), (536,0x1800b804f0264128080030813c08203e018008003e011), (577,0x2e8030013a0990498180072011), (812,0xc680930480104072031)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f502d0c1ecc0b430a85026740ec60d0e03b182c780ec600fa03b1833480ec606da03b181ce80ec6094203b1824c80ec609a203b1826480ec603e603b182ab80ec60bca03b1826780ec6125203b1816980ec60cd603b1823380ec608c603b1829980ec616ea03b183be80ec60faa03b180e980ec604e203b1817f80ec6067e03b181a48193205ff04d5017fc134c05ff04d1017fc17d405ff0b150213401f606da007d8343801f6073a007d8269801f609a2007d826a801f61072007d826b801f606a6007d8626801f600fa02ff826480bfe189e02ff862880bfe0aae02ff80f480bfe03ee02ff80f780bfe177a02ff833580bfe08ce02ff823180bfe08b602ff822f80bfe0a6602ff82c580bfe0b1e02ff808480bfe003602ff821780bfe05fe03b1832a80ec6075a03b181f380ec60cee03b185d880ec60c1e03b182b980ec60b0203b1841e80ec613d203b182be80ec60b4a03b182bc80ec6143e03b182fa80ec6162a03b182ed80ec6084e03b1812e80ec6168603b1851180ec606c203b182f980ec6083e03b1803f831a205ff0687017fc01f405ff0353017fc313c05ff01e9017fc2ef405ff01f7017fc07bc05ff066b017fc117c05ff058b017fc10bc05ff0c51017fc042405ff058f017fc118c05ff0533017fc116c05ff036d017fc0e7405ff04c9017fc155c05ff0c4d017fc19fc05ff0583017fc15fc05ff04d5017fc134c05ff04d1017fc0bfc076303b102d0c120c0b43048702d0c14dc0b43060f02d0c24240b43067702d0c20840b43068b02d0c2c540b43016502d0c30b40b4301a902d0c17a40b430a5702d0c2bb40b430bdb02d0c094c07910537822f814de0b1605378231814de0a660537822d814de089605378223814de09a605378268814de09aa0537841c814de10f2053782c0814de0afa053782bc814de143e05378415814de162a05378491814de167a0537803f814de11b2053785248221a090f0347050e4120e07320483850e818820763045f01d8c162c0763042f01d8c006c0763058f01d8c118c0763053301d8c116c0763036d01d8c0e740763055701d8c11240763044701d8c1354076304d301d8c12740763049b01d8c1264076304d101d8c0cfc07630a4d01d8c28740763045701d8c15e40763057501d8c287c0763083501d8c20ac07630b3d01d8c2c54076303b10241c208409070bb10241c19dc090705730241c183c090709e90241c120c090f00350243c0194090f09530243c1664090f00230243c2524090f08d50243c0dc41815048380448120e115a048384e78221a08af039d022bc155c08af058f022bc287408af058b022bc006c08af0109022bc19fc08af04d5022bc134c08af04d1022bc15f408af0581022bc183c08af0909022bc19dc08af0821022bc2c5408af0a19022bc2f5408af0133022bc05cc08af042d022bc0dac08af0089022bc0a0c08af03b5022bc09640765042d81cd810b61362042d839d810b61122042d80738222205ff0687017fc01f405ff0353017fc313c05ff01e9017fc2ef405ff01f7017fc07bc05ff066b017fc117c05ff058b017fc10bc05ff001b017fc314405ff0109017fc163c05ff0463017fc14cc05ff045b017fc0db405ff039d017fc132405ff0557017fc313405ff0449017fc111c05ff067f017fc135405ff04d3017fc134405ff0335017fc285405ff0a1d017fc15e405ff057d017fc160405ff060f017fc242405ff0677017fc0bfc085b068b0216c13f4085b0a4d0216c3174085b07890216c1684085b03b50216c005c085b015d0216c0224085b0b0b0216c0194110102ff81b680bfe073a02ff82ab80bfe08be02ff82c780bfe08c602ff829980bfe143a02ff82be80bfe0b0202ff848480bfe0cfe02ff84fe80bfe0b1602ff800d80bfe021202ff822580bfe088e02ff80df80bfe11b202ff861680bfe111202ff809a80bfe026602ff860180bfe10ce02ff848880bfe06d602ff84be80bfe050602ff812b8295a00fb0c4d003ec0d4c00fb036d003ec1a1c00fb039d003ec19fc00fb04d5003ec134c00fb04a1003ec127c00fb04d1003ec163400fb0589003ec10b400fb0483003ec0dfc00fb0109003ec121c00fb0a33003ec1c9c00fb090f003ec190c00fb07e5003ec0d3400fb0379003ec121400fb0a63003ec2eec00fb0a57003ec14dc00fb0457003ec01f405ff02ff02dbc183c0b6f067702dbc24140b6f068b02dbc2ec40b6f01c302dbc15cc0b6f05b7031fc15e40c7f0ab3031fc27f40c7f0b3f031fc29540c7f073f031fc04cc0ee505b7824f816de184205b78416816de118a05b78137816de08620bbc817fc2eec05ff0589017fc163405ff039d017fc135c05ff049f017fc126405ff04d1017fc160405ff0ad5017fc15f405ff04cf017fc2eb405ff0579017fc0bfc0b6f0c2102dbc20b40b6f08c502dbc09bc0b6f043105de414de06fe05378343814de0b120537833f814de105e05378631814de0afa053784fe814de14aa05808243c1a1c090f05890243c120c090f01090243c0dfc090f042d0243c0d4c090f036d0243c19fc090f05830243c15fc090f04d70243c1354090f04d30243c1274090f049b0243c1264090f04d10243c19ac090f04670243c118c090f045b0243c117c090f05330243c0f6c090f03f50243c16c4090f03a90243c20bc090f062d0243c1414090f05910243c2ec4090f057d0243c2acc090f05730243c1604090f0b3f0243c183c090f06770243c1214090f0a630243c1934090f0bbb0243c1a2c090f0a570243c12bc090f04cb0243c2314090f07890243c0edc090f03710243c09b4090f03990243c2fb4090f03cb0243c0fcc090f0bdf04c341216093a0485824f8121609320485825181216099a04858526812160e36048582f281a7a0907042d0241c31340907036d0241c1a1c0907049d0241c126c0907049f0241c1264090704a30241c120c090b066b0242c119c090b045b0242c117c090b03a90242c0fc4090b05050242c2ec4090b0c550242c2eec090b04cd0242c0b8c0e49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x87702dbc14040b6f03ed02dbc0fc40b6f03b702dbc1f2c0b6f065102dbc14cc0b6f01b702dbc0fdc0b6f0af902dbc295c0b6f014f02dbc064c11dd01f9803e807e60cd201f98343807e60b1e01f981d8807e615ce01f981e5807e603a601f98417807e60b1601f98588807e60afa01f982c0807e6075201f985d8807e60ae601f9833f807e615de01f984fe807e6156601f98314807e60b0601f982bf807e60b6201f981b6807e6094a01f98250807e608c601f9822d807e60a6601f981ed807e618a601f98115807e6140201f980fc816de177a05b781b8816de048a05b7850b816de071e05b782d0816de07e205b7801e816de036e05b7850981fc20b43068702d0c0e740b43049902d0c13440b43) (ReplayFast.packedGroup 2 0xfcc0ec403f303f300fcc135c03f303f500fcc164403f3068700fcc18b403f3058b00fcc135403f304d100fcc134c03f3082f00fcc15f403f3058100fcc183c03f305eb00fcc19fc03f30aef00fcc01f403f3066900fcc112c03f3044700fcc0db403f304a100fcc127c03f301f902dbc0e840b6f01ed02dbc243c0b6f07b902dbc1f240b6f))))
def a1 : List (Nat × Nat) := [(62,0x5d004e824c072011), (252,0x2e803e41e009d04981fc080039), (383,0x1fc0f8057024c0f0040), (472,0xba00c104e824c080039), (534,0x1ac0cba1c50b8044010007f038814009e030010006402200e), (555,0xcba1c508003f81c00c105e02e01580a90498184080036010007c032011), (577,0x1fc0fc072038019e0c506082a4126081), (578,0x3f41f20a90500274126090), (579,0x7c83c41c80cf0628304152093), (667,0xd5c1c507f03f01e00c104982000c205e01c8080032011), (720,0xe4070833c1600a904e824c12208e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24f80918093e16c6024f82968093e16c2024f80ce8093e098e024f82828093e0de6024f852b8093e109e024f80c980fe2048306870120c144c048307e10120c0edc048303f70120c20bc0483067f0120c0dcc048308890120c15f4048305810120c27f40483058f0120c0b640483058b0120c0e74048304d70120c12740483049b0120c1264048304d10120c2bd404830bb70120c1414048302990120c0a74048302410127c0fc4049f0a550127c06f416c9024180fa80906111e0241816281b2203f3068700fcc163c03f302d900fcc162c03f3039d00fcc135c03f3049900fcc134403f3024100fcc07cc03f309ef00fcc07e4049f053d0127c14a4049f036d0127c308c049f034b0127c093c07430bb701d0c0b140743029d036440db606860a3e8127c135c049f04990127c1344049f034b0127c1b04049f029905db407e605b201f9824d807e6093201f98268807e60c7201f98267807e60d9201f9816382a6a00df06870037c0e7400df04a10037c19ac00df006f00fcc12f403f309290625401be0cd6006f80f6801be0d0e006f82c7801be05b2006f803e801be073a006f824c801be09a2006f81d4801be0c52006f85d8801be0ae6006f8037807e603f2024f80e98093e0466024f83998093e0d8a024f80e58133a03f304d500fcc134403f304d300fcc20bc03f3057d00fcc160403f3060f00fcc14cc03f301ed00fcc1f2403f303b700fcc110403f3067f00fcc1a1c03f30ab300fcc135c03f303f500fcc164403f3062900fcc18b403f3058300fcc15fc03f305b100fcc162c03f3039d00fcc127c03f3049900fcc128c03f303cb00fcc2b7403f30afb00fcc2f7c03f3007300fcc0fe403f301f90127c133c049f03ef0127c243c049f080f0127c12a4049f04ad0127c12dc049f08990127c26ec049f03090127c0e54049f032f0127c295c049f0c190127c093c14b50309823580c26112e0309832380c2600e2074c80fcc07b403f307c900fcc1a1c03f3039d00fcc0e6c03f304d300fcc134403f3028500fcc1f2c03f307b300fcc30fc03f306e502ae401be09aa006f8268801be09a6006f8417801be0afa006f82c0801be0c1e006f8299801be03da006f83e4801be076e006f8220801be0d0e006f82c7801be0c52006f8294801be0cfe006f8559801be09ae006f81fa801be0b22006f8316801be0b06006f82bf801be0b62006f816c801be0b16006f81ce801be0942006f824f801be0946006f8262801be10ee006f8393801be0ca2006f80e5801be069a006f852b801be0e42006f8153801be0ba6006f81b5801be0466006f81e5801be112e006f857d801be15ca006f85ef801be0eca006f803781d3200fb0687003ec0e7400fb067f003ec160c00fb057f003ec135c00fb04d5003ec134c00fb04a1003ec127400fb049b003ec127c00fb0499003ec134400fb04a3003ec0db400fb0447003ec112400fb007d00fcc19a403f3030900fcc162c03f3058f00fcc0ec403f301f901d0c0fd4074305b101d0c0ea40743082f01d0c18b40743062901d0c182c0743052901d0c164407430bb101d0c15f407430ab301d0c15cc0743058101d0c183c0743044b01d0c14cc0743045901d0c11940743046301d0c0f6c0743050501d0c0e8408b70653022dc157408b701ed022dc1c9c08b707b9022dc133c08b703ed022dc0de408b707c9022dc0d3408b703f1022dc1f2c08b70651022dc072c08b70105022dc0edc08b703f7022dc295c08b70721022dc0a9c08b705d3022dc0dac08b70233022dc0f2c08b709a7022dc225c08b70afb022dc2b9408b709f9022dc0dc408b70743022dc215408b7007105ad4112e0612044b83438112e0762044b83148112e0b1e044b80fc8112e0a52044b82688112e073a044b824c8112e0c16044b833f8112e0b06044b82bf8112e0b62044b803e8112e0cd2044b824e8112e0936044b81b18112e047e044b82f48112e0cd6044b82338112e08b6044b82828112e10a6044b85358112e0796044b857380fe20613007d0184c19a40613045d0184c117c061305330184c17a40cd501f9803e807e60cd201f9824e807e6093601f9824c807e6076201f980fc80c260a0a0309823280c2608ce0309829980c260bd203a080fcc0ec403f3082f00fcc15f403f3058100fcc0ea403f30bb100fcc15cc03f3067f00fcc1a1c03f309fd00fcc2acc03f3062900fcc0fcc03f3058b00fcc01f403f3066900fcc112c03f3044900fcc111c03f3036d00fcc0e7403f304a500fcc128403f3049900fcc134403f301f90184c0fe4061305b70184c14cc061305e90184c19ac0613045b0184c0f6c06130c530184c274c061302650184c2d0c06130309031fc2ef40c7f0371031fc09b40c7f0a57031fc0d840c7f01fd031fc285c0c7f0a09031fc0f2c0c7f063f0388c0d740e2301f50388c0fc40e23071103bac0fdc0eeb07cb03bac22ac099d0711826b81c4607ea071182c881c460d0e0711831681c460b160711826a81c4609a20711826981c46105e071182be81c460b020711830781c460bd60711833f81c4615de0711828f81c4611b2071180df81c46122e071184c381c46076e0711826582f0a0c7f03f3031fc135c0c7f03f5031fc16440c7f0687031fc18b40c7f058b031fc13540c7f04d1031fc134c0c7f082f031fc15f40c7f0581031fc183c0c7f05eb031fc127c0c7f04a3031fc1f240c7f03b7031fc1fb40c7f096b031fc1dd40c7f034f031fc01c40c7f071b031fc228c0c7f04cd01fb417a6094205e9824f817a603da050082dbc135c0b6f03f502dbc16440b6f068702dbc18b40b6f058b02dbc13540b6f04d102dbc134c0b6f082f02dbc15f40b6f058102dbc183c0b6f05eb02dbc19fc0b6f0aef02dbc18a40b6f036d02dbc0e740b6f04a502dbc12840b6f049902dbc11640b6f046302dbc0f6c0b6f09d302dbc0e840b6f065302dbc2d0c0b6f026d02dbc07b40b6f072702dbc133c0b6f03ed02dbc0d840b6f03cb02dbc0d340b6f07cb02dbc053c0b6f007b02dbc2dcc07ed) (ReplayFast.packedGroup 4 0x526105e01498343805260cfe014981b9805261112014982898052609aa014982688052609a6014982be805260b0201498307805260b1e01498314805260a52014984fe8052609ae014981fa805260b22014983168052605b2014982c580526073a0149824e8052609360149824c8052602920241834c809061596024185908090611ae0241851f8090607e2024181bd809060a0a0241819780906064e0241807f8090614aa024185b18090607f20241836a80906035202418573809060bbe02418528809060cc6024181e58090606e20b4880a4c20bc0293068700a4c19fc0293037300a4c22240293051300a4c1354029304d100a4c134c0293057d00a4c16040293060f00a4c163c0293062900a4c14a4029304d700a4c0fd40293059100a4c18b4029302d900a4c12740293049b00a4c1264029303f700a4c1f84029303b700a4c11cc0293024100a4c0e640293024f00a4c24dc0293033700a4c1414029303f900a4c30f40293049700a4c06b4029301af00a4c28f402930c3b00a4c05240743017503b04093e0482024f81cc8093e0d0e024f82898093e0fc2024f81db8093e0cfe024f81fb8093e1136024f84178093e06e6024f84448093e0afa024f82c08093e0b1e024f83148093e0a52024f84fe8093e05b2024f82c58093e09aa024f824e8093e0936024f824c8093e09a2024f81f88093e0dba024f807f8093e14aa))
def a2 : List (Nat × Nat) := [(55,0x2e803c415009d0498244080018), (62,0x2e80274126039), (164,0x3c41920c0058027412609102000e0052019), (252,0x78830415009d04c024c122040), (295,0x3f01e20e0064830016009d0498244080019), (388,0x31a02b815806e02680ec06002f016809804800e), (438,0xfd07883b81c80d00628304160093), (756,0xa904e8264126091)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44305c5401760992005d8296801761846005d8176801760676005d81a4801760732005d8343801760b1e005d816b80176093e005d82518017603e6005d838d80176069e005d84f7801760f9a005d82c580176073a005d81ac8017609ae005d8269801760932005d826880176047a005d825d801761646005d82ab8017606be005d830380176099e005d82d08017606e6005d81608017603a6005d8367801760706005d8179801760402005d85d4801760b96005d81c28017600ba006f858e801be162a03d6802ec0bfc00bb0b3d002ec162c00bb051f002ec017400df05790037c15d400df082b0037c20d400df0b150037c059c00df015b0037c01dc00df04730037c2efc00df010104c640176092e005d833f80176094a005d8250801760afa005d8579801761112005d8537801760b02005d84d5801760cca005d80c68017617b2005d833980176048a0b2c8006c1354001b04d10006c003400bb005d0037c132400df01f30037c2dd400df09ef0037c14b400df034b0037c0d0c0db9005d800680176047e005d8343801760b1e005d816c801760716005d81ce801760cfe005d8417801760c52005d829480176140a005d802e801be0cf6006f83e5801be1596006f8193801be169a006f817c81b5200bb082f002ec1a1c00bb058b002ec19fc00bb058f002ec18a400bb000d002ec08fc00bb005d0037c0f2c00df01d30037c168400df03f10037c283c00df05290037c0e7400df0a050037c0e6400df057d0037c160400df09fd0037c160c00df057f0037c16c400df05e90037c19ac00df03630037c0b6400df04990037c134400df03950037c093c00df04cf0037c0fb400df01cb0037c2d7c00df01130037c1b1400df06d90037c2ef400df035d0037c0d3400df09d70037c04d400df08010037c0f6c00df08530037c280400df026d038c4017609aa005d82688017609a6005d8417801760afa005d82c0801760c1e005d800680176047e005d8343801760b1e005d8314801760a52005d81ce80176140a005d81cc801760752005d85d8801760ae6005d833f8017613fa005d85598017609ae005d81fa801760b22005d8316801760bd2005d83358017605b2005d82c58017600fa005d824e801760936005d824c8017615ce005d857d8017617be005d81fc8017614d6005d819780176066e005d82828017607ee005d81f880176049e005d83258017614aa005d82678017607da005d80e5801760f6a005d81db8017600ba006f81ae801be007a006f8362801be03a2065a802ec11cc00bb0a0f002ec125c00bb039b002ec2f4c00bb08eb002ec050400bb019d002ec051c00bb00d3002ec215400bb0679002ec03ec00bb0493044e400360d0e000d82c78003605b2000d82c58003600fa000d81ce800360cfe000d824e800360936000d824c8003609a2000d82998003600de000d81ab8003603f2000d8417800360c5a000d8314800360afa000d84fe800360a52000d82c08003600ba000d831c80036099e000d81f6800360f96000d83d9800360396000d8006804e607ee013981f8804e6141e0139852a804e602260139809c805260bf20149836c8052606ba014980e9805260796014980a480686076e01a18181806860fae01a182e980686073201a184b981412029304d500a4c1344029304d300a4c20bc0293057d00a4c16040293060f00a4c135c029303f500a4c16440293067f00a4c160c0293057f00a4c16c40293053300a4c12740293049b00a4c12640293044100a4c11cc0293007300a4c27e40293085500a4c2d6c0293006900a4c1ffc029308d100a4c2b940a090139826a804e609a201398269804e6105e013982be804e60b0201398307804e609ae013981fa804e60b220139833f804e60b06013982bf804e60b6201398299804e6093a0139824d804e60932013981b5804e604660139811d804e60796013981db804e613f201398220804e608e60139842a804e616b601398034804e60ffe01398468804e615ca0504802ec135400bb04d1002ec134c00bb006f002ec0d5c00bb01f9002ec20bc00bb057d002ec160400bb060f002ec0ea400bb0bb1002ec15cc00bb067f002ec1a1c00bb0ab3002ec135c00bb03f5002ec164400bb0629002ec18b400bb0583002ec15fc00bb05b1002ec14cc00bb058f002ec162c00bb007d002ec127400bb049b002ec126400bb0373002ec144c00bb0889002ec052400bb036b002ec08cc00bb023b002ec0f2c00bb03b7002ec2b9c00bb0afb002ec2f7c00bb03f9002ec0174027303f7009cc226c027301a1009cc14b4027306dd009cc0cdc027309a9009cc0b6c027301390282406860a6601a1822080686095201a182638068614ae01a1818480686119601a181b080686168609ba809cc125c02730473009cc1104027304d5009cc13440273037b009cc1b7402730c37009cc26a4027305ed009cc0de402730199009cc068402730aa5009cc2d6c0c3d005d80378017606ae005d80fc8017600fa005d8299801760292005d8119801760796005d85738017607f2005d826a8017609a2005d826980176105e005d82be801760b02005d8307801760d0e005d82c58017609ae005d81fa801760b22005d83168017617be005d833f801761566005d81d4801761762005d82b98017615f6005d811d80176076e005d81b58017606e6005d8444801760b1e005d8314801760a52005d84fe801760b06005d82bf801760b62005d816c801760942005d824e801760936005d824c80176099a005d834c801761596005d81978017607e2005d81bd8017601fe005d852a8017600ba0139809c809060a0a0241808a8090600a6050a809cc14cc02730441009cc1274027302f5009cc2b94027306d7009cc0c2402730323009cc206415c1005d824f801760946005d81ae80176007a005d838d801760cb6005d80eb8146200a704410029c04e400a7013b0029c2d6400a708550029c268400a7005d0029c1d3400a707410029c0d8400a700530120c26ec048303710120c0c341801) (ReplayFast.packedGroup 3 0x5d82698017609a2005d826a801761072005d843c801760732005d81a4801760676005d8176801761016005d83358017600ba01398299804e60a4601398591804e6096a0139813b804e615da01398037804e608da01398069804e6084e013981f5804e61242013981e3804e6113e013980a6804e6092e01398221804e6088201398041804e6133e05ec8069c134c01a704d10069c135401a708390069c21e401a704d70069c02bc01a700d3009cc2e9402730909009cc2dec07c500d380c98034e0fe600d380d78034e0de600d383ee8034e02b603c28037c134c00df04d10037c135400df08390037c161400df067b0037c109400df0b1d0037c26b400df03e90037c04c400df00af0037c009400df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d1009cc135402730839009cc21e40273051f009cc109c02730921009cc0f1c02730bbf009cc06ec02730441009cc020c02730473009cc184402730101009cc26ac1739005d8343801760b1e005d8611801760d2a005d85de801760992005d82968017606f6005d80f98017613de005d83e680176001a005d82c58017600fa005d81ce8017606b2) (ReplayFast.packedGroup 0 0x9cc134c0273))))
def a3 : List (Nat × Nat) := [(6,0xba00f104e824c122040), (41,0x1d58e066340b083fc1c80ae05402580f2072037019007003001780b405200e), (46,0x2e804041f80c104e824c122040), (55,0x3f81f80f8070830416c09303e013c08003b01c007c038019), (105,0x38a0f807802d815809304001fc0fa05c02780ec03e019), (156,0xe283f81f00f006602b012607e03e813c05200c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3990080c0cfc020305150080c181c020304cf0080c0b4c02030a850080c0b04020301d30080c1b3c020302ff0080c2cf4020300d30080c0e0c02030aff0080c051c02030b150080c059c020300770080c106c020305110080c05cc16c5007b8343801ee0b16007b802e801ee0d32007b8217801ee00e2007b824f801ee0946007b8264801ee03e6007b838d801ee069e007b8296801ee13de007b83e6801ee001a007b81a9801ee00fa007b81ce801ee06b2007b81b1801ee15d6007b857e801ee00f6010180808052605fe0149859e8052601a6014986058052615fe014980418052606e2014980a380526162a0149800f8052602ce0149820d80526171e03ea80a3c147c028f091900a3c0f24028f066f01e8404e6094a0139824f804e6064a0139813b812ca02030a570080c08bc020302530080c20240203031f055d401ee073a007b84fb801ee06c6007b8291801ee09aa007b8269801ee06b6007b8369801ee0b1e007b82c5801ee0736007b8252801ee0936007b824f801ee0932007b8268801ee073e007b8034801ee03a6007b8117801ee00e6007b8192801ee0966007b813b801ee00f60101816980406056601018267804060aaa0101826c81eaa00f701d3003dc0e7400f704d7003dc127400f706c9003dc147400f70291003dc14f400f70bab003dc180c00f702c9003dc13ec0d2500738117801ce03a60073826b801ce09aa0073824e801ce093200738268801ce162e00738140801ce099e007385d5801ce095a00738169801ce0d9200738148801ce0592007386028173200e3005d0038c1a6400e3049f0038c128c00e304c90038c07cc00e3071b0038c0d3c00e307cd0038c003400e303530038c1a1c00e3058f0038c162c00e3007d0038c0e7400e303590038c2e3400e30c1f0038c0cc400e30b750038c14cc00e30aeb0038c2bf400e3006f0038c2ef400e300690038c097c00e3022f0404401be03a205188034c135400d304d30034c134400d3042f0034c01a400df03d30037c17d400df03c90037c0f4400df0aff0037c053400df00250037c071400df003d0037c045400df086f0037c115411d50069800f801a6015a00698034801be077a006f81df801be076a006f803d801be02ce0b8e8034c110400d300730034c016c00d3096b0034c1f3c00d301670034c01c400d3062701f14017603e6005d84f7801760f9a005d8264801760d0e005d82c7801760b16005d803e80176073a005d81cd8017606b2005d826a8017609a6005d82508017606aa005d8268801761846005d834a8017605ae005d85de8017600ba006985ba801a60a6600698034801be0cf6006f81d7801be0d16006f8207801be0846006f829c801be078a006f85d8801be0cee006f8308801be019a006f8494801be0106006f82b9801be0c1e006f8335801be142e006f82c0801be0afa006f82bc801be00de010185bc804061826010181f48040605b60101821280406029a010180768040607ae010184ff8040602ce0b708076c097c13b9006f828f801be163a006f858a801be1236006f8117801be13ba006f8140801be04a6006f812c801be097e006f80378295a00d306870034c0e7400d307cd0034c017400d30b750034c148c00d305330034c163c00d30c230034c1a5400d30bbd0034c0b5c00d3049f0034c128c00d304c90034c07cc00d3071b0034c0d3c00d3052d0034c0dec00d309ef0034c003400d3058b0034c01f400d304d70034c129400d304990034c134400d300690076c12fc01db05570076c12cc01db02810076c277c01db04cf0076c1a7401db038d0076c0dac01db022f0076c076401db01d70076c0dc401db02db0076c1dfc01db088f0076c304c01db0ba90076c0b0c01db02bd0076c0ae401db0b3d0076c1b3c01db03830076c034c01db015b0076c11cc01db09cb0076c23f401db00710076c066401db08b90076c1ddc01db01b30076c0e4c01db03d90076c1c0401db001f0076c059c01db036503a04034e078e00d3858a80eca00d306870034c0e7400d307cd0034c017400d30b750034c148c00d305330034c163c00d30c230034c1a5400d30bbd0034c0b5c00d3049f0034c128c00d304c90034c07cc00d3071b0034c0d3c00d3052d0034c0dec00d309ef0034c003400d3058b0034c01f400d3039b0034c135c00d304d50034c134c00d304d10034c2c8c00d304bd0034c12d400d3066b0034c034c00d30c130034c0b9c00d306e70034c14f400d30bad0034c01a401db00ed0080c2774020306b50080c1adc02030c0b0080c1e940203039f0080c13740f3900ed8268803b609a600ed825e803b60dce00ed81bc803b6096a00ed81ce803b606e200ed8139803b604be00ed812b803b6139a00ed852b803b606a200ed807680406076a010181d9804060776010181e18040600f6010180b380406009a01018080804e602b2013980dd823ca01db046d0076c020c01db015b0076c303401db09cb0076c053401db01bb0076c06141549006982c7801a60b1600698269801a609a20069826a801a610720069843c801a60a3e0069826b801a6093a0069824d801a60932006985d2801a6121200698409801a6077e006981f1801a6178a0069824b801a60b02006984f4801a60ae600698220801a608e6006980af801a60afa0069850b801a60272006984e5801a600d200ed8038803b601da014780cc8051e12b2014783bb8051e0b32014781c98051e01c60147835a8051e0eba014781b88051e04be0147812b8051e01e20b98809cc0dac02730073009cc20240273025f01e94034e0b1600d382698034e09a200d3826a8034e107200d3843c8034e09ae00d3809c8034e026200d380698051e174a0147859e8051e12120147832b8051e07c6014780d88051e13ba014782c08051e107a014784348051e004a014780598051e04a6014782be82e5201a70b150069c162c01a7051f0069c059401a701b30069c034c028f0a5700a3c2bb4028f025300a3c0bfc028f03c900a3c244c028f014d00a3c05dc17b1) (ReplayFast.packedGroup 3 0xb748080c162c02030b3d0080c2bfc0203042f0080c0e740203039b0080c147c0203053f0080c2c0c020302ff0080c0dc4020300770080c24640203082b0080c0e940203081f0080c244c020303d10080c0594020305790080c2ec4020300cd0080c00f4020301150080c15f4020305730080c236c020305810080c285c14210077828f801de162a007780b3801de00ee0101820d80406177e010182fb8040602e60b62803dc1a1c00f7058b003dc017400f70699003dc10bc00f70071003dc132400f7052d003dc0dec00f701f3003dc27bc00f707cd003dc003400f7058f003dc0e7400f70499003dc134400f7007b0080c14cc020305e90080c2dd40203023d0080c12ec020306670080c19ac0203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x149003dc01c400f7005d003dc1a6400f704c9003dc14b400f7037b003dc07cc00f709ef003dc1f3400f7000d003dc1a1c00f7039d003dc128400f70499003dc134400f7007b00afc12d402bf055700afc133c02bf092900afc19ac02bf0b0300afc096402bf010100694052600ba0149834c805260d0e014981ce8052606b20149857580526067e) (ReplayFast.packedGroup 0 0xf7))))
def a4 : List (Nat × Nat) := [(46,0x17401f80c104e824c122040), (52,0x7141f00f007002d815c0ac049813c076038014807c03200c), (55,0x1fe0cf050027c126091), (56,0x17401fe0c104e824c122040), (57,0x4001fc0fd06f033c1980c506082f01740af050024c122040), (59,0x1fc0e0066024c10007102f01700a004f02000bc05a019), (61,0x174018209d049824408001f), (105,0x1fc0ae056024c08002c), (118,0x4001fe0e106082bc122040), (128,0x2e807141fc0f807803801980c105b82b812605c02000b403e019), (156,0x8083f41ba0c105f82f0148093), (163,0x1fc0e005b02b812607902800b803e019), (164,0x17401f20c104e824c122040)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76680d9c19fc0367068700d9c20bc036709fd00d9c15f40367058100d9c162c036703f100d9c2954036703f700d9c11cc0367039b00d9c13540367049f00d9c1344036704a300d9c0fbc036706dd00d9c2e1c0367035d0390406860d0e01a182c78068602ee01a180e98068600ba01a1831480686105e01a181ce806860cfe01a1826880686045601a180d0806ce169a01b38303806ce150a01b38169806ce039e06d880d0c17a40343066b00d0c05dc0343022b00d0c19fc0343068700d0c01740343082f00d0c27f40343057d00d0c16040343058b00d0c29540343058f00d0c0664034303b700d0c0fdc034301d300d0c0034034303f300d0c0dd4034301cb00d0c0b3403430b5f00d0c2224034306c500d0c1b6403430bbd00d0c044c0343035d00d0c0d3403430bd300d0c04d40343071d00d0c1a340343002700d0c2df40343011d04884066603a60199834380666073a0199826580666039201998112806660fc20199829680666054e019983ec82ba202ef000d00bbc017402ef03f300bbc135c02ef03f500bbc164402ef068700bbc18b402ef058b00bbc135402ef04d100bbc134c02ef082f00bbc15f402ef058100bbc183c02ef05eb00bbc0ea402ef0bb100bbc15cc02ef067f00bbc2bbc02ef09fd00bbc2acc02ef058f00bbc0e7402ef03cb00bbc2b9c02ef0afb00bbc0fe402ef007100bbc2ef402ef0a0900bbc066402ef035d00bbc07d402ef01ed00bbc073c02ef03f100bbc19ac02ef017700d0c132c0343052d00d0c0dec034301a100d9c2d8c0367017300d9c06cc03ab03f700eac189403ab037500eac0a9c03ab088900eac1f6403ab0ac304ed406ce09aa01b38268806ce09a601b38417806ce0afa01b382c0806ce0c1e01b3826b806ce07ea01b382c8806ce0d0e01b38316806ce07e601b382c5806ce0f9601b38564806ce149a01b381f7806ce15be01b3831d814ca034303f100d0c2b9c034303f900d0c0fcc0343039900d0c06fc0343054300d0c0fdc03430adf00d0c13f403430a4d00d0c1e240343053300d0c0f6c034300b105c4406660d0e019982c78066600ba019981e58066615ce019981fc8066600e2019985de806660cfe01998417806661566019982c5806660752019985d8806660ae60199857d80666001a019981f98066609ae019981fa806660b22019983168066609aa019982688066609a6019982be806660b0201998307806660bd60199857780666093e01998251806660f92019981db80666033201a181628068603aa01a180d0806ce0e3601b38266806ce098e01b381fb806ce14ae01b38056806ce130e01b380d8806ce037e01b383d980fc2034303cb00d0c1f24034307ed00d0c0edc034303f300d0c135c034303f500d0c16440343068700d0c18b40343058b00d0c1354034304d100d0c134c0343082f00d0c15f40343058100d0c183c034305eb00d0c18a40343034f00d0c072c034303ef00d0c0574034301b300d0c068403af03f700ebc1a6403af0ac900ebc05dc10ed01b383e4806ce07e601b38343806ce036201b3834c806ce02ee01b3843b8150a0363039900d8c19fc0363082f00d8c1a1c03630b4d00d8c0fcc036304d100d8c0fdc036307df00d8c06fc036303f100d8c0b6c111d019980068066600ba019981e5806660f92019983f680666076e01998343806660b1e019985738066607f20199803880666177a0199833f80666105e01998559806660b16019981d4806661762019982b98066615f6019981f98066609ae019981fa806660b22019983168066609aa019982688066609a6019982be806660b0201998307806660bd601998577806660c52019981ce80666030a019983358066602ee0199834c806660f660199816b8066605ce019981fb8066615f2019981f780666169a0199823980666033201b18303806c60d8e01b181a7806c6034201b181cc806c60fbe01b1816d8223a0343047300d0c1354034304d100d0c134c0343057d00d0c16040343060f00d0c1a1c0343067f00d0c2bbc0343014900d0c26340343016d00d0c067c0343045300d0c1b44034305ed00d0c016c0343037b00d0c295c034304c702964066605ae0199826a8066609a201998299806660dfe0199822080666139a01998362806661352019981a78066607320b9c80c2c1f24030b068700c2c0e74030b04a100c2c127c030b049900c2c1344030b050100c2c1bfc030b073300c2c133c030b01cb00c2c0b340d89017781f8805de0796017783f6805de076e01778417805de0afa017782c0805de0cfe01778343805de13fa017782c5805de141201778573805de07f2017781f9805de09ae017781fa805de0b2201778316805de09aa01778268805de09a601778307805de0bd601778559805de0c52017781aa805de06ae0177801e805de00f6017780af805de0732017780df805de07ee01778266805de09fa017783c4805de07b601778012805de016201778560805de00da08fe80afc135402bf04d100afc134c02bf057d00afc160402bf060f00afc19fc02bf0aef00afc27f402bf014900afc05cc02bf0b6300afc1dcc02bf078d00afc043c02bf088900afc046c122101498577805260bee014982f08222200f703f1003dc0fcc00f704d7003dc0fd400f70591003dc18b400f7058b003dc135400f704d1003dc134c00f7082f003dc15f400f70581003dc183c00f705eb003dc19fc00f70aef003dc18a400f7049d003dc126c00f70499003dc141400f7061d003dc2ae400f70173060a401c603a2007180f38146200bb000d002ec0d4c00bb0687002ec163c00bb058b002ec0e7400bb051f002ec128400bb04a3002ec132400bb07cd002ec07cc00bb09ef002ec14b400bb037b002ec017400e306990038c01c400f70149003dc14fc00f7007b00afc2bf402bf065b00afc074402bf0a4700afc291402bf025b00afc1acc02bf0b3d00afc034c02bf02ff00afc0df402bf0aff00afc01dc02bf091900afc0f2402bf03d100afc059402bf0b6300afc06a41579) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5a080b5c11cc02d704d500b5c134402d704d300b5c183c02d705eb00b5c020c02d70bd100b5c18ec02d708fd00b5c039402d7016d00b5c067c02d7014500b5c1bcc02d709b900b5c12540cc90005802e8001607ee00058343800160b1e000580bb800160332000581db8001608e600058417800160afa000582c080016001a0005857c8001607e60005826b8001607ea000582c8800160c5a000582c58001609aa000582688001609a600058307800160bd60005833f8001615de000583148001600fa000581cd8001607e2000580d0800160a6600058220800160106000585e8800160292000581a78001602d6000580b68001602e60005852e800160366000581ba800161112000580a780016000a) (ReplayFast.packedGroup 2 0x58343800160b1e000580bb8001603a60005802e80016105e000582be800160b02000580068001607e60005833f800160b16000585778001609ae000581fa800160b2200058314800160c5a0005803e800160736000581fb800160332000581db8001615f200058002805ae03ea016b83d9805ae05ae016b81f7805ae02d6016d8299805b60456))))
def a5 : List (Nat × Nat) := [(2,0x17401f809d0498244100040), (46,0xba00c104e824c122040), (56,0x1fe0cf04f8274126091), (61,0x7141f00f0070030012605e02000c005e020), (164,0x7563819ac0cba1c50b80390100071037013c06002d), (175,0x1d58cba1c5072024c10007103701840bc04f01800b4040019), (187,0xba00ae04e824c122040), (194,0x3c01c80cf06002b814009d04c824c12208e), (204,0x3f019e0af0568274126091), (216,0x1f80f006f03401980c004e824c102040)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5580d580156035e005581e580156158a005583fb80156011e0055852b8015618120055829980156152607c28014c1344005306870014c18a40053079b0014c01740053058f0014c19fc0053082f0014c2d340053000d0014c0fdc005303ef0014c0014005300550014c01640051005d8343801760b1e005d833f80176105e005d85a680176001a005d81fb8017609aa005d82688017609a6005d82be801760b02005d83078017609ae005d81fa801760b22005d8316801760b16005d82f580176000a005d8334801760752005d85d8801760ae6005d855980176167e005d856c8017607de005d824e80176093e005d824c801760946005d81db801760d3e005d804480176002e005d840380176110a005d82548017602d20b0a8014c12740053049b0014c1264005305050014c135c005306870014c18a40053058f0014c2eb4005302cf0014c0564005304d50014c1344005304d30014c20bc0053057d0014c16040053060f0014c0fd4005305910014c18b40053058b0014c17ac005305a70014c19fc005300050014c19a400530ad90014c27f40053007d0014c132c00530b1b0014c0174005308310014c2444005300610014c1994005309a10014c0e140053028b0014c00a400cf07490033c063416ad0029824e800a609360029824c800a60a0a00298417800a60afa002982c0800a609ae002981fa800a60b2200298269800a6094a0029824f800a60706002980a6800a60d9e00298299800a6069a00298408800a6094e002984fd800a60cd600298259800a607b600298338800a6040e002984a3800a60052006785da8019e03060067854e8019e0f16071c8030c050c00c3017905ec40176092e005d826b801760c52005d82c780176175a005d80ac8017609aa005d82688017609a6005d8417801760afa005d82c0801760c1e005d81fa801760b22005d8316801760b16005d82f5801760cee005d833f8017615b2005d806f801760242005d85b3801760eba005d861980176011e005d80d3801760336005d80c4801760796005d829980176158e005d8339830e200b3049d002cc127c00b30499002cc128c00b302ed002cc0bbc00b30721002cc1c9400b304cb034f4015607ee0055824e8015609360055824c801560d0e005582c7801560cfe0055841780156169a0055800a801560a0a0055824b8015609a200558314801560f36005581738015609ae005585d680156001a0055826a8015609a6005582be801560b02005583078015607ea005582c8801560c5a005582c5801560bd60055833b80156000a00558334801560752005585d8801560ae60055855980156167e0055856c801560b06005582bf801560b62005582ba8015607de0055803e80156073a0055825280156093e005584d48015606f20055814d8015605ba0055833580156007a005582998015600aa005981b580166186600598044801660796005981db801660996005982538016613f60059855a801661752005983d2801660416005983788016609e20a96802ac125c00ab04d5002ac221400ab0169002ac063400ab0a53002ac2a9400ab0509002ac00e400ab078b002ac178c00ab038f002ac196c00ab0385002ac1bc400ab026903ce400f6011e003d80a6800f61722003d80c681d7a002b04d5000ac1344002b0333000ac0b6c1351000d81fb800360716000d826a8003609a2000d81cc800360fbe000d82a280036037e000d81f88003605b609a88002c1a1c000b058f0002c0034000b005d0002c0fcc000b0005000ac0054007b03f7001ec1514007b01bf001ec0fc4007b07b3001ec0b5c007b02e700d840056000a001581cc800560d0e001582c78005602ee001580e98005600ba00158417800560afa001582c0800560752001585d8800560ae6001580068005607e60015833f800560b16001585778005613fa00158559800560c52001581ce8005609a2001581ca80056099a0015834c800560f96001585658005607e2001582a18005607de001585a68005606f60015852a80056036e0015827e8005605a6001580b58005607f2001582998005600e2001585de80056142e0015801e8005606ba001580f680056039e00158335800560f12001581ed80056004a001585608005600b20015807580056026e001582858005606f2001580878005612220015806f80056002a005581db80156044a005585bf8015615160055814e80156060e06f8800ac1274002b049b000ac1264002b015d000ac1104002b0083000ac1d74002b0959000ac00540b31003d8343800f60b16003d833f800f6105e003d8559800f6142e003d84fe800f60afa003d82c0800f607e2003d852a800f607de003d8316800f6093a003d824d800f6093e003d824c800f60946003d83e4800f60e36003d843b800f6076e003d81a7800f606ae003d801e8015602ba00558220801560106005583c48015607b6005580128015615820055802c8015600ce005584028015612b200558368801560cca0055803081662000b01770002c0034000b005d0002c0fcc000b04d70002c0fd4000b05910002c1a1c000b062d0002c162c000b04d50002c1344000b04d30002c20bc000b057d0002c1604000b060f0002c17ac000b067f0002c2bbc000b09fd0002c18a4000b058f0002c0e74000b0005002ac133400ab0699002ac1f2c00ab0acb002ac2b2400ab03f1002ac0fbc00ab0b4d002ac0dec00ab0a55002ac05ac00ab0533002ac015402af07c900abc21dc02af03b700abc2d8c02af015d00abc020c02af017303a2401560cfe0055834380156105e005584fe801560afa005582c0801560b160055852a8015609ae005581fa801560b22005583168015609aa005582688015609a600558307801560bd600558314801560b4e005585778015606ba005580e7801560a1e005580b98015615e2005581b58015600aa015780418055e0e92015781db8055e070e015780ab805b60d46016d81058167202d702d300b5c074c02d7022b00b5c181c02d70a8500b5c073c0db1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x89002cc005c00b30967002cc158416150055809180156099600558326801560c4a005581ae80156069e005582878015610a2005584b0801560266005581b580156011e005581c1801560eb60055829980156069a00558261829e20053067f0014c1a1c0053082f0014c2d34005300050014c19a40053058f0014c00a400ab001505dd400a600ba00298265800a60d0e002982c7800a60cfe00298417800a6169a00298006800a607ee0029826a800a609a200298269800a60afa002982c0800a60c1e0029826b800a607ea002982c8800a60c5a002982c5800a60bd6002981f7800a60c5200298002800a60cd20029824e800a609360029824c800a60a0a002980148015607f20055861e8015615b6) (ReplayFast.packedGroup 2 0x2cc134400b304d5002cc00a400b306dd002cc0fc400b30687002cc163c00b3067f002cc20bc00b30b4d002cc003400b303f7002cc001400b30669002cc0ea400b30bb1002cc15cc00b3058b002cc2acc00b30b3f002cc2b6400b303ef002cc127400b30499002cc128c00b303b7002cc1a7c00b3))))
def a6 : List (Nat × Nat) := [(2,0x5d004e824c122040), (6,0xfc06783301920c004982040e2040), (10,0x7f83f01f20e10678330192093), (20,0x5d007e03841980c004e824c0e2040), (30,0x10007903a01c40dc05802800e0052011), (42,0xfc07c83801980ad04e824c10007d03881b80c205e028013402200e), (44,0x5d007e03301800ac04e824c0e2040), (48,0x10007d03c81c40dc06702b813c09a038), (181,0x1c80d406783301920c505782a413a091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1385998004e0956001383668004e0cd6001380238004e107e098a8000c1a1c000306290000c163c0003000d0000c0fcc000305290000c13440003039d0000c12640003060b0000c19fc0003082f0000c2d3400030a3f0000c0004002703f10009c18bc002702e30009c089c002703010009c1fac002703cb0009c1a3c002706630009c2b9c0027031701fc40006099a00018343800060c52000182c780006001a000181f9800060a520001826880006073a0001824c800060c16000181d4800061762000182b9800060cfe0001841780006169a00018002800060cd20001825080006093a0001824f800060946000180008004e06ba001380238004e0e36001383358004e0d3e001383f58004e05320013814e81b2a000306870000c18a40003058f0000c13440003039d0000c12640003060b0000c14a400030a3f0000c0dac0003049d0000c126c0003058b0000c19fc0003082f0000c2acc00030b3f0000c00a4000305050000c2b64000303ef0000c0164000301330000c1cec0003073f0000c2e14000300130000c0edc000305990000c08dc000300010299401660cfe005983438016613fa005982be801660b020059852a80166099a005985a680166093a0059824f8016609320059825180166185600598318801660232005982858016606f600598391801660d3e0059810b801660fd60059834780166062e06628014c1334005306870014c18a40053058f0014c14a4005304d10014c0e74005304990014c182c0053062d0014c1354005304d30014c20bc0053057d0014c16040053060f0014c169c0053067f0014c2d340053058b0014c2b64005304d70014c0fd4005305910014c0fbc0053049d0014c127c005304a30014c235c00530a4f0014c015400530bed0014c0bd400530ad70014c0dac005303b70014c1a7c005303f10014c1b5c0053037b0014c005c0053071b0014c0e1c005302fd0014c0d740053059d0014c2e14005300e10014c03a40eb9000d8002800360cd2000d81d4800361762000d82b9800360d0e000d82c5800360cfe000d8417800361566000d859f800360afa000d82c080036169a000d856c8003613fa000d81f7800360b1e000d803e80036001a002980148016600aa005981f88016614aa0059802c8019e06f6006780338020e0732008381968020e07f2008380418037e0cd600df80238037e16c600df80998037e02e600df85158037e085a00df82998037e011200df852680eda010704d50041c1344010704d30041c20bc0107057d0041c16040107060f0041c19fc01070b4d0041c135c010703f50041c1644010703ef0041c162c010704a10041c127c010703570041c1314010702df0041c21dc01070c5b0041c1b340107035d0041c14cc0107034d0041c023c01070bf902b24019e000a006783348019e0752006785d88019e0ae6006783438019e0b160067833f8019e105e006785598019e167e006780068019e07de006785a68019e00520067802c8019e0b1e0067802a8019e09fa006782668019e15b2006784fe8019e0c520067803e8019e073a006782508019e093e006780338020e0cd6008382628020e05be0083835d8020e053a06cc8033c0dec00cf082f0033c15f400cf05810033c0fc400cf0a550033c0fbc00cf00470033c019c010703b70041c02240107015d0041c005c0107073b0041c14d4010700e90041c043c0107075d0041c037c1221006780238019e09fa0067826a8019e09a2006782698019e105e006782be8019e0b02006783078019e09ae006781fa8019e0b22006785268019e0a66006780478019e000e006785158019e17f2006780998019e036e006782858019e07f2006781bc8019e00ba006785d48019e178e0067818b81bb200bb02f1002ec0c1c0df100598343801660b1e0059833f80166105e005985a68016600aa005981f88016609fa005982668016609aa005982688016609a6005982be801660b02005983078016609ae005981fa801660b2200598316801660b16005982f58016615b20059831480166094a0059824e8016609360059824f80166093200598251801660e46005982a380166069e0059834f8016606ba00598526801660a6600598047801660e76005980b48016615e2005981cc80166036e005983898016607f2005985e3801660432005985d68016605160059817880166060e00598259801660f8a0059838180166098a005983d6801660a62070e802ac13f400ab04cd002ac135c00ab049b002ac126400ab04a3002ac18bc00ab02e3002ac0cf400ab0bcd002ac0b3c00ab02db002ac293400ab0713002ac1aa400ab077f05e3400a6099a002981ca800a609aa00298268800a609a600298417800a60afa002982c0800a60c1e0029826b800a607ea002982c8800a60d0e00298316800a60b16002982f5800a6071600298002800a60cd2002981d4800a61762002982b9800a60cfe00298559800a6167e0029856c800a613fa00298314800a60b1e002981cd800a6093a0029824d800a6093200298251800a61592002982a0800a607320029830e800a6175a00298173800a605c6002985e6800a6059e00298295800a61636002982a3800a60cd60029838f800a6177a002981ae800a606f200298504800a612ea0029855f800a60b320029801a800a601fa00298071800a615820029807d800a6004a0029851c800a607b6002983a7800a606e20be28006c1354001b04d10006c134c001b082f0006c15f4001b05810006c183c001b04d70006c0fd4001b05910006c1a1c001b062d0006c162c001b05eb0006c0014001b06690006c0ea4001b0bb10006c15cc001b067f0006c2acc001b0b3f0006c2d34001b0ad90006c27f4001b03ef0006c18a4001b058f0006c0e6c001b049d0006c126c001b04990006c0fdc001b01590006c003400530029002ac0fc400ab0a55002ac048c00ab0059002ac132c00ab0055002ec193400bb0625002ec141400bb035d002ec0d3c00bb050f002ec05cc00bb013f002ec28ec0eb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3a90000c2ec4000305730000c162c0003067f0000c20bc00030ab30000c2cfc0003057d0000c160400030b4d0000c2b64000309fd0000c160c0003057f0000c16c4000305750000c0fbc0003049d0000c126c0003049f0000c128c000304cd0000c00a4000305050000c0004002703990009c0cbc002703050009c0d04002703f90009c0fc400270adb0009c20ec002703cb0009c004c00b303b7002cc1a7c00b30017002cc1c8c00b3071b002cc0dec00b3035d002cc214400b3036b002cc020400b306d5002cc0be40a65001382668004e000a001383348004e0d0e001382c78004e00fa001381ce8004e09420013824f8004e044e001382ff8004e07060013814c8004e053a001381478004e0cc6) (ReplayFast.packedGroup 2 0x13833f8004e0d0e001384178004e13fa001382be8004e0b02001382c58004e14aa001381f78004e093a0013824f8004e0932001382518004e076e0013834f8004e179e001381ae81c82000306870000c18a40003058f0000c0034000303f30000c14a4000304d10000c0e74000304990000c182c000300050000c19a40003))))
def a7 : List (Nat × Nat) := [(0,0x17401fa0cc0600274126040), (6,0x17401980c004e824c0e2040), (9,0x6e03301800ac04e824c12008003e81e40c2040), (42,0xfd07c838419e0cc0648274126090), (46,0x4001fe0f907a039c1b00c9)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13824c8004e09a2001382678004e0b16001382178004e0036001381ae8004e06f6001380078004e0b1e0013826b8004e09a60013824d8004e0a66001383548004e0d06001380038004e0e7e001380998004e00260067825a8019e097e0067813e8019e04ea006783748019e0d9e0067815e8019e0582006781458019e1752006783d58019e0f4a006785958019e0aaa0067835b8019e00d20067829f8019e01a6006785b18185a0027058b0009c006c002705330009c001c002706830009c003c0027073f0009c04cc002700650009c00d40027039d0009c148c0027049b0009c1264002706a90009c1344002704cf0009c10bc0027037b0009c163c002704d70009c134c002704a50009c127c002704b30009c2c1c002703210009c0ca4002706e90009c1b3c002702bd0009c0adc0027028b0009c2ea4002707010009c0d94002700130033c0a0c00cf03710033c1d4400cf00250033c016400cf0b630033c142c00cf053f0033c045400cf025d01f3401660826005981de8016608120059830d8016602ba06d08009c1294002704a10009c1c2c0027021f0009c086c00270b2b0009c1ad4002708030009c14fc002708d50009c2d8c0027002501f04003e02120c108006c0004001b04c90006c0014001b06870006c163c001b039d0006c135c001b04a50006c1274001b049f0006c1264001b04d10006c128c001b0b050006c0034001f0bb70007c08e4001f069f0007c281c001f05230007c30a4001f07230007c09f4001f05570007c12cc001f05290007c0ca40dad000d8000800360d0e000d81ce800360b1e000d8582800360a66000d826480036000a000d8334800360b16000d826980036094a000d825080036093a000d824f800360932000d8268800360946000d81c18003609be000d8267800361452000d8294800361252000d817a800360d3e000d8503800360cd6000d858f800361852000d83918003603d2000d851f80036177a000d81b58003604fa000d81188003604f2000d800d8003617ea000d84d380036125e000d83778003601a6000d82208003617ba000d808180036021204088000c0014000306690000c1a1c0003058f0000c162c0003039d0000c19fc0003049d0000c126c000304990000c1344000303a90000c20bc000306290000c0fbc00030bb10000c15f400030ab30000c27f400030ad90000c2d34000305730000c160400030b3f0000c0034000303f30000c182c000305290000c0004001f03f70007c003c002700590009c0fc400270a550009c048c002700130033c132c00cf07eb0033c00a400cf06250033c193400cf02f90033c0bd400cf03cb0033c0d3c00cf035d0033c14cc00cf05050033c01e400cf01bd04284004e07de001380008004e07ee0013802c8004e07e2001380918004e0cfe001383438004e105e001384fe8004e0afa001382c08004e0b160013852a8004e09a20013826a8004e0dba001380078004e0c52001382c78004e001a001381f98004e0a52001381ce8004e0932001383058004e000a001383348004e0752001385d88004e0ae6001385598004e167e001385a68004e15b20013824e8004e09360013824f8004e0946001381db8004e0d3e0013800b8004e0c4a001383908004e0ac2001382578004e06ba001380338004e05ea001382828004e037a00128033c127400cf049b0033c126400cf06bd0033c0dac00cf08510033c2c2c00cf01bd0033c04cc00cf05050033c142c00cf0379035d40166001e00598000801660d0e00598314801660b1e005980068016607e6005982948016609a2005981ce80166093200598305801660cfe0059841780166169a005980028016609aa005982698016600b2006781e58019e15ce006781fc8019e05ce006784d48019e0532006781468019e0dae006783f58019e0ab2006783528019e09e6006782788019e05920067835a8019e0de2006783408019e04de0067800a81e9200b3000f002cc000400b303f7002cc1a1c00b30629002cc163c00b3000d002cc0fcc00b30529002cc134400b3039d002cc126400b3060b002cc001400b30669002cc0ea400b30bb1002cc15cc00b3058b002cc19fc00b3082f002cc2acc00b30b3f002cc2d3400b30ad9002cc0fbc00b3049d002cc127c00b304a3002cc00a400b303b7002cc1a7c00b3089b002cc11cc00b30017002cc201c00b304a9002cc016400cf06bd0033c0dac00cf022d0033c2c2c00cf05330033c019412ad00598002801660cd200598343801660b1e005981ce8016609420059824f8016607060059817c8016605320059814e801660a6600598439801660e5200598040801660882005985de8016617ba066a8014c1fac005302270014c2a340d7d000f80008003e07ee000f83438003e0c52000f82c78003e09a2000f81ce8003e0932000f80068003e07e6000f83058003e105e000f82be8003e0b02000f81f78003e000a000f83348003e093a000f824d8003e0732000f85f68003e0a0a000f824b8003e001e0029819b800a607f20029861e800a615b6002980d6800a6035e002981e5800a6187600298469800a6129a0029852b800a607b600298263800a604c605488007c1344001f00010007c1a1c001f06290007c0034001f03f30007c0014001f06690007c2fb4001f079b0007c1274001f049b0007c1264001f05050007c0e64001f03f70007c163c001f039d0007c182c001f03a90007c2ec4001f05730007c162c001f067f0007c20bc001f0ab30007c2cfc001f057d0007c1604001f0b4d0007c2b64001f09fd0007c160c001f057f0007c16c4001f05750007c0fbc001f04d50007c134c001f04a50007c127c001f03f10007c1b74001f07190007c2954001f01230007c004c001f04cb0007c1894001f064d0007c0d3c001f035d0007c2144001f050f0007c0dac001f01330007c1d6c001f034d0007c003c005305330014c2474005304a70014c27ec005302f90014c19ac005306e90014c1c3c005307050014c20fc005305310014c13b40f4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xab01e4401a60976006981ce801a609a60069824d801a60506006980348020e09fa008383958020e0d760083814d8020e0e12008382758020e0486008383d78020e04be07a68034c0dc400d3058b0034c10bc00d3001b0034c003c00d304d50034c134c00d304d10034c019c00d3025f0034c097400d30c1f0034c016c00d3050b0034c045400d303e70034c0f0c00d3040d0034c17d400d30017058c4016e026e005b809d8016e0ea2005b80128016e0792005b81da8016e07c6005b80b38016e00b607408033c12ec00cf058b0033c10bc00cf001b0033c003c00cf053f0033c2d8c00cf01370033c1d4400cf00250033c115c00cf05790033c15d400cf082d0033c287c00cf0101041a4004e073a) (ReplayFast.packedGroup 2 0x1bf04d7006fc134c01bf04a5006fc128401bf04d1006fc2f8c01bf09d3006fc2d0c01bf02bd006fc1ba401bf020303674016e0036005b826a8016e09a6005b82688016e0106005b802d8037e0a1600df81bc8037e022a00df83de8037e07ce00df81e18037e081a00df82fa8037e002e0b188041c02b40107))))
def a8 : List (Nat × Nat) := [(0,0xba00cc0600274126040), (6,0x2e804001e20d00660274126040), (7,0x3c01c00cc049814409e011), (9,0xe284001fa0f007703a01c80e006e83401980c105e02b01500a104c024c12004001c007c032011), (20,0x10007883b81c80d006282bc15a093), (44,0x9603f41e00e006602f015809303000c0054011), (45,0x7e83c01d00cc06082d815c0ac04981840bc05c028013c076030010007c032011), (51,0x5d00e284001fc0f807803801980c105e02b0152093030817008003e010007c032011), (52,0x174038a10007e83c01d00e006603241820bc05802b01520930308170080030010007c032011), (65,0x16c0ae04980fc07601f), (111,0x4001fe0fd07703a01c80e0068033c1920be05c02dc1620a904c024c09e036)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe18070804fe0a66013f808c804fe181e013f8392804fe0cd6013f8354804fe02a6013f832d804fe148a013f8523804fe04c2013f812d804fe04aa013f83d6804fe162e013f8267804fe027e015780ab805761752015d83cf805760516015d8381805760dda015d836780576062607b080abc126402af049d00abc1a7c02af013f00abc055c02bb04ab00aec1efc02bb027300aec13e4152d015380038054e093e015382518054e0992015383928054e06f60153824c8054e093a0153834f8054e069e015383438054e0b160153834b8054e001e015382c78054e073a0153826b8054e09a20153801c8054e0036015382178054e00d2015383ad8054e099e015380178054e006a0153809f8054e02a6015d85d48057602ae015d825580576095a015d825a80576097e015d83df805760e5a015d827c80576062e015d852b80576152e015d829f8057611aa015d81b5805761556015d801280f8202af013f00abc134c02af04a500abc127c02af04d100abc0a0402af021100abc085402af0b0700abc12cc02af06e900abc0c8402af06cf00abc0adc0e010153801c8054e000e015382698054e09a2015381458054e0d9e015381bc8054e0dd2015384008054e02760153825f8054e09fa0153818581caa027f04d7009fc134c027f04a5009fc127c027f04d1009fc2f1c027f0329009fc0864027f028b009fc12cc027f06cf009fc12fc0dd10119800080466001a01198343804660b1601198002804660cd20119834b80466001e0119824c80466093a0119834f8046601c20119829980466069e01198264804660b1e0119803e80466073a0119826b8046609a60119824d8046609a2011981ae8046603d2011980f78046603b6011985de804660cd6011983548046600360119803480466000e01198267804660eb6011980b4804660232013f85e3804fe0432013f8145804fe0d9e013f8374804fe097e0b06808cc162c0233042f008cc006c0233035d008cc14cc0233058f008cc135c023304d3008cc13440233068f008cc1c4c023304b1008cc12b4023304fd008cc1ba4023306cf008cc0a2c02330ba9008cc29cc0233031b008cc0c5c0233036b008cc09e402330223008cc295c023302ff008cc2cf40233053f008cc269c02330083008cc2e4402330a31059a40386069e00e1834b80386099200e18002803860cd200e18343803860b1600e1826b80386097600e1833380386094e00e1851280386121a00e1811a803860ace00e181b88038603c600e185b7803860e0e00e181ae8038603b600e185de803860cd600e181a680386003600e18217803860eb600e1801a803860ea200e180128038601c2011985d480466178e0a728070c0d8401c301fb0070c07f401c303c90070c0f8c01c3007f0070c059c115d001383438004e0b16001380028004e0cd2001380068004e00020013834b8004e001e001382648004e00fa001381ce8004e094a0013824f8004e0932001382688004e0946001382f38004e0e460013838d8004e0cd6001381bd8004e03d2001385de8004e00d2001382678004e002600e18070804660976011983488046606520ba28070c162c01c3042f0070c006c01c3035d0070c163c01c3039d0070c135401c304d30070c127401c3049b0070c126401c305330070c1aa401c300e1008cc0464027f04fd009fc1cac027f06bb009fc0de4027f028d009fc0484027f0283009fc0dc4027f096f009fc04ec027f025d009fc0964027f030b009fc1b4c027f0649009fc1c34027f0c050164404ee07c2013b81f1804ee0a16013b8099828aa024305330090c001c0243035d0090c0dac024302790090c088c0243073f0090c269c0243002f0090c04cc024308010090c142c07c1011982c78046601c20119829980466000e011982c58046600d201198217804660036011981ae8046609ae011982698046609a201198374804660d9e0119815e804660516011985d480466178e011981c28046601d2011981b58046604f201198111804660e7e011984d38046616560119801a804660f4a0119846a804660d6e011980128046605fe0119829f8046607c20119848380466165e098a8074c1a8401d306a30074c12c401d304f903764038609ae00e182698038609a200e1825580386097e00e1813e803860dd200e18350803860d9e00e1814582f1a00d3001b0034c0e7400d3067f0034c135400d304d30034c134400d30ad50034c2ff400d30a890034c155c00d3060f0034c15e400d304bb0034c12d400d304bf0034c19dc00d305330034c20b400d306550034c0534145d001383438004e0b16001380028004e0cd2001380008004e093e001382518004e09920013838d8004e03d2001385de8004e0036001383918004e06f6001382f38004e0cd6001380068004e0d2e001380078004e00fa001381ce8004e0736001382698004e09a20013826a8004e10720013826b8004e093a0013824d8004e093200138009801a609760069803480386082600e181de80386081200e1830d803860b5e00e181d580386082a00e180448038602ba00e1830880386019a00e18585803860cee00e185d8803860b2200e180178038600ca00e180748038602d200e182b9803860bd600e1802c803860eba00e183a5803860e8a00e1821e8038602a600e182cc803860caa00e183f18038609fa00e181bc81aea00d304bb0034c0e7400d304990034c134400d304cf0034c0d7400d3066b0034c134c00d300690070c0dac01c302830070c0dc401c300e1008cc03ac0233025f008cc019c023304fd008cc1cac023306bb008cc1ebc0233029b008cc07ec0e1100eb807580466077e0119803f80eca01d700890075c01d407a500e1812e8038604b200e1859e80386011200d28034c12ec00d3039d0034c126400d304d10034c133c00d3058b0034c10bc00d3035d0034c19ac00d3000f0034c163c00d304a50034c128400d300690070c08a401c302790070c302c01c3005b0070c191401c300df0070c286c01c302490070c07fc160d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70070c1d6c01c301330070c00bc01c3049b0070c126401c306a90070c134c01c304d10070c137401c3028b0070c1a9c01c306cf0070c0de401c306e90070c1ce401c308010070c12fc01c304510070c04fc01c3072b0070c1c0c01c303610070c23b401c3036b0070c03840505013f8183804fe0616013f8310804fe0ee603e08070c137401c3049d0070c126c01c304b10070c0c4c01c30a970070c1c0c01c3021d0070c1eb401c3025103d44004e001a001380008004e0992001380028004e0cd2001383438004e0b1e001382c58004e00fa001381ce8004e09ae0013826a8004e09a60013824e8004e09360013824f8004e0932001382688004e09460013834b8004e001e00138009803860d3e) (ReplayFast.packedGroup 2 0x243058b0090c10bc0243001b0090c1294024304a10090c0a0c024302470090c048402a703e900a9c0f8402a7012301ef404fe097e013f8250804fe06e2013f813c804fe152e013f81b2804fe0416013f828d804fe13c2013f8411804fe07c6013f803f804fe02ce07408070c14cc01c3))))
def a9 : List (Nat × Nat) := [(9,0xba010007e83b81d00d00660274126040), (52,0xe283c01ca0c105e024c0a004f01c007c032011), (112,0x10007e03c01dc0e807383901c00d006783301920c105e02b415009804982400bc05002000e004001f00c804401c00c), (116,0x8003f41d80eb05e02c015a08c), (117,0x1e00ae056024c062011), (140,0x17402000fd07403401980a104e824c11a040), (144,0x1c508003f01ec0e0066030417c0bc05c02b41500a104981600a004001b007c032011), (157,0x1e00e005b024c0bc05c02c014006c029010006402200e), (159,0x38a12e07c83d81e00ec07583a01cc0cc06082fc15a0a8052028412609002780d802200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18381218060e0f5e0183812f826ca01c304990070c001401c3049d0070c000401c300130070c30a401c3069f0070c0d3c01c3000d0070c19a401c306870070c162c01c3039d0070c126c01c305330070c0384030701f700c1c303c0307066b00c1c1aa40307013b00c1c05b40307016900c1c05dc0307015300c1c05e4030704b500c1c0fa4030703df00c1c0f8c030703e700c1c0564030701bb00c1c023c0307014d03c1405e6099201798343805e6073a01798591805e6180e028080bbc132402ef068700bbc163c02ef058b00bbc0e7402ef049900bbc134402ef04bf00bbc193c02ef04cf00bbc18f402ef02db00bbc0af4111d016d8003805b60b1e016d82c5805b60942016d8251805b602ba016d832d805b6148a016d8293805b605d2016d859e805b60d66016d8085805b6011e016d81a881d6202bb000700aec00e402bb001b00aec212402bb075b00aec023c02bb090905aa4054e06e2015380028054e0cd2015380038054e001a015380008054e0d0e015382c78054e0b160153803e8054e09a2015380178054e006a015380288054e1406015381298054e177a0153852b8054e00720153800d8054e004a015384008054e11aa015381bc8054e06fa088e8028c01ac00a304d30028c134400a304d50028c20e400a3005100a9c242402a7065700a9c2a2402a703d300a9c20f402a705a500a9c176c12c9005180358014600ae005182698014609a20051826a80146107200518047801461082005180288054e0caa015382fa8054e0c820153800e8229200a3008f0028c05a400a300570028c147c00a3014d0028c1b8400a3005100a9c013402a7066100a9c246c02a7091300a9c058402a701bb02f8404ee000a013b8334804ee0a66013b8343804ee073a013b8000804ee03ee013b8607804ee0cd6013b8003804ee0932013b824e804ee1852013b834f804ee069e013b8264804ee0b1e013b82c5804ee00fa013b826a804ee09a6013b8268804ee148e013b82a6804ee13be013b8404804ee177a013b825f804ee06d6013b8111804ee0072013b800d804ee1092013b80b4804ee01e6013b85fd804ee07a6013b82fa804ee0216013b80a6828ba01e703e90079c0f7c01e703e30079c0f9c01e703c90079c040c01e701bb0079c059c172100e1829980386093200e1800280386093a00e1800080386002600e18614803860d3e00e181a780386001a00e18264803860cd200e18343803860b1e00e182c58038600fa00e181ce8038609ae00e1826a8038609a600e1824d8038609a200e18251803860dba00e1832680386001e00e182b48038606ba00e180f4803860cd600e1835480386177a00e1800380386003600e182178038600d200e183ad80386099e00e1801a80386026600e18070803ce175200f3809f803ce004a00f38079804ee0dd2013b8367804ee0582013b815b804ee0242013b84d7804ee13ea013b81f0804ee07c6013b81f3804ee022a05068090c0d740243001b0090c10bc0243000f0090c0d3c024300070090c1d6c024300350090c04fc024300250090c008c024300270090c04cc0243039d0090c0e6c024304d50090c0dc4024302750090c1d3c02430b230090c0864024302130090c1c0402430121009dc295c027707a3009dc055c0277025d009dc11dc02770475009d4048604a20121812b8048607d2012181f08048607be012184ad80faa01e700010079c128c01e704d10079c004c01e704d50079c1b7401e705690079c19ac01e704c90079c193401e701e90079c2ef401e704990079c001401e7049d0079c30a401e7069f0079c0d7401e706870079c162c01e706690079c006c01e7042f0079c003401e7000f0079c0d3c01e705330079c001c01e7075b0079c00d401e7007d0079c01a401e704d70079c163c01e7039d0079c133c01e700e10079c2ea401e7013f0079c008c01e700270079c00bc01e7039b0079c129401e7049f0079c12fc01e700f30090c12cc024306f70090c1aec024302150090c0de4024302830090c1ce40243047900ae403ce000200f3825f803ce099200f38009803ce0c9a00f380f4803ce177a00f38251803ce09a200f3826a803ce0dba00f382b4803ce0cd600f3824c803ce000a00f3824e803ce185200f3834f803ce06ba00f38343803ce0b1600f38334803ce003600f38217803ce001a00f38007803ce069e00f38299803ce000e00f383ad803ce006a00f3803e803ce00d200f3826b803ce0b1e00f381ce803ce099e00f38070803ce175200f3809f803ce004a00f38011803ce004e00f380cb803ce026600f38035803ce005e00f3824d803ce0d5200f381cd803ce094a00f38258803ce024200f3837a803ce0d9e00f3815e803ce058200f3815b803ce0b5600f382b5803ce0ada00f380798054e08ea015380a98057609a6015d81b8805760e9e015d80ab8057614ae015d81288057604ae07ae80abc134c02af04d100abc20cc02af05ad00abc135402af049d00abc126c02af049900abc213402af003100abc244402af05a300abc27a402af090500abc166402af0bb102b94054e0b1e015382c58054e056e015381608054e0506015384d78054e042e015381088054e134e015383808054e07d2015381f08054e07be015381f18054e07260938809fc1294027f04a3009fc2354027f0751009fc295c027f0371009fc0834049900f382dc803ce0b8200f3839c803ce089e00f38222803ce08a200f382de803ce0ade00f382e1803ce0b8a00f382b8803ce0b8e00f382e4803ce0b7e00f38079804fe0b6605ba8090c12c4024304bf0090c162c0243000f0090c01a4024304d70090c2ea40243042f0090c006c024305330090c001c0243035d0090c0e6c024304d50090c134c024304d10090c0de4024303130090c1ce40243071d0090c2004024304790090c10d4024300270090c20cc024305ad0090c0484027f0371009fc04fc02a704f500a9c2bdc02a7084d00a9c2d1402a7082700a9c168c02a7083700a9c142c02a7067700a9c048c0d15) (ReplayFast.packedGroup 3 0xe1825080386093600e1826880386097e00e1832780386099e00e185d580386175a00e1849480386167a00e1833580386021600e18070805de0a6601778354805de011e01778003805de02ee018383678060e0c9a018383108060e06f2018381ae8060e03d2018384248060e177a018380998060e02d2018382178060e0ee6018382048060e110a04188070c12fc01c30a250070c243401c302350070c272401c304e90070c090c0f4d001380008004e0992001380028004e0d0e001381ce8004e09a60013824e8004e09360013824c8004e002600e18614803860d3e00e180708060e0976018382538060e144a018384868060e046a018386138060e1646018385b78060e0d72018384e48060e09d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x68700bbc0e7402ef04d300bbc126c02ef04d100bbc155c02ef017900bbc2c8c02ef04cf00bbc07dc02ef01ef00bbc129c02ef06e900bbc1aa40d9d00e1824c80386000a00e1824e80386000200e18614803860d3e00e181a7803860d0e00e182c5803860b1e00e1800980386057e00e181c480386001a00e18264803860cd200e181ce8038609ae) (ReplayFast.packedGroup 0 0xbbc126402ef049d00bbc30a402ef069f00bbc132402ef))))
def a10 : List (Nat × Nat) := [(9,0x5d008003b81d00d00660274126040), (40,0x7142220fc07c03c01980ae049813c07c03801b80a4022008), (112,0xba010007e03e41d00d00660274126040), (121,0x17007e03e01e00cc05b02b812604f01b00c0052011), (144,0xba01c507e03e01e00ee07583801980ca06082fc1780ad050824c11a04f014807c032011), (157,0x17402000fc07803841980be0540274126040), (159,0x23c0eb05e02b412605e010007c02c00e), (169,0x174022210007e03e01c20d006602fc13a09302000dc052019), (171,0xba01c508f024c0ac05402780f807602000f806c01c006), (174,0x38a110078024c09e02900f806402200c), (182,0x5d00e284401e00e10608280126040014806402200c), (187,0x10007e03e01d00d006603181820b804e824c120040), (188,0x2000fc07c03041700a004e824c120040)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13f80a3804fe094e013f811a804fe027e056680a3c1a1c028f058b00a3c10bc028f000500a3c19a4028f000d00a3c003c028f000100a3c12ec028f017700a3c0e74028f04a100a3c1264028f04d100a3c004c028f04df00a3c133c028f092900a3c19ac028f003900a3c01a4028f038300a3c1324028f039b00a3c1274028f049f00a3c0d54028f04a300a3c1a7c028f072300a3c0dec028f007700a3c08a4028f07d100a3c0a0c028f0a5700a3c0dc4028f006700a3c104c028f03bd00a3c1024028f03ab00a3c1054028f041b00a3c105c028f008900a3c1844028f00cb00a3c05940bb10077829f801de167a0077817f801de01a60077803b8051a02ef04d300bbc004c02ef006900bbc038402ef068700bbc0e7402ef04a100bbc000402ef049900bbc134402ef04df00bbc133c02ef092900bbc19ac02ef000d00bbc132402ef000500bbc135c02ef04a500bbc127402ef049f00bbc128c02ef04b500bbc191402ef0b0300bbc096402ef024500bbc139402ef051b00bbc17cc02ef020500bbc080402ef028100bbc2c8c02ef01f700bbc04fc02ef069f00bbc034c02ef072300bbc0dec0201013f85e3804fe0d22013f80ed829ca01c304e302e5401a60d0e006981ce801a6094200698000801a6093200698268801a600260069826f801a6099e00698494801a60cd600698147801a60532006981c1801a6001a00698264801a6000a00698334801a60b1e006982c5801a609ae0069826a801a609a60069825f801a605e20069817d801a6175200698299801a600d200e18070804fe0d2e013f827e804fe160e013f85cd804fe001e013f8602804fe06be013f8291804fe178e013f8376804fe062e013f83d7804fe0232013f85de804fe0da6013f800d804fe0072013f8164804fe132a013f8340804fe06d6013f812c80a0a023301e9008cc096c148d00e1834380386073a00e1800980386093200e182688038609be00e1826780386053200e1800080386099200e182c78038601c20119832d8046603d2011984398193201c304990070c001401c3049d0070c000401c30c290070c1a7c01c3034f0070c01a401c306690070c1a1c01c3039d0070c128401c304d10070c004c01c304df0070c133c01c309290070c19ac01c302fb0070c14cc01c300070070c135c01c302f10070c2ea401c304bf0070c0a6401c303830070c003401c304c90070c163c01c3058b0070c01f401c3039b0070c135401c3001b0070c00e401c3015d0070c00d401c300570070c05a401c300e1008cc07dc0233013b008cc158c02330015008cc0a0402330371008cc0df4023302b9008cc0dac02330223008cc085c02330211008cc1d4402330767008cc2cf402330701008cc00940233048b008cc042c023307a3008cc26ac02330251008cc254407d100e182c580386073a00e1824c8038609a200e1826f80386099e00e1817d803860a6600e180ae80386026600e1802b80386006a00e1801c80386003600e1826b8038605e200e185d480386097e00e1814c8038609a600e1826a80386107200e1843c803860a3e00e1800780386085e00e1809f80386004a00e180708046612120119820e80466178a01198209804660cf6011982c0804660b3e011984ad804660afa011982c3804660af20a148070c00e401c305330070c001c01c303830070c129401c304a10070c127c01c3008f0070c2f7401c309790070c25ec01c3035f0070c113401c303610070c12cc01c303110070c18d401c302450070c0fa401c308d901ef401a6000a00698334801a60d0e006981ce801a6094200698000801a6093200698268801a600260069826f801a6099e00698494801a60cd60069817d801a60a6600698003801a6097e0069814c801a6070600698006801a60b1e006982c5801a609ae006981c4801a6058e00698161801a61756006985d6801a603120069859e801a6177a00698085801a6011e0069800d801a600720069839f801a617ba006980b4801a606be006983a3801a6160e0069844781882002700010009c1324002706870009c0e74002704d70009c004c00d300690070c12fc01c300e1008cc155c023304fd008cc1bdc023304e7008cc2ea4023304ef008cc13dc0dd900698000801a60d0e006982c7801a60b1600698009801a6058e00698161801a60312006985de801a6001a00698264801a6000a00698334801a600fa0069826b801a6093a0069824f801a6093200698251801a602320069834f801a6163e006982f3801a60e4600698007801a6085e00698335801a606f600698034805de1756017785d6805de01a60177859e805de05fe0177829f805de02020177803b8051a02330001008cc1a1c0233058f008cc162c02330013008cc0b1c023302c3008cc062402330bbd008cc0afc0233000d008cc132402330005008cc19a40233007d008cc135c023304d3008cc126c02330499008cc134402330179008cc07dc023301ef008cc1ba40233066b008cc065c023306cf008cc060c023306a9008cc05dc023304a7008cc243402330235008cc0464033704e900cdc2f1c0d4101798000805e60d0e017982c7805e60b1601798009805e6058e01798161805e60312017985de805e6057e01798006805e6099201798002805e60cd20179803e805e6073a01798269805e609360179824c805e609a2017982b3805e6181e01798335805e60d52017980cb805e60d9e017980c1805e60dd20179834b805e2032f039d00cbc1264032f04d100cbc133c032f063300cbc042c00d101898250806260946018980f481aca0307000500c1c19a40307000100c1c12f40307066b00c1c12ec0307053300c1c001c0307049b00c1c1264030706a900c1c12d40307068700c1c162c0307058f00c1c004c030702bf00c1c00340307007d00c1c135c030704d300c1c13440307053d00c1c1b3c03070bab00c1c2eb4030706e900c1c2cf4030701f700c1c1a5c03070b1f00c1c04ec0307008f00c1c0d3c0307037100c1c05b40307005100c1c05a401e5) (ReplayFast.packedGroup 3 0x17984d5805e6011e050280a3c1a1c028f053300a3c30a4028f034f00a3c0574028f003500a3c001c028f003900a3c006c028f04c900a3c0e74028f064d00a3c003c028f042f00a3c14fc028f014700bcc2c8c02f3027500bcc2bb402f308d500bcc009402f303e700bcc262c07c1014782998051e0072014781af8051e0426014784ca8051e161e014780478051e11aa0147801280f8a027f0069009fc004c027f0687009fc0e74027f0499009fc1344027f04df009fc133c027f029d009fc0034027f0001009fc0014027f049d009fc1abc027f013f00a3c30a4028f0c27034f404fe0d0e013f81ce804fe0026013f826f804fe001a013f8034804fe0d5e013f826b804fe1752013f8000804fe0d2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13b8299804ee09ba013b80bb804ee00d2013b8250804ee0002013b8494804ee0cd6013b81c1804ee001a013b8002804ee0cd2013b82c5804ee00fa013b826a804ee093a013b8614804ee0f42013b81a7804ee0d3e013b80ae804ee02d2013b80a3804ee0276015380a9805e607ce017981f4805e607be01798483805e607c6017980dd805e602b2) (ReplayFast.packedGroup 1 0x4ee0026013b8343804ee073a013b824c804ee09a2013b826f804ee099e013b809f804ee05e6))))
def a11 : List (Nat × Nat) := [(9,0x2e804001d00d00660274126040), (52,0x2e804001f20d00660274126040), (59,0x7f03e01e00e006602d815c0ac04981780b8050027810003e019), (112,0xfe07c03dc1d20d6), (140,0x19e0c105b827c13a093), (157,0xba010007f03f01a00cc04e824c08001f), (159,0xba010007f03981a00cc04e824c08001f), (187,0xba010007f03401980b704e824c08001f), (196,0x1bc0c104f827412608e), (203,0xe283c01980c806082f012604f01c007c032011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b3002cc0ddc00b304c9002cc135c00b304a5002cc127400b3049f002cc126400b304d1002cc128c00b3069f002cc281c00b30c29002cc1c8c00b307bd002cc0dec00b300590033c019c00ef036b003bc09e400ef00770049c307c01270be30049c1ad401270bf50049c08a40127005b0049c0f84012703d10049c0ef40127061b058c401de06d6007781bd801de0b1600778217801de003600778252801de093e0077824c801de09a20077829f801de00ee009385818024e0452009382998024e17ea009380038024e15760093839f8024e006a009380998024e11aa009385b18024e004a03e08033c1a1c00cf058b0033c001400cf06690033c000400cf04c90033c003400cf03770033c163c00cf02b30033c0ad400cf02b10033c062400cf0bbd0033c0e7400cf00130033c01a400cf02cf0033c0b4400cf04a10033c24a400cf066b0033c10bc00cf06850033c281c00cf04990033c127400cf069f0033c30a400cf02930033c1ef400cf049f0033c128c00cf07230033c0dec00cf00590033c006c00cf007d0033c0a0c00cf03710033c024c00cf053f0033c01dc00cf02590033c094c00cf0a570033c040400cf0067009dc143c02770533009dc04cc02770007009dc1a0c0e7d010182098040607c20101820d80406082e01018012804060886010180b282e2a00ef058b003bc10bc00ef00d3003bc040400ed0093860f8024e125a0093812f8024e01d60093802d8024e07c2009381e88024e077a0093830d82c6200b3001b002cc134c00b304bb002cc12d400b3027d002cc09d400b30533002cc001c00b30683002cc1cfc00b30065002cc04cc00b300590049c1adc01270c1f0049c0e3c012707a50049c26dc012700830049c016c0127098301f0401660a7e0059803b8016616c6005983018016606ca00588034c000400d306870034c163c00d3058b0034c003400d302b50034c0ac400d301890034c2ef400d302b30034c132400d300050034c19a400d3007d0034c0e7400d304990034c134400d304cf0034c155c00d304bd0034c19ac00d301970034c18dc00d302390034c09f4140d0013824c8004e09a20013826f8004e052a04ce8006c0004001b04c90006c0014001b06690006c1a1c001b058f0006c162c001b039d0006c1284001b049f0006c1264001b04d10006c128c001b000d0009c004c00d303830034c137c00d304cf0034c24a400d302990034c19ac00d300690049c024c0277065b009dc07a402770a45009dc21cc02770a47009dc098402770a07009dc1c6c02770b3d009dc0bfc0277000f009dc14fc02770567009dc0d3c02770533009dc025c02770047009dc106c02770b1501e84025e011e009780038025e0736009785d08025e10920097841e8025e106e009780b48025e135605ee8049c01a4012706870049c0e74012704a10049c0004012704990049c1344012700130049c137c012704cf0049c24a40127066b0049c0a74012702990049c0e0c0127000d0049c0014012706690049c163c0127058b0049c01f4012704d30049c1354012708390049c21e4012704d70049c12740127001b0049c00e40127013b0049c024c012f0c29004bc26a4012f034f004bc1a7c012f000f004bc10bc012f0c27004bc14cc012f06af004bc001c012f015d004bc1394012f002f004bc025c027f0a2f009fc2004027f0413009fc045417490097804a8025e07ce009781f48025e07c6009780dd8051a012b04b505a14024e0276009380348024e0d0e009381ce8024e00260093826f8024e001a009380008024e01260095825a802560c8a0095812e80256168600958496802560aa60095810281aba012706870049c162c012700010049c1a5c0127042f0049c0014012706690049c00340127000f0049c0e74012704a10049c1264012704d10049c004c012704df0049c133c012709290049c19ac012700390049c006c012700690049c0e0c0127007d0049c19fc012704d70049c1354012704d30049c024c012b03e7004ac20b4012b03e5004ac0f7c012b03a7004ac241c012b03e3004ac0f84012b0579004ac1644012b0bb1004ac0714012b0115004ac15f4012b0573004ac051c012b0bd3004ac1604012b0007004ac19f4012b0141004ac062c012b060f004ac14cc012b00e3004ac17ac012b02f3004ac03ec012b0acd05d44024e0d0e009381ce8024e0b16009381cd8024e0b1e009380008024e02760093860f8024e073e0093834b8024e085e009380028024e0cd2009380068024e001e0093826b8024e00260093826f8024e175a009382508024e0932009382688024e099e009384948024e0cd60093801c8024e0036009380348024e00fa009382698024e09aa0093841c8024e004a009382218024e01560093846a8024e012e0093804a8024e0126013f821f804fe071e013f8247804fe1762013f82b9804fe027e0177832a805de081a0177820f805de085601778308805de1462017782d2805de0a6601778179816a2027f042f009fc006c027f0c1f009fc00e4027f0025009fc2354027f0137009fc00dc027f00ab009fc110c027f000f009fc0e74027f0499009fc1344027f04df009fc133c027f0383009fc135c027f013f00bbc14cc02ef02f300bbc2ea402ef038500bbc0c5c02ef06ef00bbc097c02ef015300bbc045402ef0b9700bbc141c02ef073700bbc19f402ef03d300bbc113c11cd015382048054e0c220b08809fc006c027f0363009fc28bc027f0b930209404ee0d0e013b81ce804ee0942013b8000804ee0932013b8268804ee0026013b826f804ee099e013b8494804ee0cd6013b8002804ee0cd2013b801c804ee0b16013b800d804ee00d2013b81c1804ee001a013b803e804ee0736013b8269804ee09aa013b841c804ee10f2013b828f804ee09ae013b80bb804ee027e013b8179804ee0a66013b8003804ee02760153834b8054e001e015382178054e0a7e015380a38054e004a015385178054e178a015382098054e174a0153808a8240a028f03e700a3c262c07c1) (ReplayFast.packedGroup 3 0x36b003bc0ddc00ef039d003bc128400ef0069003bc24a400ef02cf003bc1a1400ef066b003bc016400ef0235003bc14cc00ef0007003bc1cfc00ef0035003bc088c00ef042f003bc0acc00ef04c9003bc129400ef04a3003bc27d400ef06b7003bc0e3c00ef0067003bc295c00ef0c1f003bc093400ef021106144019e0036006781ce8019e0736006780418019e11aa006784718019e0e9e006784c18019e0046006780ab8019e019603de802cc001400b30669002cc000400b30687002cc163c00b3058b002cc003400b302b5002cc0ac400b30189002cc2ef400b3039d002cc128400b30069002cc24a400b302cf002cc1a1400b3042f002cc19ac00b30293002cc0b4400b3053d002cc004c00b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77811a801de0a6600778003801de0e7e0077801a801de085e007781cd801de00ee009381b88024e04ba0093812b8024e0ea2009384718024e0e9e0093852b8024e004a009380118024e02ae0093806580f7a00ef0005003bc19a400ef0687003bc162c00ef0001003bc163c00ef000d003bc0ad400ef02b1003bc062400ef0bbd003bc006c00ef) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x778006801de056a00778158801de0312007785de801de0036007781b5801de06ee007781ce801de094200778034801de125200778167801de0d0a00778335801de00b2) (ReplayFast.packedGroup 0 0x778002801de0cd200778343801de0b1600778000801de0b1e))))))
def a12 : List (Nat × Nat) := [(6,0x17402000d00660274126040), (9,0xe9068833018a093), (44,0x17402000cc0560274126040), (51,0x2e8071423c0cc05b02b812607602f013c076029010007c032011), (52,0x17402000cc0640274126040), (59,0x2e804001fe0cc0588274126040), (74,0x1fe0c105b8298126036), (75,0xe283f819e0cc04982000f2071034014009e029010006402200c), (128,0x1fc0f8078038016c093030017809e03e01d80e003e019), (169,0xe283901c00cc04981a80cc060)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb10071c0f2401c7057d0071c15cc01c70bab0071c160401c705990071c183c01c709110071c038c01e706770079c00cc01e700f3009dc1ec4027703e7009dc2e7c02770533009dc2a7c027709a1009dc050c02770175009dc2f640277068b009dc1a5c027703e1009dc019c02770115009dc062c0dbd00f3826a803ce09a200f38269803ce105a00f382bc803ce0afa00f382c0803ce0c1e00f3833b803ce073200f381c8803ce069200f38344803ce07c200f385ea803ce024600f380c881fe2012706870049c162c012704c90049c065c0127053d0049c163c0127039d0049c0e6c012704d70049c1354012704a50049c12840127049d0049c127c012704990049c12d4012700770049c0d240127033f0049c30a40127064d0049c1a7c0127027b0049c2bb40127054f0049c091c0127039f0049c2ea40127030f0049c1e8c012704b30049c27ec012702130049c0864012709f50049c2eac012709af0049c0aec0e0100778343801de0b1600778264801de032e0077829e801de0732007782c7801de094a0077824f801de09a200778251801de16060077812c801de04f60077859e801de05fe00778503801de0e3600778085801de069e0077803b8024e0d2e009383cd8024e13f6009382998024e029a0096803bc042c00ef0399003bc1a1c00ef04a5003bc127c00ef0a0b003bc04ec00ef09fb0299401a6001a006981cc801a6000200698264801a6000a00698334801a60d0e006982c7801a60b16006981ce801a609ae00698252801a609420069824e801a609320069819c801a6066a00698198801a6067600698138801a6185200698326801a6001e006981a7801a60d3e006981ae801a603d2006980f7801a604fe006985de801a60cd6006982ab801a616460069800d801a6085e006985d6801a6094e00698109801a6043200698299801a602ba0069801a801a602660069802c801a611aa00698012801a600ce006985a1801a6048e006985f2801a613ea00698195801a6135e0069815d81c0200cf03e30033c20b400cf03e10033c0f9c00cf0c1502bc40166094a0059825180166049a0a568006c0004001b04c90006c0014001b06690006c1a1c001b058f0006c162c001b007d0006c0e74001b04a10006c003400b30377002cc0acc00b302b5002cc0ac400b30189002cc2ef400b30013002cc01a400b30929002cc14f400b302cf002cc0b4400b30297002cc0a4c00b3066b002cc10bc00b30685002cc016400cf00770033c04fc00cf05330033c024c00cf01210033c051c00cf00f30033c12fc00cf06f50033c0a0c00cf038f0033c095c00cf0067052b40486096a0121812e80a0a01e7007d0079c001401e706690079c000401e7000d0079c0ddc01e706870079c162c01e7058f0079c0acc01e702b50079c0ac401e701890079c2ef401e7039d0079c004c01e700690079c14f401e702cf0079c0b4401e702970079c0a4c01e704a10079c24a401e7066b0079c1a1401e700590079c01dc01e700930079c04fc01e705330079c001c01e7042f0079c132401e7051f0079c129401e7049b0079c128c01e701470079c1eb401e701210079c0e3c01e700670079c295c01e70c1f0079c095c01e7024b0079c30a401e703930079c0d3c01e7015d0079c00bc01e701690079c03cc02ef002500bbc260c02ef073500bbc02c402ef044f00bbc246c02ef03d300bbc244c02ef078f01e8403ce07c600f38047803ca0243007d0090c0014024306690090c00040243000d0090c0ddc024306870090c162c0243058f0090c0acc024302b50090c0ac4024301890090c2ef40243039d0090c004c024300690090c14f4024302cf0090c0b44024302970090c0a4c024304a10090c24a40243066b0090c1a14024300590090c01dc024300930090c04fc024305330090c0abc024302ad0090c1324024304d70090c1adc024306f10090c1c0c02430ba90090c0c5c02430c290090c04840c99006780418019e0036006784c18019e00ce017781f1805de006a0a2c80a3c097c028f0a8b00a3c2c9c0d6d0093809f8024e0a66009383438024e0b16009380498051e0e5e0147852b8051e02ee0147825a8051e097e014780a3805e6015e0179805580faa02ef068700bbc162c02ef042f00bbc132402ef028300bbc0dc402ef025900bbc051c02ef07bd00bbc1bd402ef0c2900bbc0e3c02ef034f00bbc260c02ef015d00bbc0fac02ef03df00bbc0f8402ef03e900bbc04cc12b5014782178051e0036014782698051e09a20147826a8051e10720147843c8051e09ae0147829f8051e0202014780a3805de07c6017785c982e92028f042f00a3c006c028f0a3100a3c04ec07cd0093809f8024e0a66009383438024e0b160093859e8024e0126014783de8051e0a7e0147809d80bfa027f04bb053c404ee085e013b800d804ee0736013b8269804ee09a2013b826a804ee1072013b826b804ee000e013b8047804ee145a013b80a6804ee173e013b80b4804ee0302013b84c5804ee0fb6013b83a3804ee107a013b82d7804ee0836013b82c88177a01270b3d0049c1a1c0127058b0049c006c0127039d0049c30a401270c270049c18840127034f0049c14cc0127015d0049c001c0127008f0049c015c012701690049c2104012709ab0049c024c02770af1009dc1d14027704bf009dc1aec02770579009dc0e1c027704b1009dc20ac027709ff009dc2a5c0277036504bb401de00b200778002801de0cd200778000801de0d0e007782c7801de0b1600778006801de056a00778158801de0312007785de801de073a00778250801de00d200778494801de059e00778342801de0cd600778149801de05a200778009801de0036007781bb801de09920077803e801de06d600778111801de046a00778299801de000e0077839f801de00ae00778035801de02d20077803b804ee167a013b8420804ee1356013b8049804ee0f7a013b8326804ee0c42013b813c804ee15e2013b84fa804ee0af20ad28049c2cf40127053f0049c2e4405fd) (ReplayFast.packedGroup 3 0x250049c024c01e703470079c0d2c01e703430079c242c01e7064d0079c09ec01e70b030079c2bb401e703eb0079c0f7c01e703e70079c0f8401e7046d0079c064c01e7012304784038e0d0e00e381ce8038e094200e3825e8038e12520c4a8049c1a1c0127058b0049c0014012706690049c006c012700690049c0034012703990049c0004012704c90049c163c0127007d0049c0e740127039b0049c135c012704d50049c134c0127049d0049c126c012704990049c1344012701970049c009c012700250049c008c0127053d0049c024c01c703e30071c0fac01c7082d0071c0f9401c703df0071c0e9c01c709070071c042c01c70b150071c059401c705790071c164401c700cd0071c032c01c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf38264803ce0d0e00f381ce803ce093a00f3824c803ce068e00f381a5803ce068600f38614803ce0c9a00f381a7803ce0d3e00f3813d803ce04fe00f38576803ce164600f3846a803ce094e00f3801a803ce0a6600f38003803ce0eb600f38081803ce021204088049c0004012700e30049c19ac012700690049c0034012704c90049c1a1c0127) (ReplayFast.packedGroup 0 0x3ce0036))))
def a13 : List (Nat × Nat) := [(6,0xba01000660274126040), (44,0xbe05e02a812603a), (51,0xe285801f00f007002d812608002f014006c020), (52,0xba00ff0660274126040), (59,0x8083f81f00f0066030416e09d0498240080038010007c032011), (73,0x5d0066027412605e020008003e017), (113,0x608274132093), (121,0x4041fc0f1066030413a093048017809e02000f806402c011), (144,0x4001fe0c105e02dc160040), (159,0x1d00c105802b4152088)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f825d814ca00db073f0036c309400db00070036c0ee400db0a2502994018e085e0063800d8018e06ba006381ce8018e06e20063813c8018e04ea0063853d8018e02320063801a8018e00da006380968018e07fa0063840a8018e080e006381ff8018e0212006382b98018e04ae006380b38018e00fe0063852b8018e0e820063839f8018e00c6067c8096c257c025b007f0096c0f8c025b04130096c044c12fd0119808180466009a011981f58046604ae0a568028c162c00a3001b0028c0d7400a3058f0028c0e7400a304b50028c014402330533008cc27d402330079008cc09e40233025d008cc29ec0233041b008cc101c02330b3d008cc053c12d9005182c580146085e0051800d801460b1e005181ce80146143a005180288046604ba011981288046608360119820380466167a0119852b804660212011980048046600fe0119802680466006a073e8028c191400a304b50028c162c00a3001b0028c129400a304a10028c092400a302830028c289400a303610028c0dac00a30c0b0028c02b400a3004d0028c00d400a3006d0028c257c00a309ed01dc40136015a004d81ce801360736004d824e801360936004d824c8013611aa004d8471801360e9e004d85c0801360046004d80ab80136018a004d806780136102a004d82b981662001b06870006c162c001b00010006c2094001b09ef0006c07a4001b0bbd0006c10bc001b00050006c19a4001b001b0006c038c001b066b0006c0d74001b04c90006c0e74001b039b0006c0a14001b03750006c01f4001b04d70006c1274001b049b0006c1264001b03990006c09ec001b027f0006c0134001b05330006c0144001b01030006c00340233054f008cc025c02330c0b008cc02b4023308d5008cc238c0233074f008cc2e0402330023008cc055c023300c5008cc033c02330815008cc15cc0b31009785d981f4a001b03990006c10bc001b00970006c01fc0019010380128040e01620750804bc0e64012f042f004bc135c012f04d5004bc134c012f04d1004bc01a4012f0077004bc183c012f0c1d004bc17740ced007782c0801de110e007782be801de0012007783c6801de0226007782bc801de026a00778400820b200d304d30034c134400d304d50034c20e400d304d70034c16bc00d304150034c17740ced005181cc8014609a6005182688014609aa0051841c8014609ae0051801a80146026e00518028801a6115a006983c6801a600fe006982d7801a6082a006982ee819da00a303990028c134c00a304d10028c135400a308390028c21e400a304d70028c0ff400a304010028c101c00a308870028c042400a307730028c164c00a303350028c0cc400a30c2d0028c192c0b29004d8217801360036004d828f8013606c6004d80038013600f2004d84fa80136001a004d8012801360162004d80268014613020c1a8006c0f84001b0a4901ee40006000a00018334800060d0e000182c7800060b16000181ce8000609a6000182688000609aa0001841c80006093e00018251800060002000d826480036001a005180348014601c6005183358014600ee0051832d8014603d20051852280146148e0051808c80146140e0051838d8014606e20051813b80146069e005182ab8014601e60051829980146000e00518091801460c2200518081801460b4a005180288025e162a0097800e8025e13e60097803c8025e07d6009784b28025e00d607588028c000400a300e30028c19ac00a300050028c19a400a3000d0028c01a400a300770028c196c00a301e90028c1a1c00a3058f0028c291400a304c90028c281c00a30a470028c09dc00a300f30028c14cc00a3058b0028c048c00a301030028c025c00a300470028c001c00a3049f0028c128c00a3071b0028c0d3c00a303710028c046400a3007d0028c0f2400a303d10028c1a5c00a3034b0028c0d2400a3005100b64048e08220123858a80f3a012f049f004bc128c012f04c9004bc1c6c012f034f004bc0e64012f0687004bc163c012f058b004bc048c012f064d004bc0d0c012f033f004bc2cf4012f0097017f4048e0732012382c78048e0b16012381a58048e06920123859e8048e05fe009780a68025a01e7049f0079c128c01e704c90079c1c9401e706870079c0e7401e704a50079c2e8c01e704a70079c282c01e703250079c0d24164500778000801de01c600778335801de00d200778002801de0cd200778343801de0b1600778049801de007200768049c0e740127039b0049c147c012704d50049c134c012704d10049c04b4012701310049c04bc012708210049c2efc012706770049c032c012705a30049c16b4106500778343801de0b1600778002801de0cd20077800d801de000200778071801de0cd600778034801de001a007781ce801de093a0077824c801de012600778079801de00ee012381a48048e067e012380078048e1852012380a18048e069e0123834f8048e006a012380ae8048e0eb6012382998048e069a0c26803bc1a1c00ef007d003bc162c00ef0005003bc19a400ef0001003bc132400ef00e3003bc19ac00ef000d003bc01a400ef0093003bc03cc00ef0197003bc14f400ef001b003bc129400ef049f003bc134400ef00770091c048c028f01f700a3c1a5c028f0b1f00a3c281c028f079b00a3c0d3c028f014300a3c00d4028f016d00a3c14cc028f04bb05d14050e0ea20143846a8050e06e20aec8091c03cc0247001b0091c0e64024704c90091c1a1c0247039b0091c12940247049d0091c127c024704990091c128c0247000f0091c1c540247012300a1c04ec0287013700a1c1d44028708d500a1c0dc402870abb00a1c01640287031d00a1c0c7c0287072300a1c151c0287069f00a1c084c0287027f0259404ee09aa013b8269804ee09a2013b83b9804ee1386013b85b1804ee022a013b8087804ee1066013b832a804ee081a013b82d6804ee0cee013b808d8168a024704130091c0f840247041b0091c105c024701650091c02cc02470abd0091c068c0ea1) (ReplayFast.packedGroup 3 0x5180288018e07920063825a8018e13a6006384fa8018e0bea006381b18018e1446006384b1821fa00a300090028c044c00a301090028c25fc00a308010028c02ac00a301350028c306400a3078d0028c049c0a15000d8343800360b16000d800080036104a000d84f78003603d2000d85de80036085e000d8002800360cd2000d800d8003601c6000d83358003606ba000d826480036073a000d81cd800360512000d8142800360b1e000d80068014600a200638031801fe00f2007f803f80466006a01198099804660206011980268046607c2011981ee8046614ae0119860580466021201198089804660cbe011981bd8142a00ff08ad003fc01b400ff010901fe401e606d60079803c801fe0506))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe30006c19ac001b035d0006c1324001b039d0006c0e6c001b02890006c0a14001b00050006c19a4001b058f0006c147c001b000d0028c246400a303d10028c0f3400a301130028c014400c703710031c097400c7097f01e4401461056005182bc801460afa005182c0801460012005181ce8014609aa0051826980146094a005182508014609a2) (ReplayFast.packedGroup 1 0x1b06870006c162c001b00010006c2094001b09ef0006c07a4001b0bbd0006c10bc001b))))
def a14 : List (Nat × Nat) := [(0,0x5d00660274126040), (6,0x17401820ae04e824c0fc040), (38,0x5d00e2847819009302f013c07602f010007c03200e), (52,0x4041c00c104981f80e0060), (54,0x11008003341900c506082f81260500278120080030010006402200e), (59,0x357071416c080030817809e04c010007c032011), (60,0x10006082f817809302000c405e011), (73,0x7141fc0cc049817c09e01f), (75,0x3c81cc0cd06082b415209d), (121,0x8083041700ad054828013a093), (129,0x8f017806e02f010007c03200e), (145,0x1fc0cc057024c098040), (157,0x5801f00cc04982000c205e0280114040019), (161,0x23c0fe07e030412605e010007c02c00e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d8291801b6041607008031c135400c704d30031c134400c7060f0031c307417ad00378013800de001a00378343800de0b1600378000800de104a003784f7800de03d2003785de800de085e00378002800de0cd20037800d800de01c600378335800de06ba00378264800de073a003781cd800de051200378142800de06ea003782c7800de00fa0037826a800de09a600378268800de07fa0037840a800de080e00378443800de0212003782b9800de0c1e0037801b8018e004a00638031801b600da01198201804660bf60119808a8046602f6011983b98046610de0119809a80466026e0119823c80466172e011983a980466122201198019819f200db00010036c003400db06870036c0e7400db039b0036c0a1400db00270036c101c00db00630036c162c00db00050036c19a400db08250036c0ff400db01090036c0dd400db08870036c27bc00db01e90036c2ef400db001b0036c038c00db066b0036c0d7400db04c90036c12fc00db03350036c317400db02830036c101400db036b0036c30b400db013300364018e104a006383438018e073a006381cd8018e050a006381fe8018e0992006381448018e0b1e006380318046608060119862e80466129e0119820280466037e03fe8031c0e6400c701bd0031c071400c7067b0031c0ffc00c70231040b400de09ae00378200800de0b2200378084800de0cfe003782c1800de0b2e003782bc800de094a00378250800de07ba0037850f800de16020037825a800de13a60037804a800de0a6600378201800de17ca00378003800de070a0037830f800de1316003781cc800de038a0037851380ffa004f000d0013c1a1c004f058b0013c0004004f08250013c27bc004f01e90013c2ef4004f042f0013c0014004f06690013c006c004f039d0013c0e6c004f02850013c038c004f04d30013c1344004f06e30013c19ac004f04c90013c0a24004f03750013c0d64004f067f0013c160c004f04d70013c1354004f04a50013c0e5c004f0027001bc165c006f03fd001bc1004006f0887001bc15e4006f0109001bc1644006f060f001bc00dc00c703dd0031c2d3c00c70a1f0031c12d400c7094f0031c232400c705330031c0ffc00c706ad0031c059400c701b70031c28b400c7008f0031c1ef400c701690031c26fc0809003781ae800de004a00378059800de141a003783a8800de08060037801b8018e026e006380d18018e129e0063849a8018e07fe006380b28018e0fe2006380db8018e02fe006385b18018e0eaa0063823e82442004f03970013c0034004f06870013c162c004f00010013c2094004f09ef0013c07a4004f0bbd0013c10bc004f039d0013c0e6c004f02850013c038c004f04d30013c1344004f06e30013c19ac004f035d0013c1324004f02890013c0014004f06690013c1354004f08390013c135c004f00c50013c031c004f00270031c16bc00c704150031c164400c705df0031c018c023300b3008cc0094023304d3008cc1344023304d5008cc20e4023305af008cc217c02330677008cc0eac02330397008cc006c0233097f008cc1d440233064b008cc00d4023301a3008cc105c0233095f008cc12fc0233054b05254018e103a006382c08018e0afa006382bc8018e09a6006382688018e09aa0063841c8018e0b5e006381cd8018e073a006380638018e09ae006382528018e0942006381f08018e143e0063825a8018e0492006385818018e0a66006382a78018e06c2006384a78018e0d5a006384f38018e0f7a0063831082502004f00050013c19a4004f00e30013c19ac004f00090013c1a1c004f058b0013c041c004f039b0013c0e74004f00c50013c0e5c004f000d0013c0004004f08250013c27bc004f01e90013c2ef4004f042f0013c006c004f035d0013c1324004f007d0013c127c004f04a30013c044c004f00630013c23a4004f097f0013c009c02330023008cc01fc023301190096c00d4025b01370096c1d6c025b050b0096c0d3c025b037b03914046602ae0842803fc002400ff0687003fc162c00ff0107003fc27bc00ff035d003fc132400ff039d003fc0e6c00ff0289003fc135c00ff049f003fc128c00ff0a57003fc2bb400ff0059003fc302400ff02e5003fc2cac00ff0365003fc1c8c00ff0ba9003fc0d3c00ff081b003fc1d6c00ff0835003fc00bc00ff0065003fc04cc00ff0601003fc1e3400ff044f003fc114400ff0399003fc1da400ff07d1003fc02040a65006380048018e0d0e006382c58018e020e006381cb8018e104a006382178018e0036006384f78018e06ba006382648018e073a006381cd8018e05120063826b8018e093e006382518018e015e006380598018e14ae006385768018e00b2006386048018e05ca006385958018e06ca006383918018e1752006381a78018e1036006383ad8018e106a006380178018e00ca006380998018e0c02006383c68018e089e006382288018e0732006383b48018e0fa200638040814ca001b06870006c162c001b00010006c2094001b09ef0006c07a4001b0bbd0006c10bc001b00050006c19a4001b001b0006c038c001b066b0006c0d74001b04c90006c0e74001b039b0006c0a24001b02850006c163c001b04d70006c1354001b04d30006c1344001b000d0031c0e5c00c70b150031c0e9400c703d50031c207c00c703d10031c20ac00c703cd0031c2ec400c705910031c042400c701130031c15e400c700c70031c15cc00c7057d0031c160400c7060f0031c177c00c700510031c018c00ff00af003fc2bb400ff0c5706054018e1056006382bc8018e0afa006382c08018e0012006381cd8018e073a006380648018e0226006380848018e103e0063800d8018e093a0063824d8018e0932006384748018e12fe006380138018e0046006381e48018e1222006382cc8018e13ea006380198018e1432055e8028c20ac00a305790028c15f400a305810028c0d7400a303710028c09e400a3027b0028c09d400a30a7b0028c0f4c00a308db0028c06dc1421) (ReplayFast.packedGroup 3 0x63843c8018e093e006382518018e0f1a006385bb8018e026a006380998018e033a0063822a8018e1806006384008018e12be006383ad8018e0b5a006381b58018e069e006383918018e054e006381508018e05ca006381518018e00c6006d825f801b60506006d819a801b61042006d803f801b61246006d833b801b6128a05a28031c044c00c700090031c162c00c7078d0031c04d400c708010031c018c00db0b0301f54018e0b16006383c68018e0266006384af8018e06d6006380898018e00120063809a8018e1002006380c58018e0b1e006381ce8018e094a006382508018e16d600638031801b600ee006d825a801b6101a006d804a801b6048e006d8090801b61646006d85f2801b60656))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6382c58018e020e0063826b8018e0512006382c78018e1756006384128018e085e0063800d8018e13de006381ae8018e0992006381ba8018e09a60063826a8018e1072) (ReplayFast.packedGroup 0 0x6380898018e09a2006383438018e0736006381ce8018e018a006384198018e0012))))
def a15 : List (Nat × Nat) := [(6,0xba00c10570274126040), (19,0x17401820be04e824c0fe040), (27,0x17401820be04e824c090040), (40,0x33c18a0c105f82f015c0a104981fc0dc06102f01600a805002780b803e00e), (49,0x3341820be057827412608003f018409204001c007c032011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f82228017e08a2005f802f8018e137a0063804c8018e07f2006380ca8018e12220063800c8018e17720063857c8018e03d6093a800cc1dac0033001903b64017e001a005f80008017e0f82005f81db8017e0752005f85d88017e0ae6005f833f8017e0d0e005f84178017e1566005f82c18017e0afe005f82d88017e000a005f83348017e0b1e005f824e8017e0936005f824c8017e00be0063844b8018e0b32006383f18018e0cb6006380f582192008f06870023c0e74008f039b0023c0a14008f03ed0023c0024008f082f0023c15f4008f05810023c162c008f067f0023c2b64008f09fd0023c2954008f00470031c044c00c700630036c132c00db04cd0036c0edc00db03f70036c252c00db01330036c1e3400db012702854018e008e006381bf8018e0d0e006381ce8018e0736006381428018e07da006380048018e06ae006381b88018e0512006383168018e09aa006382688018e09a6006384178018e0afa006382c08018e0c1e006382d38018e0b160063833f8018e15b2006384fe8018e15660063826b8018e07ea006382c88018e0b1e006381aa8018e0bca006383878018e03c200638031801b60796006d8573801b617be006d81fc801b604d2006d8137801b614ae006d81ed801b6133a006d8299801b600d6006d81db801b6039a006d8253801b60f6a006d82eb801b612ee03f28035c01d400d708ff0035c01ac1295006381f68018e0226006380238018e105e006382be8018e0b020063852a8018e06e20063826a8018e09a2006382698018e0c1e0063826b8018e07ea006382c88018e093a0063824d8018e0932006382988018e04d6006381338018e07f2006381ed8018e14ae006382ef8018e004e006381f98018e00c6006d81cc801b617da006d83c6801b60a0a006d80d48294200c704d10031c126400c703f30031c182c00c704d70031c2eac00c700470031c0fb400c700090031c20bc00c7057d0031c160400c700290031c00dc00c703b70031c0dac00c7022d0031c252c00c705330031c25b400c701330031c0e0c00c7086b0031c1e040cf500378268800de093200378305800de09ae003785d5800de00520037824e800de15ea003785db800de140a0037854781aaa004f01b70013c1fd4004f08db0013c06a4004f017d0013c21d40cc9000d834380036073a000d81cd800360002000d81428003606ea000d8002800360cd2000d82c7800360b16000d803e8003606b2000d826a8003609a6000d8268800360992000d84f78003601c6000d84128003606ba000d80f4800360cd6000d85de800360036000d821780036001a00278013800de06e20037810f800de04b20037812f800de04f600378129800de04ea0037852b800de14f60037801b8018e07fa006382038018e110e006381ee8018e07fe006380848018e0c1e006380128018e141a006380db8018e0cee006383a88018e08060063809b8018e1672006386168018e09fa068a801bc10bc006f001b001bc0dd4006f039d001bc0e6c006f00c5001bc041c006f00370031c044c00c7097f0031c0fac00c703e30031c236c00c701650031c06dc00c70a11003b400de0736003781ce800de018e00378062800de085e00378142800de09a600378268800de09aa0037841c800de0b5e003781d5800de083600378080800de07c200378209800de0cee0037842f800de167200378012800de02ca00378510800de0ea2003780d18292a004f000d0013c0da4004f06870013c162c004f00050013c19a4004f00010013c27bc004f01e90013c2ef4004f001b0013c038c004f066b0013c0d74004f08250013c1324004f007d0013c009c006f00370031c018c00db081d0036c106c00db05810036c15f400db05790036c01b401a304bf0068c253c01a303350068c104c01a302830068c0dac01a302290068c225401a308670068c14cc01a304410068c015c12b9006d826b801b6104a006d8031801b6082a006d82c8801b60d0e006d81ce801b60736006d8144801b6018e006d8269801b609a2006d826a801b61072006d82d7801b60b4e006d820d801b60012006d82c5801b6020e006d81b4801b6085e006d800d801b613de006d81ae801b60992006d8142801b60b1e006d820b801b60c96006d803680346083200d1803f80346025a00d181cc80346067200d180348034617ae00d180a5803460bd600d180c680346030e00d183a4803460ef200d1806882282025b081d0096c1604025b057d0096c041c025b001b0096c128c025b02830096c0484025b04bb0096c0f84025b05330096c25fc025b09890096c02ac025b008104f2401b6104a006d840e801b60b02006d82be801b60af2006d826b801b6082a006d82c8801b613de006d81ae801b60992006d8343801b6073a006d833f801b60b06006d82bf801b60af6006d82bb801b6093e006d8251801b618ae006d8198801b605ca006d860f801b6077a006d8391801b61296006d8152801b60556006d8017801b600ca006d8347801b61696006d8400801b60e72006d818b801b60826006d850f801b608a2006d82ce801b616d208ce8031c002400c706870031c162c00c701070031c209400c7042f0031c006c00c709ef0031c0d7400c704c90031c0e7400c704d30031c134400c704d50031c20e400c708790031c135c00c7049f0031c128c00c700630036c0e6400db006d0096c04b4025f02e50097c1c8c025f034f0097c0aac025f075b0097c1c4c025f002f0097c015c025f04ad0097c1804025f054b0097c0a0c025f04510097c08c4025f02290097c14cc025f08d10097c25741749012d81cc804b60226012d81ae804b600fe012d8141804b6096a012d808c804b6037a012d8093804b607ce012d8285804b6026a0800808cc19ec023309630212401fe0446007f8114801fe04fa007f829182c8a00db03990036c044c00db04bf0036c152c00db02830036c2fdc00db02230036c08a400db01330036c148c00db05330036c25b400db050b0036c2c1c00db014f0036c049c0cf5) (ReplayFast.packedGroup 3 0x6384888018e0066006380118166200bf0687002fc163c00bf0001002fc0b2c00bf02e1002fc0e7400bf039b002fc0a1400bf000d002fc0fb400bf0005002fc19a400bf049d002fc126c00bf0499002fc133400bf005f0031c0de400c701170031c141400c70bbb0031c0ccc00c702e7038f4017e098e005f852b8017e001a005f82668017e07ee005f81b78017e0002005f83e08017e076e005f80028017e0cd2005f833f8017e0d0e005f84178017e1566005f82c58017e0752005f85d88017e0ae6005f859f8017e15b2005f81ce8017e0736005f81428017e07da005f80048017e1296005f804d8017e00ca005f801a8017e005e005f81708017e0afa005f82c08017e13fa005f803e8017e0e72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f80028017e0cd2005f83438017e073a005f81cd8017e050a005f81f68017e0012005f833f8017e105e005f85598017e0b16005f81d48017e1762005f82b98017e167e005f82be8017e0b02005f856c8017e13fa005f824e8017e0936005f824c8017e1296005f801a8017e00be006383028018e177a006385dc8018e1412006383a78018e10ae) (ReplayFast.packedGroup 0 0x5f80068017e0002005f83e08017e076e))))
def a16 : List (Nat × Nat) := [(6,0x5d00608274126040), (12,0x4b00d803c01680a8048011), (19,0xd5e09303f81c40dc06403081780b004f01f00ec06e020), (27,0x2000f1072033c1900c505802bc12608e), (35,0x3341800bf04e824c120061020006402200e), (47,0x2e8038413a09302000f8040019), (53,0x2b80e406e032014007c03701780b40400120088038010004), (63,0xfc07c03141820bc05882bc142093), (140,0x3f01f009303e01840bc0490200080032008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d1007ec134c01fb060f007ec0fd401fb0591007ec317c01fb03f3007ec318401fb01bf007ec17ac01fb03b7007ec275401fb04a7007ec05cc01fb06a1007ec0dac1119008981fb802260cfe0089834380226105e008984fe802260afa008982c0802260b16008981f88022614aa0089826a8022609a200898269802260c1e0089856c8022609ae008981fa802260b220089831680226073a008981cd80226051200898142802260b1e008982f28022600da00898254802260996008981bc802260dca0089851980226076e008985dd80226175a0089862f8022607e60089857c80226037e008982f580226011200fd83a2803f602e60770806ec003401bb007d006ec001401bb0669006ec000401bb0371006ec011c01bb066b006ec018c01bb03f1006ec135401bb04d1006ec134c01bb082f006ec15f401bb0581006ec183c01bb067f006ec1a1c01bb0ab3006ec162c01bb03a9006ec2ec401bb0573006ec2cfc01bb0ad9006ec135c01bb03f5006ec164401bb062d006ec0e7401bb039b006ec0a2401bb058f006ec128401bb049f006ec128c01bb0075006ec131401bb00dd007ec179401fb0721007ec28cc01fb0727007ec132c01fb04cd007ec0d3c01fb02ab007ec0d3401fb03b7007ec0fdc01fb0bbb007ec2eb401fb0c5f007ec0fcc01fb0af9007ec06fc01fb05eb007ec022401fb0745007ec05a40eb100dd8002803760cd200dd800080376001a00dd833f803760d0e00dd841780376156600dd82c580376075200dd85d8803760ae600dd859f80376008e00dd83358037600fa00dd81b88037600c600dd803a8037613fa00dd82be803760b0200dd81f88037614aa00dd826a8037609a200dd8269803760c1e00dd856c8037609ae00dd81fa803760b2200dd81ce80376073600dd81428037607da00dd831680376051200dd82c78037606b200dd824e80376093600dd824c8037606ba00dd828680376177a00dd804c8037606f200dd806380376013600dd800580376000600dd806a803760a6600dd82cc8037601a200dd809b80376028200dd83a780376086e00dd821d803760ff600dd807d8037606d600dd82f58037617de03f28068c19fc01a306870068c20bc01a309fd0068c15f401a305810068c162c01a30a550068c0e7401a3049f0068c128c01a30bd30068c142c01a303990068c049c01a303f70068c133401a304fd0068c1c8c01a302ab03894031e098a00c7833f8031e0d0e00c784178031e13fa00c782be8031e0b0200c782c58031e07e200c7852a8031e15b200c782688031e006a00c780998031e17fe00c783a78031e17a600c782858031e024e00c7823f8031e07ee00c784888031e18ba00c780168316201370687004dc162c0137067f004dc20bc01370ad9004dc127c013704a3004dc252c0137075b004dc0edc0137034f004dc132c0e4500998262802660cfe0099834380266105e00998559802660b160099859f8026615b2009981f68026609420099824d80266093e0099824c8026609460099836680266069a00998358802660132009b84a58026e0eb6009b81db8026e069e009b826581c8a0133067f004cc20bc013309fd004cc15f401330581004cc162c013303f1004cc2954013304d5004cc1344013304d3004cc183c01330ab3004cc135c013303f5004cc16440133062d004cc12840133049d004cc126c01330499004cc00d4013300dd004cc03f401330133004cc2ffc0133074f004cc28e401330099004dc043401370911004dc213401370033004dc120401370a57004dc1664013700fb004dc00ac013705d5004dc0f6c0137095501e5402660cfe009984178026613fa009982be802660b02009982c58026614aa009985e9802660a16009983bc80266073200998093802660706009981fb8026609fa06ba803ac0fc400eb0687003ac0e7400eb039b003ac0a1400eb03ed003ac20bc00eb0289003ac163c00eb058b003ac134c00eb049d003ac126c00eb049f003ac126400eb04d1003ac128c00eb0505003ac1b9400eb0111003ac01b400eb035d003ac01d401330723004cc0d3c013302a5004cc0734013302ab004cc0edc01330099004dc1544013704c1004dc14cc0137000b004dc110401370081004dc25c4013700570468402660cfe009984fe802660afa009982c08026614aa0099824d802660932009981a6802660d62009984b8802660266009985e98026607320099830e802660a520618803ac19fc00eb0687003ac20bc00eb09fd003ac15f400eb0581003ac162c00eb0a55003ac2b6400eb04a1003ac127c00eb04a9003ac132c00eb04cd003ac1b3400eb03b7003ac0fdc00eb034d003ac252c00eb01bd003ac04cc17a5006d8250801b6093e006d82f2801b6095206428031c135400c704d10031c134c00c7082f0031c15f400c705810031c183c00c7067f0031c1a1c00c709fd0031c135c00c703f50031c164400c7039d0031c0e6c00c702850031c0fb400c7062d0031c160c00c7057f0031c16c400c702890031c163c00c7058b0031c128400c7049d0031c126c00c7049f0031c126400c704a30031c0b8400c707b90031c07c400c707c10031c0b2c00c70b830031c141400c707210031c0edc00c704a90031c133400c70b410031c0aac00c706430031c28cc00c703f70031c0de400c704970031c018c00db05290036c186400db03370036c0fe400db05df0036c2b8c00db0a370036c06b40ff9006381fb8018e09aa006382688018e09a6006384178018e0afa006382c08018e0c1e0063826b8018e07ea006382c88018e07e60063857c8018e0bd60063849e8018e0112006380c68230a008f03710023c0014008f06690023c19fc008f06870023c0034008f082f0023c2acc008f058b0023c0ea4008f0bb10023c15cc008f0b3f0023c0e74008f039b0023c0004008f02850023c163c008f04d30023c1344008f03570023c011c00c703f10031c0b8400c702cb0031c017c00c7035d0031c00e400c7065b0031c0ba400c706c30031c1fa40dcd) (ReplayFast.packedGroup 3 0xbbd0063c031c021305050084c0444021304970084c06f40213050b0084c1e54021308eb0084c04cc0213048d0084c0544021300db0084c052c0213073f0084c2684021305330084c0fcc0213036b02e84031e07e200c783438031e0b1600c7833f8031e105e00c7856c8031e13fa00c781ce8031e073600c781428031e07da00c783168031e051200c782c78031e09ae00c782508031e093e00c7824c8031e09a200c782628031e177600c785d68031e01fa00c782998031e0a4200c780058031e0d9a00c781bc8031e018e010984a58042611be010982b280426076e010981b58042617d603f2807ec135c01fb0bbb007ec2eb401fb03f7007ec20bc01fb057d007ec160401fb0a55007ec135401fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f50023c1644008f039d0023c0e6c008f00010023c0a14008f03ed0023c18b4008f02890023c163c008f007d0023c0d64008f049d0023c126c008f04990023c0dc4008f00470044c19ac011300630044c0fc401130a550044c03740113037b0044c0aa4011302a70044c0b94011302a30044c0fdc011300890063c0d74018f01dd0063c1434018f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x57d0023c1604008f060f0023c0014008f06690023c19fc008f06870023c2acc008f058b0023c0ea4008f0bb10023c15cc008f0b3f0023c2b64008f09fd0023c135c008f) (ReplayFast.packedGroup 0 0x23c1354008f04d10023c134c008f000d0023c20bc008f))))))
def a17 : List (Nat × Nat) := [(35,0x5d005f8274126040), (49,0x38419a0c004e826412609002000f8070011), (54,0x1b00cd0500274132093), (58,0x7c03801b80cd0600274132093048010002200e), (76,0x57e07c83901c00dc06c032018009d04c824c12004001f008003e011), (77,0x2200dc0600274126040010004401c008), (104,0xb003e41b80cd060027412606102c0140080020), (126,0x7e03e41d80e406783141800bc054824c11806403081500a004f0248100040011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81708002e008e000b80018002e148e000b85de8002e0ca2000b852b8002e001a000b81ce8002e0736000b81428002e09a6000b82688002e06ae000b802f8002e0dce000b80578002e108e03f88001c011c000700050001c19a40007067f0001c1a1c0007000d0001c20bc00070ab30001c162c000703a90001c2ec4000705730001c2cfc00070ad90001c0e740007039b0001c0004000702850001c0fb4000705830001c15fc000705b10001c0dd40007007d0001c12740007049b0001c12640007035d0001c000c001705050005c002c006701f10019c1f04006701eb0019c19ac006703b70019c2ef4006700090019c045c0067094b0019c00bc006700650019c0604006708010019c21b40067068d0019c1f8c0067044f0019c114400670c350019c1664006709530019c14cc00670a0101e54002e093a000b824d8002e001a000b824c8002e0006000b82828002e0112000b81ae8002e000a000b83348002e0cfe000b83438002e105e000b85598002e0b16000b81d48002e1762000b82b98002e167e000b82be8002e0b02000b856c8002e13fa000b81ce8002e0736000b80008002e050a000b81f68002e0512000b82c78002e09a2000b81f88002e00ea000b852a8002e0cd6000b83878002e0012000b84b18002e0136000b81f98002e0266000b82948002e0c16000b86158002e0732000b80de8002e0c62000b81fb8002e0a62000b862b8002e0c56000b83c08002e041206fc8001c02240007035d0001c011c000704d50001c1344000704d30001c00340007082f0001c15f4000705810001c183c000700050001c19a40007067f0001c1a1c00070ab30001c162c000703a90001c2ec4000705730001c2cfc00070ad90001c27f4000704d70001c0fd4000705910001c0e740007039b0001c0004000702850001c0fb40007062d0001c0a24000703590001c12740007049b0001c12640007000b0001c0204000703f10001c29540007008f0001c19ac0007050d0001c2ef4000700990001c04dc000701330001c05040007009b0001c000c006700d50019c166400670033002bc0fe400af05df002bc015c016300fb0058c10ec0e9d0033833f800ce0d0e00338417800ce13fa003382be800ce0b02003382c5800ce07e20033852a800ce09860033856c800ce09ae003381fa800ce0b22003381ce800ce073600338142800ce07da00338316800ce0b06003382bf800ce0b6200338144800ce0b1e00338268800ce175a0033862e800ce118a003381fb800ce0162003385ff800ce0e9e00338016800ce006609108058c2954016303630058c1a1c0163039d0058c0e6c016302890058c02c4016700ab0059c295c016707c70059c222c016702ab0059c317c18c10099833f802660d0e009984178026613fa009982be802660b02009982c58026607e20099852a8026609860099856c80266073a009981cd80266050a009981f6802660b06009982bf802660b62009981448026609ae009980688026606f20099804c802ce00ae00b381fc802ce18ba00b38462802ce07ee00b38058802ce015600b384ea802ce079600b385a3802ce073200b385d4802ce060e0bae8047c1a1c011f058b0047c19fc011f082f0047c2b64011f039d0047c0e6c011f02850047c0fb4011f00090047c044c011f009b0047c04cc01a1008180058020606ba0081802380206000a00818334802060cfe0081834380206001a00818417802061566008182c5802060752008185d8802060ae60081859f8020615b2008181ce8020607360081800080206050a008181f6802060512008182c78020609ae008183dc802060f82008181658020603d60081833580206076e008185de8020600120081802f802061296008180178020600ae008181fc80206175a00c6802bc19fc00af0583002bc15fc00af05b1002bc2b6c00af00b3002bc28040795000b80448002e06ba000b80238002e000a000b83348002e0cfe000b83438002e001a000b84178002e1566000b82c58002e0752000b85d88002e0ae6000b859f8002e073a000b81cd8002e0002000b81428002e07da000b81448002e0b1e000b803e8002e0a66000b80058015e01360057802b80206011e008181f8802060f72008183e08020603d60081833580206076e008185de8020605960081806e80206010200fd846080fca01bb07b9006ec19fc01bb0687006ec20bc01bb0ab3006ec162c01bb0573006ec2cfc01bb009b006ec00bc01bb058f006ec2b5c01bb0529006ec2eec018f058f0063c0b9c018f08cd0063c0ccc018f08450063c0c54018f0c550063c0de41001008f80028023e0cd2008f80068023e0cfe008f83438023e105e008f85598023e0b16008f81d48023e1762008f82b98023e167e008f80448023e06ba008f81ce8023e0736008f80008023e050a008f81f68023e0a66008f80058023e0136008f80998023e0a42008f856c8023e0942008f824f8023e01a2008f81bc8023e0226008f83358023e098a06cc8044c0d74011300050044c19a40113067f0044c1a1c0113000d0044c20bc01130ab30044c162c011303a90044c2ec4011305730044c2cfc0113057d0044c160401130ad90044c27f40113039d0044c0e6c011300010044c0a14011303ed0044c18b4011302890044c163c0113007d0044c135c011304a10044c12740113049b0044c127c011304990044c0dec011302a90044c0a9c011301df0044c0b94011302a30044c0774011303f10044c0fdc01130a550044c0224011f05050047c2eec011f00fd0047c2eb4011f05330047c1484011f008f0063c237c018f01330063c142c018f03790063c044c018f066b0063c13140d99008f81b58023e011e00c782e980fca011304d50044c1344011304d30044c20bc0113057d0044c16040113060f0044c135c011303f50044c1644011301110044c125c011301bd0044c142c011307950044c23ac011301330044c1234011301510044c036c0113014b0044c1cfc011309a10044c14cc011303f30044c0dac0ba1) (ReplayFast.packedGroup 3 0xb82c78002e0006000b85238002e177a000b80008002e0bca000b82548002e0ca2000b852b8002e0cfe000b82c18002e0afe000b80068002e0b62000b80028002e0cd2000b803e8002e073a000b8005800ce007200338335800ce00c600338519800ce015600338056800ce140203ca8005c00340017082f0005c15f4001705810005c19fc001706870005c27f40017058b0005c011c0017058f0005c000c00170a470005c2ef400170a090005c0004001705e50005c12a4001706510005c295c001703a90005c2ec4001705730005c0014001706690005c01f40017039d0005c002c0067066b0019c018c006700af0019c02ac006703f90019c31ac1465000b83438002e0b1e000b80008002e0596))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f70005c132c001703b70005c0014001706690005c2acc001703a90005c2ec4001705730005c2cfc00170ad90005c0e740017039b0005c0a14001703ed0005c01f40017049d0005c126c001704990005c1414001704970005c002c006703f10019c0444006700410019c06f4006708eb0019c1824006700db0019c04cc1295000b80238002e0d0e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x82f0005c15f4001705810005c19fc001706870005c27f40017058b0005c011c0017058f0005c000c00170a470005c2ef400170a090005c0004001705e50005c13340017) (ReplayFast.packedGroup 0 0x5c00340017))))))
def a18 : List (Nat × Nat) := [(1,0x5d00508274126040), (5,0x5d007c0274126040)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90001c008c000700030003c295c000f003b0003c001c0021002381a98008e0d0e002382c68008e0b02002384438008e1052002381ba8008e00aa0023800a82eea002306870008c16240023001b0008c127c002304a30008c131c002308070008c0d3c0023073b0008c02f40023058d0008c1354002304d30008c13440023060f0008c3074002306770008c0044004709eb0011c005c0047068b0011c0b8c004704fd0011c0cf4004706eb0011c0c64004703930011c2084004700a90011c06e41201001782388005e038200b48008c0d4c0023035b0008c1ee4002306870008c1634002302d50008c0d140023000d0008c2eec0023068b0008c0b9c002304710008c2114002300bb0008c0b6c002303710008c02940023000b01ee4001e093e000782518001e00060007852b8001e098e000784038001e069e000783438001e0b120007800d8001e06a6000780008001e0f72000783358001e0076000781ad8001e0b1a0007803e8001e0cfe0007826a8001e09a6000782688001e0216000780788001e01de000785aa8001e15b2000784848001e0c1e000782bc8001e0cee000784828001e1762000782b98001e001a000785dd8001e0d16000785218001e08e200078003802ea001b02e3056b4001e0076000782508001e017a0007805f8001e01860007839e8001e1286000783a78001e000e000d833e80036105a000d8299800360872000d84aa8003611c2082a8001c1a1c000705890001c006c000700010001c1ee40007066b0001c00ec0007058d0001c01f40007039d0001c0e6c000704d50001c134c0007049d0001c126c000704990001c1344000704690001c027c000700030006c042c001b00ef0006c2d54001b09090006c183c001b03450006c2bd4001b09050006c0dac001b0bb10006c02ec001b05730006c02fc001b08e30006c2134001b074f0006c215c001b09110006c00c4001b00230006c033c0b31000380008000e013e000382348000e00fa000383dc8000e0cd6000380048000e0d0e000382c48000e00360003801d8000e0b1a000381ce8000e09aa000382698000e09a20003800180036069a000d8003800360a66000d826180036004a000d801680036069e000d800680046002e00118008800be110e002f833e800be0c1e002f82b9800be120a0bb08012c02140049002d8000800b600fa002d8585800b6017a00ba8012c130c004b04d70012c1264004b04d10012c0dac004b00910012c2fbc004b03bf0012c0ffc004b02fb053c4000e013e000382348000e0012000383438000e0b120003800d8000e06a60003801d8000e0b1a000381ce8000e09ae0003826a8000e09a60003824c8000e09a20003800180096001a002581a7800960eb6002584c8800960f320025801a800960a66002581b58009601220025847180096109a002585f780096083a002584f5800961212002582d1800961626002582d6820ca001b06870006c1634001b049f0006c128c001b08070006c1edc001b04cb0006c2eec001b03b90006c144c002900098343800260b120009800d8002606a60009801d8002606b6000983dc800260b1a000981ce8002607360009833f800260b06000982bf800260af6000982bb8002609ae0009824f80026093200098268800260946000981b980026018a00098083800260012000d8419800360006000d800680096013e00258012800b6069e002d8403800b60f6e002d8265800b61776002d854c800b605ce002d8199800b60596002d8422800b606f2002d84f1800b606d6002d85f9800b617de0a7e8012c027c004b04690012c0024004b01070012c006c004b03530012c00ec004b04d70012c1354004b04d30012c1264004b04d10012c1d6c004b09910012c1e64004b002f0012c00d4004b05330012c0dac004b00910012c300c004b084d0012c2fbc004b041d0012c16b4004b09eb02d1400360076000d8343800360b12000d8083800360012000d8001800360736000d81ce80036018a000d827f8003606e6000d800d8003606a6000d81ad800360f72000d82c680036093e000d82518003614ae000d826380036100e000d81a7800360eb6000d805e80036005e000d801a80036001a0025805280096128600258012800b61002002d81be800b61412002d83c2800b606f2002d841b800b6089e002d8165800b6016e002d81cc82112001b049f0006c128c001b0a570006c131c001b08070006c1a1c001b039d0006c1264001b04d10006c0034005b04b90016c00ac005b02650016c155c005b0bbb0016c2fa4005b04cf0016c0cf4005b02ab03bd400ae0972002b852b800ae073a002b8252800ae0942002b8251800ae049a002b8125800ae09f2002b8557800ae17ca02488006c0f7c001b07c101da4002e094a000b82508002e097209d28001c1a1c000705890001c006c0007058d0001c135c000704a50001c128c000703670001c11bc000700850001c252c000700bd0001c02d4000700bb0001c216c000703710001c02940007009f0001c295c000704c70001c09340007024b0001c296400070c0b0001c13e400070bab0001c2ea4000706230001c0fac000703070466400060d0e000181ce8000607360001833f800060b06000182bf8000609ae000182c5800060b1e00018002800060cd2000180008000e050a000381448000e001a000381fa8000e0b62000381d48000e105e000383168000e07da000382c88000e1762000382be8000e1566000384fe8000e15b2000382b98000e0b02000380238000e0006000b83288002e0bca000b85238002e14ae000b82548002e0996000b82668002e177a000b81db8002e07ee000b8005800ae1776002b8462800ae0056002d81f8800b605c2002d8165800b605ce07e88015c02ac005704d70015c2eec00570bad0015c282400570b3f0015c0e740057049d0015c126c005704990015c1344005700410015c31840057060b0015c2fb400570a410015c0dac005708630015c00d4005708d50015c2db40057002b0016c00b402ad) (ReplayFast.packedGroup 3 0x2383458008e1042002382448008e0152002380b28008e0eae0023824682172002305890008c0e740023039b0008c135c002304d50008c134c002304990008c1344002304cf0008c14e400230a990008c1364002304db0008c2b54002300170008c070400230af90008c183c00230c1d0008c05c4002304290008c1644002308b70008c17dc002308c301fd40026073a000981cd8002606d6000980038002614e20009859d800261506000981438002615120009804382a62000f0345057a4000e0f72000383358000e0d0e000382c68000e00020003803e8000e073a000380048000e0046000380018001e06d6000780488001e1212000781a282bd20007007d0001c0004000707b90001c19ac0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2580088009606e60025829e80096002a002582a280096012600258011800960776002581e280096078e0025800b8009602b2002580b8817f2004705450011c16240047039b0011c11bc004700b50011c05c4004701a50011c008c004b083d0012c221c004b09ab02fb4008e09aa002382698008e09a2002383078008e15f20023833b8008e0f06) (ReplayFast.packedGroup 0 0x960b1a00258004800960b12))))
def a19 : List (Nat × Nat) := [(0,0x2e80274126040), (1,0x2e803e41c20c004e824c03e011), (3,0x3e41e20e10678314160093), (4,0x1c507c838419e0cc056024c082031), (5,0x1fe0f905f02dc126036), (6,0x3f41f20f10708274126090), (8,0x1c507e03c01980c806002b012607102080e0060020), (11,0xa003000fa07102080e0060020), (17,0xe283f81f80f0072030012607102f012008203801800b404001f), (18,0x38a0fc07c83c01c20cc06002b012607102080e004001f), (21,0xe283e417c0bc05b824c074036), (22,0x5d006002e013a09302800f8078030010004401c00c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6870027c1624009f00010027c01f4009f039d0027c0e6c009f04d50027c134c009f04d10027c0ebc009f068b0027c103c009f0bb10027c19dc009f00cd0027c032c009f05730027c183c009f0b3f0027c20cc009f05810027c15f4009f05790027c15d4009f00450027c02d4009f052f0027c0dbc009f04690027c11bc009f03710027c20d4009f0c090027c20ac009f09c10027c028c00550045805e80116027a0045839d8011601ca0c2e801fc1a1c007f0513001fc1624007f058d001fc0004007f007d001fc0e6c007f04d7001fc1354007f04d3001fc1344007f0017001fc22d4007f013d001fc05c4007f0837001fc102c007f09c3001fc271c007f060f001fc2954007f0591001fc1dcc007f050f001fc17ac007f011d001fc26fc007f0911001fc14cc007f010f001fc130c007f0c5b0335400d60082003582c4800d609a600358268800d609aa0035841c800d609ae00358204800d60b5e0035820a800d608260035820c800d60c22003582c8800d601220035800b800d60bd6003580b882212004300010010c0104004306870010c16240043058d0010c0d7400430021001ac00fc006b004b001ac1934006b0a63001ac196c006b0413001ac1064006b04cb001ac295c006b0531001ac291c006b03bd001ac0f44006b037105d3400c60d0e0031803e800c6000200318001800c60cd200318018800d6008200358019800d60b020035801a801160afa0045801d801160af205748020c0104008b01c70022c070c0841004182098010603820418801ac0104006b0375001ac1a1c006b0887001ac1624006b0b55001ac20f4006b0003001ac0004006b007d001ac134c006b04d1001ac1354006b0839001ac135c006b00b5001ac05c4006b00350022c16bc008b04150022c104c008b04190022c164413b100358020800d609a200358343800d6162600358419800d606ea00358443800d60b12003585aa800d6107a003581ce800d6073600358144800d60b1a0035826b800d6008a0035807a800d618620035801a8279a008b007d0022c0004008b00b50022c04f4008b06870022c1624008b039b0022c1284008b00390022c22c4008b078d0022c006c008b03790022c19ac008b065b0022c13140b9d004182c0801060afa004182bc801060aea004182698010609a20041826a8010610720041834380106073a004181cd8010605120041841e801060b4a004185dd801060b12004182c68010600020041843c8010608e2004182348010608de0041848a801060d160041852b80106106a0041801a80106124e004180b08166a00770687001dc0e740077049f001dc128c00770a7f001dc132c007701cd001dc1c8c007702a70472400e6016a0039805e800e6027a0039839f800e601b208b0801ac000c006b0001001ac00d4007301c7001cc0704083100358000800d60122003582c0800d60afa003582bc800d609a200358343800d6162600358419800d606ea00358443800d613d2003581ce800d6073600358144800d6177600358001800d60b120035803e800d6006a003981d7800e60d160039820c800e617620039833b800e61862003982b9800e6167e003984cb800e6016a00398297800e606de00398227800e61486003982f2800e616ee003980f2819aa006b0091001ac1624006b0b55001ac20f4006b058d001ac0e6c006b0017001ac04f4006b0171001ac265c006b0b51001ac2544006b0893001ac03dc006b0155001ac035c006b07730584400ce0d0e003382c4800ce07360033826b800ce09aa00338269800ce093e00338268800ce094600338307800ce183a00338484800ce103a0033833b800ce0b22003380e3800ce021600338048800ce0d160033800b800ce027a003380b8800ce1386003384e3800ce13b60033852a800ce0bd600338287800ce0e8a003381bd800ce15f2003381dc800ce0996003380e681c8a006305890018c16340063039d0018c135c006304d50018c134c006304990018c13440063000f0018c133c006305390018c18cc006304d90018c136c00630ad50018c297c00630a950018c11c4006301c30018c183c00630c1d0018c012c006300b50018c10a4006305910018c22d4006301710018c22dc0063099901fd4000e0d0e000382c48000e0b1a000380008000e073a0003833f8000e09360003824c8000e09a2000383dc8000e0cd600038001800c60cb60031834a800c60a56003180f5800c605d200318432800c60cd2003185dd800c6148e00318292800c6008a00318199800c606e200318137800c6056a00318360800c60fd20031830a800c605b600318170800c6099e003185a6800c609b200318270800c609be0031856a800c60af2003183d3800c6125600318484800c6105600318416800c6124a00318085800c61176003185e5814ca000707b90001c19ac000706870001c16240007058d0001c00040007007d0001c0e740007067f0001c1264000704d10001c0d6c0007003b0001c000c006306690018c1a64006307b30018c1f84006300090018c0094006300070018c08cc0063023f0018c14cc0063002f0018c133c006305390018c2d34006303810018c1384006304df0018c2b54006304710018c15e40063092b0018c21c400630bc90018c20ac0063053b0018c024c006303890018c007c006301b50018c1e5c006308f70018c063c0063004f0332400be0d0e002f81ce800be0b1a002f8003800be068a002f816b800be03ea002f82c4800be093e002f8251800be05b6002f817a800be0d82002f815e800be0c7a002f80ec800be100e002f8254800be095e06ba8012c1634004b00090012c00ec004b05890012c134c004b04d10012c1354004b08390012c21e4004b04d70012c0094005f09090017c195c005f04210017c204c005f06330017c20f4005f09e90017c2c4c005f06770017c11c4005f05730017c0054005f08330017c285c005f09a30017c2484005f00b50017c02a4005f08690017c02fc005f01a50017c238c005f087d0017c168c0b59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f814f8013e041e004f827a8013e0df6004f852b8013e06f6004f82348013e013e004f847a8013e1166004f857f80ffa006b0633001ac021c153100318343800c60a260031829e800c60fc200318538800c615060b3a8010c000c004306870010c1634004300010010c19a400430bbb0010c008400630031001ac00d4009f008b0027c29fc009f0a670027c14cc009f04cb0027c14c4009f04c30027c316c009f070f0326400d60d0e0035803e800d6000200358001800d60cd2003585dd800d6004200358018800d60a260035801a8013e0b12004f80078013e0082004f828f8013e09a2004f80278015e007e005784848015e0cae005785e28015e16260057833b8015e133600578618820ca009f) (ReplayFast.packedGroup 2 0x13e06d6004f83438013e0b12004f82c68013e0002004f81ce8013e0736004f826b8013e14fa004f85388013e1676004f80e98013e1546004f82f48013e0cd6004f801a8013e0512004f80e58013e059a004f85d58013e16be004f82ad8013e0c06004f85de8013e03f6004f82178013e1752))))
def a20 : List (Nat × Nat) := [(1,0xba00f9070830013a093), (16,0x2e803f01f20f00600274126090), (18,0x1c507e03e41e00e1066030015809302080e003e019), (23,0x7c83c41c20c90600274126091), (24,0xfc078033c19209d0498244082031), (25,0x6af07e03c01c00cd064030013a09302080e0040011), (26,0xe283c01980c8056024c082031), (28,0x18008003081780a00490228104078038018008002200e), (29,0x5f8078033413a0930480104062011), (31,0xba00fc07c832418009d04982000fa0710308140060020), (32,0x1f80f0070024c102041), (34,0xe046c30a0824c100061028013c09a045018008002200e), (39,0x2e803c01c00c806002b013a0930488200062020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8268800fe09aa003f841c800fe09ae003f840e800fe0b5e003f820a800fe0826003f820c800fe14fa003f81de800fe107a003f82c8800fe0172003f80ad800fe0bd6003f80b882d42003f0021000fc0004003f0003000fc0104003f0687000fc1624003f007d000fc134c003f04d1000fc1354003f0839000fc135c003f0031000fc007c007f0513001fc1b74007f07e1001fc14b4007f036f001fc02d4007f0171001fc00fc00eb081d003ac16bc00eb0415003ac104c00eb0419003ac20f400eb0b53003ac16440bd5003f8343800fe003e003f8289800fe0006003f82c4800fe0a3e003f801f801d601fe0075857f82f12007f007d001fc0004007f0003001fc0104007f0021001fc00c4007f04d1001fc1354007f0687001fc007c007f0513001fc1b74007f052d001fc0dbc007f00b5001fc04f4007f04af001fc12a4007f07e1001fc1634007f02d3001fc0e74007f04d3001fc1284007f04a3001fc0214007f0081001fc00fc00eb065b003ac074400eb0071003ac1acc00eb0717003ac0df400eb072b003ac1dcc00eb0379003ac1aec00eb07ef003ac0a7400eb02f1003ac1b2400eb0a87003ac09ac0dfd003f8010800fe09a2003f8001800fe09aa003f8343800fe003e003f8289800fe0dba003f8296800fe0952003f8042800fe121e003f8335800fe0736003f8000800fe0082003f803e800fe0062003f81b7800fe016a003f809e800fe1386003f8419800fe0b1a003f8263800fe14ae003f8027800fe0b12003f8269800fe085e003f803a800fe0ee6003f8287800fe007e00898087802260d1600898207802260b5a0089833b80226023605a28042c1344010b06870042c0e6c010b00010042c000c010b00410042c01f4010b00210042c00c4010b04d50042c007c010b05130042c1b74010b052d0042c0dbc010b00b50042c04f4010b09c30042c20cc010b058d0042c131c010b0a570042c013c010b05890042c134c010b01e70042c07b4010b0bbd0042c19ac010b042f0042c01d4010b07730042c143c010b003f0042c043c010b068b0042c103c010b05ad0042c19dc010b011b02d14020609a20081834380206073600818000802060006008180208020600fa008180108020600620081826a80206003e00818289802060dba008182968020606de0081805a80206027a008184e1802061066008182c680206098e0081852b80206009e00818254802060b120081826980206121e00818523802060cd6008185de80206085e008183b9802060a1e00818087802060b5a0081803a80206007e0081834580206081e0081833b80206023605a2803ac242400eb0b5d02104013e0002004f81b88013e013e004f832d8013e03ce0a46800fc000c003f0021000fc00c4003f0001000fc0104003f0687000fc1624003f007d000fc013c003f001f003ac018c00eb0057003ac019400eb00b5003ac14bc00eb036f003ac0dc4156100658343801960b12006580008019600fa006581cd80196093e006582688019609460065809e801961386006584198019600220065832b801960c66006581ff801960cee006580e580196185e006586188019606f6006583c6801960e42006580f6819aa002301710008c16240023039b0008c004400cb09c70032c0dd400cb0065003ac101400eb03c5003ac22f400eb0163003ac05840fcd006581cd8019602e2006584e3801960b120065826b8019609aa006582698019609a200658032801d60c1e0075860e801d613b6007582c8801d60772007582f5801d615f207448032c05c400cb013d0032c162400cb058d0032c0e6c00cb05810032c221c00cb0b530032c15f400cb00f50032c15e400cb07730032c15d400cb00d70032c24fc1069006380208018e0b12006382698018e09a20063826a8018e10720063826b8018e103a006382d78018e082a006382098018e0832006381fe8018e107a006382c88018e15fe0063800b8018e02e209d8800fc013c003f0003000fc0084003f0031000fc0004003f0041000fc1a1c003f0589000fc1634003f007d000fc1354003f04a1000fc127c003f04d1000fc128c003f001f0031c196c00c701d10031c079c00c700710031c298400c706b30031c226400c705170031c1c5c00c700b50031c0df400c704a90031c12bc00c703710031c04f400c701710031c018c00cb081d0032c104c00cb04190032c22ec16a5006383438018e0b12006381ce8018e093e006382518018e00ae006383c98018e0ee6006381bd8018e06f2006383908018e134a0063835d8018e03960a68802bc041400af0aff01ff4007e009e001f80018007e0042001f80188007e0002001f80208007e0d0e001f82c48007e00fa001f82178007e00ae001f802f8007e003e006380828018e15fe03fe802fc19fc00bf0583002fc15fc00bf057b002fc0dc400bf08bf002fc029400bf000b05544007e0d0e001f82c48007e0002001f803e8007e0cfe001f82c18007e0a5e001f83c98007e027a001f81bd8007e0ee6001f82968007e06f2001f82548007e06de001f82638007e0d36001f83358007e1166001f82cb8007e07fe001f81e68007e13e2001f845d8007e003e08fa802bc010400af0589002bc104c00af0419002bc0ef400af03d1002bc2bfc00af08bb002bc11c400af015b002bc029c11f1004f80018013e0042004f80188013e0002004f80208013e0d0e004f82c48013e0b1a004f81ce8013e0996004f83e48013e0392004f83f08013e0332004f82968013e03ce004f81bd8013e054e004f85de8013e0fb2004f82178013e0a66004f80278015e15fe0057845d8015e00ae005f82978017e0f26005f80b88017e11ba03fc802bc19fc00af0583002bc15fc00af057b002bc0dc400af009f002bc029400af002b05544013e0826004f81ff8013e07a6004f80828013e014e07928018c0004006300410018c1a1c0063058d0018c0e74006300310027c013c00af04cb002bc072400af07e1002bc066400af052d002bc2a0400af02a7002bc1f640a65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4d30010c00040043046f0010c20d4004305750010c15e40043057d0010c16040043060f0010c19dc004306870010c1634004300710010c2084004306130010c135c004303c10010c1644004305890010c17ac0043039b0010c0e74004303bb0010c032c00430a550010c0e8c00430bb10010c15cc004300cd0010c0dbc0043052d0010c0dec004304690010c295c004301c70010c0dfc00430aff0010c19fc004305830010c15fc0043057b0010c0dc4004302670010c0084007f05b5001fc05bc007f0afb001fc2c340e810021800080086038e00218343800860736002184e3800860b12002182c680086073a0021833f8008609ae0021826a8008609a6002182688008607760021841a80086078200218065800860aea002182c8800860af2002182be800860b02002183078008614aa0021851a800860f2600218622814ca003f0003000fc1a1c003f0589000fc1634003f0001000fc01f4003f04d5000fc1284003f049f000fc1344003f04a3000fc0104003f0021000fc007c007f035d001fc1f24007f0899001fc298c007f04a9001fc0dbc007f0a57001fc013c007f003f002bc012400af0043002bc19ac00af065b002bc17a400af069b002bc243c00af01d1002bc1acc00af0533002bc2cec00af0379002bc015c00eb037d003ac02e400eb00c1003ac04f400eb0771003ac0dec00eb0721003ac0d3c00eb01cb003ac14e400eb0633003ac2a6400eb015b04e5400fe0082003f82c4800fe09a6) (ReplayFast.packedGroup 0 0x10c1a1c0043058d0010c079c00430a470010c1f24004304d50010c13440043))))
def a21 : List (Nat × Nat) := [(8,0xe285041f80f0064030015809304001c40c205002080e0060020), (15,0x17401f80f9078030013a093), (16,0x17401980c004f8274126091038818407a030), (24,0xba00fc078038018009d0498244062020), (47,0x1f20ae049810407e01f), (49,0xe283f01e00e0064030012606002080e0060020), (50,0x17402820fc07803201800ac04e824c1220800308140060020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x310032c131400cb069b0032c10c40cd10031826a800c6075a0031832a800c617620031833b800c60ae6003182d1800c6142e0031823f81d3a0037066d000dc16240037012b000dc0dfc0037052f000dc05c40037013d000dc02fc0037039b000dc134c003704d1000dc135400370839000dc2bfc003709c7000dc1e4c00370773000dc00c40037004b000dc0dd40037001b0032c195400cb04030032c035c00cb08a70032c1e0c00cb07470032c12440c19001b82c48006e0256001b81bf8006e15fe001b83b98006e0222001b84438006e0cea001b860b8006e08fe001b832e8006e0e9e001b80108006e003606688025c04ac009707730025c0dfc0097039d0025c1264009704d10025c133c00970aa10025c2b54009701110025c2b3c07f5003181bf800c60cda003181b9800c60a26003180188012e0cd2004b80108012e0cba004b80928012e023e004b84438012e0cea040c8021c1354008704d30021c1344008704610021c117400870b370021c17d40087080d0299400c60cda00318289800c606e6003182c4800c60036003181bf800c6085e003180e3800c615fe003181cd800c60a5e003183c9800c6017e0031809e800c613a2003183a7800c60ee600318443800c6081a0031823f819d2003b04cb000ec0004003b0021000ec19a4003b0091000ec012c003b01c7000ec0dfc003b0687000ec1624003b049f000ec2934003b001d0018c1304006307e50018c079400630bbd0018c10c40063009f0018c231c00630371059240076149a001d8343800760a7a001d8265800760002001d8010800760cd2001d8048800760096001d80e3800760b12001d81bf8007615fe001d82c6800760736001d826980076093e001d8268800760946001d8335800760dd2001d801880076069e001d8024800760e4a001d838780076003a004381b88010e0a5e0043802180196027a0065803a804ea003b04cb000ec0004003b0021000ec19a4003b0091000ec012c003b01c7000ec1a1c003b0589000ec0dfc003b0aff000ec1634003b007d000ec0e6c003b0065000ec01d4003b013b000ec04f4003b0133000ec02d4003b0731000ec1cec003b0469000ec10cc003b001d0040c302401030b3f0040c0e9401030bb102b9401d608ee0075807b801d601ea0075852a801d617c208368032c024400cb004b0032c071c00cb0065003ac03dc00eb0129003ac1cec00eb00bd003ac04cc00eb00b5003ac1dbc00eb0469003ac045400eb0b25021340196094200658251801960a1e00658428801960266006580b98019606a20065807c801960e620065836d801960e8e006581a68019605620065815e80196070606ce8024c0d3c009300010024c0084009306690024c02440093004b0024c071c009306870024c16240093037f0024c2bfc0093058d0024c0dec009301db0024c010c009303710024c291c00930bbd0024c10bc0093001b04284010e0096004382978010e0f260043805e8010e01ee073a8018c129c006304cb0018c02440063004b0018c071c006306870018c16240063037f0018c2bfc0063058d0018c0e6c0063049f0018c128c00630a750018c1c8c0063037b0018c010c006306a10018c0884006300490018c14bc00630be70018c1e4c006300310032c02f400cb00f70032c295400cb073b0032c039c106d0049833f801260b06004982bf801260af60049828f80126094a0049824f8012606e2004980248019600ae0065855d801960642006584fd80196136a006586208246200af009d002bc028407b1004981b8801260cfe004982c1801260afe004982bd8012609ae0049825280126093e0049859280126175a0049817580126154e0049855b80126064a09fa8021c0dec0087067f0021c160c0087057f0021c15ec008704a50021c127c008703870021c0ca4008703230021c27ec008700310021c0dc400870abb0021c2a9c008705310598400c6038e00318297800c60f26003180b881e1a0043038b0010c0dfc004306870010c1634004300010010c0e74004304d70010c134c004304990010c1344004300210018c0234006300870018c14cc00630c450018c17a4006300310021c1334008707cb0021c00fc008701c90021c2934008707d90021c1ba4008704e10021c2f1c008704cf0021c181c0087028b0021c0bcc008702d30367400fe0d0e003f81ce800fe09a2003f8538800fe006a003f829e805aa004300010010c071c004306870010c16240043037f0010c2bfc0043038b0010c0e6c0043003f0010c04f4004300210021c2ef40087042f0021c010c0093050f0024c1dcc0093037b0024c0de400930acb0024c14b40093001f0024c12a4009304cb0024c1a6c009300650024c19ac00930513009d4008603ce002180248008606de002182f280082009306870024c16240093037f0024c2bfc009300010024c071c0093003f0024c05c40093039b0024c271c0093058d0024c01c4009309ab0024c1d14009301e70024c291c009303710024c128c009304a10024c0744009306b30024c0df4009307c90024c04f40093038b0024c19fc0093004f0024c14cc009305e90024c19ac00930049002bc22cc00af0b63002bc263c00af0889002bc0dec00af0887002bc15e400af0acb002bc15d400af0af9041a4013e0e8e004f83a28013e0736004f84e38013e0716004f82c48013e028a004f85788013e0f22004f82bc8013e0aea004f841a8013e0bee004f85568221a007f0001001fc071c007f0687001fc1634007f007d001fc00fc009f00b50027c02e4009f035d0027c010c009f03710027c291c0cb5003f8000800fe038e003f81bf800fe0d0e003f82c6800fe00fa003f828f800fe09aa003f8268800fe06de003f8238800fe08de003f8296800fe007e004f85308013e078a004f836e8013e177a004f80cc8013e1886004f80538246a007f0001001fc11bc007f0469001fc0dbc007f01c7001fc1f2c007f0021001fc2ef4007f0043001fc14bc007f0371001fc02a4007f0b25001fc231c078d) (ReplayFast.packedGroup 2 0x40c0ee40103046f03b1401d60e9e007583a8801d608fe0075823d8244200cb066d0032c162400cb012b0032c14bc00cb013d0032c1dcc00cb03790032c1e4c00cb04d10032c0e6c00cb09c50032c20cc00cb035b0032c02fc00cb039d0032c134c00cb049f0032c032400cb078d0032c043400cb066b0032c16b400cb))
def a22 : List (Nat × Nat) := [(13,0x2e803e018009304001c40c204101f00c004001f), (14,0x17401fa0cc064830015a0a904e824c0e2061), (16,0x174018009d04982440e2061), (24,0x6d92e804781f009303c01780ba04f01f008003e004), (31,0x1e00cf06602b015209d0498244082031), (33,0x3e017c09302080e406c02e), (36,0x2e8037418009d04982340e2061), (37,0xe285801f00cc064024c100061028013c04001f), (39,0x38a17006002b012608003881b80a004101f00f0060029), (43,0x1fc0ae049810407e03b), (50,0x5d0060024c100078030814009204101f00c004001f), (58,0x1abc23c09302f01740b205401f008003e00e), (64,0x2580c8056024c0d804802080c004800c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1598 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1598 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1598 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1598 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1598 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1598 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1598 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1598 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1598 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1598 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1598 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1598 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1598 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1598 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1598 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1598 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1598 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1598 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1598 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1598 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1598 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1598 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1598 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1598 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1598 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1598 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1598 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1598 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1598 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1598 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1598 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1598 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1598 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1598 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1598 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1598 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1598 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1598 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1598 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1598 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1598 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1598 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1598 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1598 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1598 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1598 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1598 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1598 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1598 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1598 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1598 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1598 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1598 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1598 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1598 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1598 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1598 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1598 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1598 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1598 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1598 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1598 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1598 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1598 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1598 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1598 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1598 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1598 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1598 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1598 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1598 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1598 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1598 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1598 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1598 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1598 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1598 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1598 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1598 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1598 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1598 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1598 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1598 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1598 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1598 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1598 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1598 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1598 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1598 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1598 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1598 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1598 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1598 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1598 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1598 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1598 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1598 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1598 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1598 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1598 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1598 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1598 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1598 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1598 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1598 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1598 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1598 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1598 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1598 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1598 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1598 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1598 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1598 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1598 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1598 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1598 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1598 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1598 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1598 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1598 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1598 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1598 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1598 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1598 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1598 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1598 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1598 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1598 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1598 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1598 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1598 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1598 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1598 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1598 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1598 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1598 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1598 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1598 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1598 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1598 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1598 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1598 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1598 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1598 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1598 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 38, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1598 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9318) : outRef i%2≠0 → outRef i/2<1598 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9318 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9318 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9318 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9318 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9318 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9318 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9318 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9318 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9318 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9318 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9318 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9318 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9318 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9318 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9318 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9318 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9318 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9318 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9318 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9318 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9318 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9318 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9318 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9318 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 62, newAt (1536+i.val)<9318 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1598) : newAt i<9318 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
