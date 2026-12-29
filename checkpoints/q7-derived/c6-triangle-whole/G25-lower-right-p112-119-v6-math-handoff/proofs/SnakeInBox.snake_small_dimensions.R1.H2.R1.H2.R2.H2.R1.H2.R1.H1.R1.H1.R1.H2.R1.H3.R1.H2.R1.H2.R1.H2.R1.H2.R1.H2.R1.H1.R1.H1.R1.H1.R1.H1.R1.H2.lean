import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1a3d01019c100f47c0695447a4fe47be55594ea4fd0e382eb0ba908206981a43d18df019649fe1804ba0189c62626c4cb718dc9cb272899c94ae51693ecba129dca7b0b78a7c0b6ca780b64a7629d42d821ac86c065c195217485c065065805f82be11c43890de03770abc26f096416e else (if page < 2 then 0x129c4a65fb97d55f357230e597245c7171b5c2827c5a1827a06b01a95aad6aa933d6875a1658595f657395a255994fa531947250134c524d35acd343784dd83774cd0334d3923334cd948393ad333d4b44e4653d52f4a51419ca5c94f082b210882e21dd2aa1a9068140c86801a4113a else 0x96ea59595be53753454d353794d262994e2977a5d4965254462599cc4eed87e4f113c7974e59395b65065ff17fe600114e4571779456977741350565c450525c3a592960254294d251f9414bbd2f1cbbc5dbcbc5628576a289ca34289970728c0a2528bd7041b1c6bd1ae97619504465)) else (if page < 4 then 0x877a1dd86d9bd684cdbd4859a15a8565e028019dd181d9de377ba0007ffddcb81ae06a7775fdd82c5d3072a9d327491d207299ca9729dbd16f15bc06efd61d641561f64199a958a590764319aa64359ab678a5e3978a5e0975a5c0965a58c9612570958254694e252394265e1977e5d5 else (if page < 5 then 0x8f2a3f3746980d607180a6055818603181a731e39d6f81bdf8e59bde8e4e3aa57d960957de1058422102842a103842e10982ea0c689120bb830623e891a0bc88fe2438bf548852354ee4da136f4f49e1a866de1378da23b78d61a578561a48805e28880219288e5d3a858213a87721e6 else 0x657595164e990f63398b862658365de9713562153050612e8491115f425d0573d70f0d3874d062f28a371e446d00e6c2838de23798df637a8e024868dee37f92163818e0a488932634e93224c68c7a45d928625689564ab87221c7871a3db906a090823e401809e0267952413793a3cb))) else (if page < 9 then (if page < 7 then 0x3ae4eb43aa0e8c39b8c88320cc8031ecc703164c503100c243054c042d68b562d48b4f2d28b3e2cb4b1f2c3caf52b9cad92adc98125f897925d897125a495424f091c23ec8d422fc8a116e45b716d05aa168058d16144f0135560f8e216796855a0868059ee67ad9ce67259b065d596a else (if page < 8 then 0x20152fc200d2f94bdcefc39181091fd42dd0ad02b105bc16c03e40ee989662167659d366e198c63d18f063ad8e8638d7585d5574c5d116ef5bb56eb5b796cc57455cc571d5c356c134e4d313494d193424cdd3254c7131147691d4472d1c145bd111443510a440d0fa43a10de43490ba else 0x805a1b78a85f7285022e984fe2e284e21367ceded37ae9eb97095b386b0193567199b966d509242550933d6594b3c216985a5994c64b4a8c2a2ca8a628d72821f887c61e16935a480d22ed91442eb551c2ed11435298bb244f94a4288103f283d406287d03e4e40a1740ed38e200152e)) else (if page < 11 then (if page < 10 then 0x68499af8f65a026de163f58e9a073fadefb762cd4c7671ed934a5f517b21f067d6482235c5ec58f24db30c90d8455255bb76d56f993161f187be4ac85b617085ba49c8e96142927648d7d61f547d4df526a52089885207c8cd2088884e2f9820a20f8be201e86fa00f8b9601d86f62a2 else 0x1ba401700447db4e011dd445d60b640d875261d94864ad92a627975e662196265840315bc99e166ce2f6527629f4e159fe985e6169856613984a611984260f983a60d982939a55060f50451d0b78963ed8b09e0c7d01f417431b774d88e0258f9ed27d31ca17b81f0758eda0b9029a11) else (if page < 12 then 0x7b61cec16f0ed984a93d77d70555549a32253c53fc40a5e16295d62d66819e97b995b357a5a143229a13683e1c97c0991c6a70ff52d949896f10cbd2e8cc277189d1374285c735a939777159d58d3124964757f665f9edf5fdd98648a55e4371a2757e44d643296065700e44700386ef else 0x82a83646eb5b7e6df5b6c6d860f889da2748b5da177569d5b8d1234584621868605a168fc1a357645eeb76a5bfd4938dbd27f59f80514c946749eee18e50397d6d9ea56e032f4566622622d3c33b8850c385de0f89396557c6d9187cb1f2b7d5c9444ae59a464519df6459edd7c89ee1)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x6078db93b10edb0d493f20dc41ba06f154a55303f00fd840d4a058204a1128511301d80c081f21e641ee0c79f0a6e922cd8865c6888b01f57575c677f2635a8d7235d920a32d7579b946e7db9b6e4a154720dc9b62ae34391da32c8cc632e7f4dfcf7f39885817e06073d1b628532428 else (if page < 15 then 0x41bcf3e41e107529b084a1ef8cd654fe2df7b0dd9b6841af6900d4d77171d1058056020549d9a7681d9773adc618655ee78c2e07b767e29d6c3db116c4a29b8bc62f08c58d753515041263c6142e649a127ccbb052a87b21e594fa21e927a06102cf57b1cf300113f662f95115420db1 else 0x3de8f7900a953a27ee6204e614ac1e5c60c5fe9ef2026c18a988cd33174d5406446075070481d535a0fb64f643545cd760446560d4e091df5bd189a0bc87a68c6150a5029a0329791b663fcc454d9947531d0c9331913e506a02f15bc19a27b2dd934d715f871a8ed37e6c1fd3b04993)) else (if page < 17 then 0x3b6842a288515e35d139c34a9f080c58ed42e6840435e53aa0f8c4143654d837cd15de0fd01d40898ee14f1a1773368b6017551314dc512c3480d4f27b4d2749a9e577f28dc062e82e34ea1270369d4d465107ad071cdc14e854c871685bf54e462374145fc0825f5a3d856ce5b3c13b else (if page < 18 then 0x4e649ea26609de3c5c1dd1a443f91810da85278d7a7b409e82e512570b1082f06746293cfd4c30b185cb210ccd758113e81e8d3b810186687bd419c2d7540c7f6561a20419f2666c575142c4d82308aa8229e194802d1d9566d99860ed9a34cecec0769c0664024d47493084049293db else 0x75250110eb1f265801363022441f5f48043339dd504e75efa4d7986c104cb7c0c44baf12a0192716c9c47b1d09804c85e21b795ee5788d961144d8a0d89265364cf77087a196364557b40c4f1241a0f5d3fd1d19558dd165fcc5f36480d6c34dd26f3b152860ea4d46356c20f0bf4d63))) else (if page < 22 then (if page < 20 then 0x55d157a33794f955cd4bc4b312b14fcd2c8677898586b226776ad2ca7359115755d0354b612933ca90334ac19217631bea6685cdb38152c473b90374addba24a5090f4b2599e73512b654849104b156d74ae0d697b798fe683947b4d5d7d818943b2550df1517840c97bd1ef164a502b else (if page < 21 then 0x502c97a849d4b8413d92251f4f2952d54803795f034c51a0d2d511748a55f4261b97f04d943046345f047c7df3c4d9d7d6023515d7cd993b40b57d7520902c73543fe54dc6c462343c4197e4997684bcd4d755d449d069f7af53c151f9b9604c499f51fd5237cf9152342d2c152283de else 0x55b956d8898b5c82d0c0617008873230c72262898363dcc992d986d86a4a19e390ce44908625292281db4f646891ec59938b6c46240bc83f343cd0e0f503b781f87b735f1b684e205df1718da489843bb1abca2c4b546c534b57d383b89a98ef1e3976cd47801f89b5305ce064b0debc)) else (if page < 24 then (if page < 23 then 0x44d9d967c155d876955e37ccd416762860033c06457bb1ee847b80cd508d6fd50814425159f4d5db17eb36803df499cb4c7675d9e52d948666f145814409e217d946f08749f651d85127b5a2484dac202925cdbf08e161968106d60acd17f1b5cd426a4550e48849d936943637f58e04 else 0x51e4b89579c9992f2040933c8a4c7cfcb6f5795ee313a80bb5fa890d2fccdb45f41f3734ed4845f3d4836248aa4752c9ff381cda934c8ccc373d18137d0d2b7c60ca0327d90a6425ee90f6d6381aa03d719342ff4c1d5e673bcd627c049f17afcd6151ac9d77d2d8d77c8e3d377989eb) else (if page < 25 then 0x2f253c05195c65888919686419db3714a1e3c39e241ff87bc4eba21237f41737e501d74e9d3a27b18e1c3864d4a74113e637083650ad95d03b0c98c4ea5e40669e2734e9812c01f19130f4da3f41ac66f27143fb143835076bc7a23381f17352c0c076397b726b1dac286148155a5472 else 0x26285488d8158e564f7b70d860004e097b256532311ef71aa407d4ae8cdd7be14b951e8cac0ff52ac497cb6c51d16545594dbc3608d496334d3e3820657026232688a4d1233c43c880a555f2ea1f3858d556837d5ef9018536090e15545285ee4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2c266133714c914ab50c2546917d5426613984c99618fd4004e31eae2739558984d247665df1622f54696c193902e08dba37c0ccb5522613984e6135899f21344a6130764b8626087bb577a613984e613984c00002fd5cb2a9c418577cbce34749bc587564f7aeccd851ac4293251ead else (if page < 2 then 0x54d66137b92613984e613984e613984e613984e6131592613984e613984e613984e6135442613984c799984e613171063d984d5fb34f89a64021f177caa613573e613984e613984c090622dd9d34ac9e827b6613984c069496e613984e613984e613530c1d836426134095f0e2da902b else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984cbb1984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984c9bd984e6133582613984e613)) else (if page < 4 then 0x984e613984e613984e613984e613352a613984e613984e613984e613984e613984e613984e613984e6135882613984e613984e6132eba6134aae613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else (if page < 5 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613542e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e6130336613984e613984e613984e613984e613984e613984e613))) else (if page < 9 then (if page < 7 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else (if page < 8 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984d26b984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e6134252613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613)) else (if page < 11 then (if page < 10 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984cb9a984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613) else (if page < 12 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else (if page < 15 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984d2a6984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613)) else (if page < 17 then 0x984e6132f1a613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else (if page < 18 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613))) else (if page < 22 then (if page < 20 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else (if page < 21 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613)) else (if page < 24 then (if page < 23 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613) else (if page < 25 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x2613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x10406202d008f101880b4053880b40520118203101680a78810406202f820310178046080c405e02d978446080fc06202f9684a65a11f968447101680ac01bd80bc05600bd602d015802f580ec05a02bce037013801f7017809c00f9c06e029013c08184082021c20410108047081040420198202100c80470810404201dc202100e80460808403a011c202100e80670810404201f8202100f80470808403e0198202100f8066100f80740331f08ec7c2331f088e102e808403b7404201d00dfe03b00f806ed80ec03600bb603b00f806fb00f806c0176c07601d00df601d00d802ed807c03a01bec03e01d00dfc03a01b005fe03700f805eb80dc03e017dc03e017003ee01900b801eb807c032017dc03e01900bfc032017003c101880840233c03e00f003cf00f803c0173c03e011007cd016807401b3403a011006da01d0088036d00e803401724052019004d2019008802648064012007,0xac50a970a690a3c0a0e09e009b20984096e0940092a091408fe08d108a408760848081a07ed07bf079007620734070606d806aa067c064e062005f205c4059605690553053d052704f904cb049e04700442041503e703ba038c035f0333030602d802ab027e0250022301f701c9019b016d013f011100e300b60089005b002e0000) else (if page < 2 then (0x19e06f027803f3c0be04f007e781bc0be04fcf037814409f9e05f028813f3c0a204f025dd026811401bac0b604f025eb02781340976c09e04d025f9034816409364092045004e902c812408b2408e045004d7027811c00f3c092047003e7027812408f5c09e049023d142138a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004140060020008203c01c00c00410204101f8086080fc0620218203f01e8087f80fc06e01ffe03f01d807ff80fc076037fc07603700fff02080fc03ffc08203f017ff02080fc06f0407e03700fff02080fc0770407e03b01bcec23ffc0f603f01dce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4dc23f3605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d807c037019009802ddc07e03700bc081c4082031e20410188047880c4052011e204101880a6080c4052011e203101680478810406202d,0xc850c560c270bf80bc90b9a0b6b0b3d0b0f0ae10ab30a850a570a2909fb09cd099f09710943092d08fe08cf08b908a3088d08770861084b0835081f080907a5074106dd0679064a061c05ee05c0059205640537050904db04ad047f04510423040d03df037b031702b3029d023901d501710143011400e600b8008a005c002e0000) else (0x5f429b7d0a0df425b7d08efb035816c077fc0f605b01dff03d81ac077f40f605b01dfd03d81ac0b7fc0fa07b01dde42e3790b0de42837908ff903b81d40b30207f03c81dff81dc0ae037fe077033815fc81dc0ce037fe07903b80dee2161b88506e212db88447f81bc0ce04ffe06f035813ff81c40de04fe206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137c81a4092029f207103480a7c81c40d2049e206903380a7881a40ce049b08506c2137b0847ec211db08466c2111fa05d0268077e81840ba01dc205d0268077e81840ba04dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c806708164092019f206102c8127c81640ae019b20570248067081640ae019c205902b8127881840a2011e205102480468813c092011c205102781369e11fa701b80bc050027812808c00e,0x9ef09d909c309ad09970969093b090d08df08b10883086d08570841082b07fd07ce07a0077207440716070006ea06d406be069006620634060605d805aa057c054e052004f204c4049604680452043c0426041003fa03e403b60388035a032c02fe02d002a202740246021801ea01bc018e01600132010400d600a8007a00640000))) else (if page < 4 then (0x7582bc15a0abbb05782b4157e20e905882a7a41520a5044f482a414e0a5a90538294113ce0b7057829f9c15e0a9053db82bc1520a7e10608284123c20c1050826704142099048f0830414209dc10508274123820a104f82478414209f04ce0828413e099a104f8264123c20a104f82770414209f04ed0827c13a091a104f8274133be0bf050827efc14209f047d8828412208dcf057827c11f9e0af048823f3c13e091047d0827412208dcd04e824411b5a09d048823724152099044e482a4122089c904c8244113520990488226040e2061020c081e40e20618103e81840830207d0388186040fa079038c081fc0e20418103f81c40c30207f03c8186040fe079038c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84defe12dbf84a6fe11fbf8476fe119bf8446fa179be85c6fa161,0xa1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c031d02ee02bf029002610232020301d401a501760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 5 then (0x3841a20cf064f0834419e0cdee06f034019e0ca063023b7c19e08f027f7837c19e04fcf063823c09fbe0cf063813f7c19e0cb027e8833c11e04fdf068833c09fba0cd0628237b41ba0cd062f4832418a089d90648314113d20d90648317441920c5044ec83441920c5e7067832418f820be05e02e01600a00204001820be05e02e01600408003041780b805802800810106082c41430106082e4143820b90588286020c105e82870417a0b1050c041820bf050e082fc17a0a1bf05b82bc13ffe0bf05d827ffc17e0bb057df82ec15e09fbf05d82dc13f7e0bb05b82bffc1820bf057e082fc15e09fc105f82dc15f820bf05d82bffc1f60bf05ddf02f01760b20550268075f40be05e02ec16409a01d7d82ec15603bbe05c02dc1640a604b00dbd817c0b805b82c812c036f705b829c06fe20b10548247c41620ad054d882b4152091f105882bc123e20c105882bf041620af048f882c415e0a9b105782a4123820b105782a7c41620af056d882bc15a091c105882bc15b620af05682a70417e0b1057d882bc15608fb105782ac14fda0ad0558296c415e0ad055f582ec15e0ab,0xcfe0ccf0ca00c4a0c1b0bec0bbd0b8e0b5f0b300b010ad20aa30a740a450a1609e709b80989093308dc08850855082507f607c6079707670738070906da06ab067c064d061e05ef05c005910562053304dd04870458040203ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7481a79c0cfca065e1030ef817f740bbb2059d1028e68137240937e03fbd01edc80e6c40635e02fad016d580aea40534e027a5012d080867c03f3a01d9900cc9804e440231a00d89004c041e20e1060c041f20e1060c041f20f1060c041fa0e1060c041fa0f9060c041fa0f9070c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0fd060c041fe0fd070c041fe0fd07cff83dc1be0bf8083fc1f60f78083f41f60f5ff07e83ec177f20f70748367fc1f20f7073ff83bc19e0aff1077833c15ffa0f107683afe41d20c9054f883a41920a9e90738324153f20e90738327fc1c20df067fe837419a09de106e833413bfa0e106e8337e41b20c904cf08364192099e1068833c123e20e1068833f4419e0c9048f8834419e0c9,0x8f708e208cd08b808a3088e08790864084f083a0825081007fb07e607d107bc07a70792077d07680753073e0729071406ff06ea06d506c006ab067b064b061b05eb05bb058b055b052b04fb04cb049b046b043b040c03dc03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3f812607e011fc024c0f0023e0049818004780093020008eb812602e011fe027812607c00f7c027812607800f4f024c0e601ef004f024c0e001ee004f024c0c001ecc04f024c09801ec804f024c09001ec004f024c08001eb604f024c06c01eae04f024c05c01eac04f024c05801efe04e024c0fc01cfc04e024c0f801cf804e024c0f001c9c04981cc039e009c04981c0039c009c04981800399809c04981300399009c04981200398009c04981000396c09c04980d80395c09c04980b80395809c04980b0039380930118073f813009303f0063f013009303e0063e013009303c00626012607300c78026012607000c70026012606000c66026012604c00c60026012604000c5b026012603600c56026012602c00c4c024c0460189e04c024c03c0189c04c024c038018fe04982400fc010fc04982400f8010f804982400f0010f004982400e0010e004982400c0010cc0498240098010c804982400900109c0498240038010980498240030010cf062830409e045020f14189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7b40dbd606b,0xcba0c8b0c5c0c2d0bfe0bcf0b930b570b280aec0ab00a740a3809fc09c009840948090c08d008940865082907ed07b10775073906fd06c106850656061a05de05a20573053704fb04bf04830447040b03dc03a00364032802ec02b00274023801fc01c00184014800ff00e900d300bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x7a015ea033cc02be80cfb01b80ced01480967011e402a005e806402b5806c0172c01a00bac01a00b9c012007b802400f1401a0058a009002f40396f16381ff03e012607e03c7e03e012607c03c7c024c0f0073f004981cc0e1fc0e004981f80c1f80e004981f00c1f00e004981e00c1c00930398183c01c00930380183f019809303e0133e019809303c0133c01980930380133801980930300133f819009303f0123f019009303e0123e019009303c0123801900930300123301900930260123f818009303f0103f018009303e0103e018009303c0103001260730207003001260600207f02d812607e01b7e02d812607c01b7c02d812607801b5b024c0e6036f005b024c0e0036e005b024c0c0036cc05b024c098036c805b024c090036c005b024c080036fe057024c0fc02ef8057024c0f002ef0057024c0e002ee0057024c0c002eb6057024c06c02efe056024c0fc02cfc056024c0f802cf8056024c0f002cf0056024c0e002ce0056024c0c002ccc056024c09802cc8056024c09002cc0056024c08002cb6056024c06c02c,0xc770c640c500c3d0c2a0c0a0bea0bd70bb80b990b790b580b380b180af90ad80ab70a9f0a870a4b0a0f09e009b10975093908fd08ce08920856081a07de07a20766072a06ee06b20676063a05fe05c205930557051b04df04a30474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x2e416e099b905b82a7041720b7f405e02e01640a404a5e8297d4173720a5bd05cf282a414b5a0a9052d9824e6c1272e09395049c9822e4c10f26085f2075032fd03c81d7d81cfb81cf5812c057ec0d602bda06b015e9033809fb81a40cf9408a025ea065022e903281175819f38197d816c0377c0b601bba05b00dfb02e816ee816c097dc0ae017b205700bf702c815ee815408b640aa045a201900a804c0240114009f407a01dfa03d016fa02d00efd02080f6080f403b0407a02dfa03d01dfa03b00efa03b016c101e80efc80e4033e4072029e4052019f204101cc101c8066080e4053e4072037e406e019e406e0298203901bca015ea03d,0x7ca07a807860764071b070606f106dc06c706a50683066e06590644062f061a060505f005cf05ae059a0586056505440523050204e104c0049f047e046a04560435041403f303d203b10390036f034e032d030c02b50294027302530232021101f001cf01af018f016e014d012c010c00eb00ca00a9008800680048002700140000))) else (if page < 11 then (if page < 10 then (0x1fc0f80780380126081fe07c0380126081038f141ca0c9e283f81980c804981fb841700990498223f81f80f80498204083f80f8070024c102041f8070030012608103fd4024c051fe0cf057827c1277c0af04f8264126091a0030010004101f00c0041b80bc04e824c123fa0e104f827412740060020008203c01c00bc041e20ef072033c127b00c105002641278a0ac05402941275501271e02f016c07c03b010007c02d4005f82c410004101c0083601700a004c824f8a0cd064d8010006102f01700a00208003081700b005001e008003a0140064001fc0f407603081780b005001f0082fc07f03d01d80dc05e01f78030011408604201c0081520a004c8258128091e28134093fa0f907afd83ac157da0eb055fd83b41d7ce0c7053fb839c14fd20e7053fb83a41cfda0e5062f4839414bd60e7e7072f9824f6c127ae093d5049f203501980c80628213f417a09dfd05e82b6f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe4172099f905c82a6e4152099f906082e704172099c105c82a7e41720b7,0xc9d0c540c0b0be80b9e0b620b190ad00a870a650a2909e00989094d091108ad0871083507f907e1077d072606ea06c7067005f30576051f04c90480045d043b041903f703d503b30391036f034d032b030902f402df02ca02b502a0028b0242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x10903901680ac05400949c04401200500180090901100480140060025040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b32f18d4180040e046ed07001836c1b0c1ac056b5057f04c0063961c5c1cc066e5870307201938b1bb41c8064e046d906d016b581a1c19804ced473f07903c00e4070eac72d07501aba01c5c1d406aafc08a043021001400600268832e8320091dac1f0078eae0f2039710175c401d71016dc401b76b07e01f3581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315fefc08003f81f40dc05e01d80defc08003f81e80ec04f01f4001fe0e106e033c19a0a08e011407802000e806800bdc0bb05802bc14c08ef106782f815e0aa048c001f80e106f03681b00d40680332000f907b039418a0b8ee06782f815e0a905302479418a0bc05c024fa41ca0bc05c024fb817c0b0057829811df00c805c0264126088e705f02e016e09301b4f02701300930208087f81f00f00498204083f20e106082641270007c03841bc0dc06803201275809c049824011bb80bc0500274127c80ac0540294127fc0f8070024c102041e505d82a0126081e2839419bfc0f80780300126081,0xdcd0d830d390cef0c980c660c340c020bd00b9e0b6c0b3a0b080ad60aa40a720a4009f409c209900937090508e008bb08a5088f08790863083e0826080e07f607de07c607ae0796077e0766074e073606d2067b062405cd0584053b04ca0480042a03ee03b20369032002d7028e0245020901a50169012d00f100a8006c00490000)) else (if page < 12 then (0x1c00dd0660270127c4070827c12608ee283941260900084b009a03c01800b4054024f107582ec1600ad05271416e037d805c028013209604a5b024006c010bf45d1070833413a09902080f6000fd07d03d019a0c505e71417603bbc02000fa07903b01a0071d58e0617004001c40c804f02680c0053dc0cf05f02dc15e0a9048ce817407a01f00ec05401ac004982040f2041e283c01980c804981c3f818009304081e7f41c20cc0560274127c5060024c0ca040e28394180093020710126081fe078027812608103e807bf81f80f0070024c103f00f007003001260818003c41dc0ec06802a7f41f20bb05c0290127d00dda06a0330193c41c80d4068833c18a0849701b807c03701800bc054029b4c09c00e5a604c0063901a80cc06282a4122089e004e026012602100fe002781260900108076f00f8064027812607f03e80dc03db80bc04e824c119dc0be05802bc15408eee05f02bc1540a60474600c204901c0064028011a003000e204101f00f0070020fe07d03c813c09a03b01be682f013a09a04c8247b5840418207c03c7101820bfa0030010004101f00ec070030eac70303501980c9d58e06071037819009fd58e2e0e503f81c40df9a0bc0500274127d58e060e403f81bc0c804fe8210107903040fc07203874038b81bc09e02f80030417c0bc05c0244081c00d006002c013c09c0488238118020f907883b81d80d00586c02e013e09d04c825a800c004001fc08203c01b8082800c00400104078037010007ff01c00dd06d0350139d40da066032c115fc0f807b83981adc80b405602a008802400a00300124e07202d01580a8012,0x12ad1271123411f711a01157113410eb10bc10560fff0fdc0f850f050eaf0e580e1c0dd20d960d4d0d100cd30cb00c5a0c110bc80b7e0b350af60aa00a3c0a1709f2099c0953090a0899085d081407cb0774071006bb06720633061005ac056d052104d50499044003e703a8035102d4028b024201de017a013100f500b9004a0000) else (0x1fc0e006f83681ac09e9601b006002d0150033a01b00d00648318111b00b804c8258128088d8050026412c0940446802c01400910470223401400910470230111c20de06e03601a00a08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e3201300900448218109800a104f0270130090e005082781380980484001fe0f6077037817d0007f83e81dc0de05f7402e01600a90530293e01e00e90730390151f00e907303901900a8a804c02401120860427e03c01da0ea07203333015809c0468228109b00b804c824c123fa0e10608274127c20cf04f824c123d40ba05602ac115978c6a140060020007c03c01c00c3880c004981f40bc020e2024c040019e820fc04981f2bf024c03a011006801ad3827812601ee82101060824c0f8078e20274127c0098049808403e011f0056024c120031014eb1049f10126079fc04981f00e00408e00ec03e01d00c8033ab1c0c0fa06d03300b7a01c0f57838012607902d0166f008003c81d00e206701bc001f40e806b01d80c005a024ba00c1050824c03c0109e04c024c120061010f8833c17c0af0530247880fd078830415fc40498107f41ca0bc05c02a4127abc12606a0330193880fd07582bc127c407c839c15e093f907883a81d2093f9070036412606002400631a02b812609002080c7a083c0126070f804981e00d406603274107c024c0f1fc09303f01a80cc064cd05d828013a093f907502f81780b705782b4127f80e005e028013a093,0x110110b8106e10250fdc0f930f4a0f010eb80e6e0e240dda0d910d480cff0cb50c6b0c220bd90b900b470afe0ab50a790a3d0a0109c50952090808d808a6085a082807dc07b907700727070f06ec06b00666061a060205b6055f04fc04b00467041e03e103be0375033602f902bc0280022a01de01ac0163013100e800ac00490000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xb002000c205e02e01600a16004001840bc05c02c00825006801c00c00520260124b00d803c01800b40540249600f006002d01500900197804001e40e806802c00e29806c02e014009a04a0064400a0020008803801800888014006001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003ae007103701b00d00500185c010007103701b00d0050b802000e206e03401400617004001c40dc06c02800c25c06e01f00c005e02a0074400a0030010004401c00888014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500196c0b105582a014e093f106482e015a0a90444001f20f607a03241710007e83d01b80cd056ee028013a09a04a0233f81800bf05d02d815d1802c008003201600470030014209c04c0242f014009d04d0250119f00c005c82d81500988083f81f00f00700302020fe07e03e01c00c08083f81f80f80780302020fe07e03e01e00e08003f41e80ec06e02f3801800a104f0260121d00b80548298148088e805c02c01520a60447402e01600a90520223a01600a90530290111ec0ee074039c18c0a6ec05802b41540a40467603701a00cd0650232f808003e81e80d805cff07d03d81dc0de05f4001fe0fa07b03b81bdfa0fa07a03b01b80bc8003f41f40f407602f2000fd07d03d01b80bcf807003641ac0d404c7c03641ac0d40640263801b20d606a03201317804001e40ec06802c7003741b40d40660273f01ba0da06a0330139bc0be04f826812c08ed0058024411c08c0447702f81600af055029a000f107703b01d00d0,0x13ac135512fe12a7125011f911a2114b10f4109d10460fef0f980f410eea0e930e3c0de50d8e0d370ce00c890c320bdb0b840b2d0ae40a9b0a510a0709be0975092b08e208990850080607bc0772072806de0695064c060305ba0571052804df0496044c040303b90370032602dc0293024a020101b7016e012500dc0093004a0000) else (if page < 15 then (0x9681e80dc06c03581280557f03b01b80d0067023009afa07a03701b00d604a0155840f406e03601ac09402ab081e80bc05c02d81280351f03b01780b0057023005a3805c01d808003e01d00a5f80fe07d038813c07601fbf01fc0ec071030813c07dfa0f907b03c41d00b8f807002a4140099049fe033015a09d0498247f01f00f0060024c103900c50540240112086fd07883b81d00e1066df00fe07d03c8170077d80bc05682a412208cee05f02bc1540a90477083041760af0548102000c105d82bc15204093019805c028013801b0415a09d0498247f419a09d0498246b414009d0498247880de04f824c11db80bb04e824c119d80bb05782b4153c20cd0568274127fe0fd07c8334177e20cd05682a413bc20cd04e824c123fc0f807b835816d6c0ae054029c10dcc0b6054029c10dcc0b6057029c10df00f7073035816dfc0fb0750368175f80fb07503681750007f83f41e80dc05dc001e40ec07403081780b005001c00830010006102f01700a004101f00c00418008003881b80a004902080f80780298f017807c037010007c0340198f01fc09e03e010007c034011b002000e206102f013404001dba03d013c07603700f80740336004001840bc04f02480800333a05d01fc0b603e01d80c803b7e03f81d80dc05b02780f807718034812408a03801000640291802480e004001900b0052f808003e81e80aa04501e5e010007903a015c070017b802000e206c034013c0611801b8080032014008801e3805c01e008003a014005c001c20c105f02ec132040ff06782f813e09a04b023a1004801400400120060025e010007903b01d00b0038bf02000fe07a03b01b80bd7c04001f40f407403600f2f808003e81e80e805c01e58010006102f01600a0020,0x141c13c5136e131712c01269121211bb1164110d10c4107b10320fe90fa00f570f0d0ec40e7b0e320de80d9e0d620d260cea0cad0c710c350bf90bbd0b810b450b090acd0a910a550a1909dd09a1095708da085d07e0077c071806b4065105ed0589052504c1046a041303bc0365030e02b70260020a01b3015c010500ae00570000) else (0x1e00be04981c006c02e01465c07c82f812c03a01b00b8051d000e405a02b015002400a0030012fc08003f81f40dc05b02780fac008003f81840ae05001000679f1bb6fc08003f81b80d605e01d80dfab1c0c2fc0fe04001fc0fa06402f013c07c03b8003081780b005001c008003201600a6001fc0c204f0248104060019008f4037681fc0de064027f0833c15e0a004f824ebf0440114086042013c092030016808002200488014009e0300148080022007ed4703a003000fe04101e00e00600208f017809e03e010007c02c011bf02000fe07302780fb8183900e406a0330193fc1e20e106f033414009d88013c06002000880300111e02f00f807602000f807402d7c04001fc0fa06c02e00eff41c20de06c0340141ab838a065dd80da06b03531b02d815c0360176ae0660132fc02b0059970180040c680b601b63405700bb430320091b641c00da030016a7406b02d80f807803b005e002000b004101e00dc03e01900a7f83f41f20dc05ddf010007d03d01e40b803cb604c024c082039e820fe04981fb8a13a03d00f807803b01b806b8a0ae049815405dabc1c00930307f027812604100f5f9073830417c09301b5d82dc15e0ad04980eb8a09e049819403dc5072827812601ee2827812605500f5e010007903b015408a0389b02d80ec03e01c00dc0640079d02e80fe06b01f00f0076032005da7064024c09169c1e0093038708324152099049f08324132093048df02dc15e0a904980da000c105f02c0140040e105e02741340940464a00e206701b80c0052024e2830416e0b2057829812d1803c818408201d00c80225004901c00c005202601247809e04101b807c034019,0x132112cb126511f2118e112a111210ae10140f970f270edb0e920df80d940d7c0d180cb40c6a0c1e0bc80b710b0d0ab60a6d0a480a1609d709b2098d09680943091e08f908ba086307f307b70760072406f2068e0651061f05e30597054e051104d40497044003dc036b0339030702cb028f024601fc01b3015c010500ae00570000))) else (if page < 17 then (0x3881b80d806802800f006002d01500930010006e02080f806002f013008001d8008003081780b805002080f8078019eac72d0be03fc1f60bb04001f40e802d8003c81d00d006102f01600a00380107f03e81e80f205c02780f8078037f2071027812408203e01e00bc0410007e83e81cc0be05d82bc14a093e204901c00a40480200088032000fa07903380dc0600290125800fa07103081600a002000ec780ae04f01f008003e0190077f03e81c40c205e02680ec0417e03f81e40e206e02f00f806f2e037010407c02f015004401d1e02f00f807602000f807401d6004001fc0c20580278124041fc0ec071030816009e03e0107e83e41e20d00678314160093c105f02e015e09d04881023c05e01d808003e0160074400a002d010004401c0089401e409203001480900112c03881ac0760300168092f008003f81e40e806801bc001fc0f907a03c01cc0e406b03201700b60547f02b412604101f807ebf827012601c9e04902280e006002d014808003a019008f142e00fc04982000e206e027812406002dc680f605f02e016409601b780300100071037014009a04101f00e006002dc004001c40dc04f02681040700300168083f019e0c004001f40e206102781340820300106002000c205e027812408203e01e00800338008003881a009e04902080f806002f0105c00e206e03601a009e0490187101f20918003e41ec0f4070037c1a80b804c7101f809804981f0041d58e061c40bf02000fe071032017a5803b01800b404801d005df810007f038819c0bc03e01bdc0100071037019c0c204901858010007103081700b604f01075638185f010007d03881980b803beac70303e81c40da0668003081780ae05001b8080032014a0038018008003201600a004401c008e201fc0fa020bf01fc0f406e02b813c07c037be02000fa07102d8134077780ad05502a412208cafc0900085f810007f033815c09e03e8003e81c40dc04d018008003a011ee05d82c015e0ad04f823bab1c0cafc0c5045021810807f03e81c40c804f024811406002000c80463005702480dc040019004702357824f1b17441d80bb01700b0051ac0cba1c50260123570714098048e801c506401c80b405602a0048014006,0x196218e6186917ec176c16ef1680161115a0153e14db1477141313b1134d12e91285122111bf115c110610af105810010faa0f530ebb0e720e400db70d2c0cd30c3c0bb20b1b0a910a0709a30980090f08c5085207fb0797073306cf065c061005a0052404f40490043903f003cb0374030402ae01c6016f014a00f100b200800000) else (if page < 18 then (0x4001fc0fa07403701b00bc03b01bc001e40c205e028012405202000cde02480f8076037010007c03a019a804001e40920300148090040019bf82000f207603880e00600290135e02c00f804001f00c805801c0088003e81e80e8071037014005a011b803e01e00dc03e01d00d006401d8004101f00f00520260120064023c007f03d01d80e206102e013c0417c04001fc0fa06502280f0077fc0fa06102f01540a003b0107e83901c20de06783041320938003c81c409203001480800337c08e02000fa05b01d808003bf40e8071037018409a03c01847007801f00e805002200b9b02d808203b01b809802d2801b80c005202400c801e5806c01800b404801d008dc40ec071033813c092026bf01fc0fa06e02f01040771c01d808003a019008802e3807d026808003a014008f1426c07602080ec06e016bf01fc0ec07102d80ec03ff20f106082f81780af0205e00f207403881840920388c016006e02000f80640297807c01f40f206102b80de3c05e02080dc03e0190074001c40dc0490148098023fe0f1070837014009f049c600ae049010006400f6a0aaa0fe04e01f80396981f20c90498104073fa0e106c8274134099bc01f40f207602c0106300580208074032016e7e0fe07e01f80f9cfc1fc0f003f01c32f03001200400085d204f024003c010ba4098048006002174813c09800f0062e9027813801e00e5d204e0260038018cd05d82bc15a0a9f106482b4152099aaa0fc05701f005d5541980c002601039f83f01e007c0386af04981680ac054d5e0f004981c2d812606501b703011ef02f813e093048cb815c072037019007c03701800bc05a0120070012e20d0056028012208e03601a007803801800b4053fc0f006001fc0e206b02f014008203e01800830010007f03b01b80bc04101f00f0070030b604001fc0ec06e02f00f8070037019005b0010007103701b00a004101f00f0070030eac7030be05e00fa07903b01c4076038,0x165315e3157315041494142313b4134412d5126511f51191112f10cc106910050fa30f4c0ef50e9e0e470df00d990d420ceb0c940c3d0be70b900b390ae20a8b0a3509df0995094908fd08b4086a082007e107a20763072406e506a60667062805ec05b00571053204f304b404820453043b03ff035a02b5021e0194010a00800000) else (0x6282e01500a004c824c121d58e0617009401c40dc068028011406e02d014c400e205001480800320110074001e20e406783141820ad049c001820be05682a4081fc0f805f02e016e09301b57e049813c03e00f0026af0bf824c10007f03081780a805001f008003e00ed6065d0e281840a204fafc09302800dc04001900a004401c00c005001357824c0be054027807f041780ac0500274126090eac70307201fc0fa079038817809e03e01e00df8419e0c1057827c1278d017c0af054824c06dac0cba1c502aeaf2bf071423c09302f00f806e02000f807401d0006082f01700b0010807c03b10028010406002900c804401940040018408203e01c00c003bc5060014401f1802c00e004001900a001ff419a0bc05682a412208c8c01e40aa037010007c033f00e00628304140099049e5c05d02b815802bd5c1c5002c600b00490208074032011bf03f810007f03e81b80c805e02a00dc04401f0094001c20c105f02e013a0408003841820be0578244081abc2c009304001f40c205e02a0140092020eac70309701c40dc06401f00ec06e030017803b5785801900c104982000fa06102f01400900450104b00d803c01800b405200cb802000e206502801140616004001840bc0550228082fd17441d80c105500b00510006802080f80780300148098040008fc07c83c81e00e4066830415e0ad054d8010006102a814008a020c680b6057010407fd58e0617004001f40e206e02800c0053280328114070030014809a740ba03f81f407c03c01d80c80558d016c0ae054009e5807d03880f006002d01500a7dc1ce0be05802bc11d8d816c0ae03f810407fdc0eb06082f815e0ad0477f024c0e206f032013f8813407802d0148080032011eac70307303900cc064c003e81840bc050026810407c0380106001f40c205e02801340820380180083ab1c0c2e008003e81c40dc05002480c30010006802080f80780300148098049d58e0617007201f40f207103701400615006802800c0052024010006402200ec003f81c40ce05e028010407c03001050410007103701840bc04d02280c00410007903401840bc05001c00800320089203c01800b4054024010004401c00cfe07d03701840bc05c02800ec06e020,0x197f1929188f182b17c7177d172716db163415e8154e150214ac141213c9137d134b12b1124d11e91185115510fe10a810510ffb0fbc0f970f400e9b0e440ded0d600cc60c1f0bc80b710b1a0ac10a4409c70970093108b1085a07e907aa074606fd06b1065b061205b0056404e7046a03ea036d02ed027001f3017500f8007c0000)))) else (if page < 22 then (if page < 20 then (0x1fe0df06a02d815c04101fe362fc82d815c04101fe3605b02b808203f00fdf010007d03d01e409a04501e65e05d02d815c04101fe3605b02b808203f01df8833417e09302080c7f01e00ae04981f0082031bc02000fa07903401600717e0af0498104063c507c033019009303c7141980c804c024c031ec0ee073833c1920af054f883b81ca0d006282c38a0f1068033c1920b605802bc1580a80498246fc17009302080c78a0d006682c015a0a8049824411dc506603201580930167603301600ad0550290126090f00498240082031014e3405702b0082031b6056024c12004101b00c66c0b603f81e407c03b01c00dc04d580930480104062029f8056024c12007802080c7f816c09303c81dc0d4064f806402e01520990498247b81d20e705802bc15808e0457141e00e504981c3901a80cf066032418a0b0054828012208ec905c02781380930208087c01c80cf06602bc1580a90498104063dc0ea07202e81600af05602a412608ef0057024c082031014f802b012609002080c7a01700b005682a4111e00b60498240082036018f8026012609002080c40317e0b70498104063c5068833c1260910387883901a00c806282c015a0a8049824411d5c0ac0498240082031ac04e024c08203dae05602601260410188063c015c0ac049810406397438a17007e03c012608003501a009e048f0057024c120041018e002000fe076037017808203e01e00e0041f80e005d828013a093e283941c00930307c83941780bb0498206e812603ac680af054827c126036d5e093030817c0a804fcba1c50b0024c10006102f014004001d008df82d304401c209302800c0040019008803b5785f81c809304001fc0f207203701900bc05401f7e83e415a0a9049c001840bc04d01e0074032011afc12e04981b809e03e01800bc04c004cf05f028013e093cf06082bc14009f049f5638198d01c80a904981fc0f20770327563819ac0cba1c50b802000e2064028013c060029,0x1685162f15e31597153314e7149b145213fc13a51369131f12d5127f1236119e116210f110a710440ffb0fbc0f660ef50eac0e560e000daa0d470d0a0c800c2a0bad0b300ae70a9e0a5509ff09a9096d092308990850081407be077506e8069f061505cc058f0546052404d8048c03ff037202cb028f022c01ac0170012700a70000) else (if page < 21 then (0x3e016c09302080e70417209303c0063f41d60bc05802bc15a0a4fe05b024c08203f01df8024c0f206a0348190053fc0f805b024c0ee06a0327e83ac17c0bc04980ea6c0b603b00f807603801b809ad813c09302080fc077fe0fd05f02f012603ab804f02701260480208087f01f00c505e02e0148093fe07c02d812608102080dbf41e20cf06282c0126081fe070830412607e03e00731a030417e0360174001fc0fd07c83841ac0c905c02da000fe07e839418a0bc05d024f5707140ab97438a09303f817c09fc5072830417609301b5d008802e0126050018004401c00ce4070024c0d40660320183f41f20c105c029012700078833c18a0c1054824f8a0fe07c030417c0b7049e3407b030417c09301b7141c0093038814409f5f812604f017803c009abc1f80f004981b405b0007c83c419e0c5058024f58197438a065cba1c50b8024c100071037013c060029d6065d0e281c40a204ffe07e030417c09301d7563819ac0cba1c50b802000e206e028013c060029e2833c19a0b005682a012609104763408f030417e09302f00f804001f00e806401dabc2fc0e404982000fe07d03701900a804f01f6b032e87140a204f008e5d0e2838012607903081740b3974afc1c5088024c0a0030010007402200ee004f0270126021008eae0e28397f41b809d0498247f413c09804982440c0041010807afc82f815e0a904980dbf41f00f0060024c100040eac7030b8039010007903881b809e04d01875638185c01c808003c81c40dc04d0180047e01c00c806002e013c09c04c824efc0bc04982000fe07903881b80bc037fa05f02f012603ae706482c015e0a9052022358197438a005d6065d0e2817807c03b01b807c03a019fe07e02f817809301d7e02f81780af049810407bc507c83d817c0b7049eaf078024c0da06603200b7ab1c0c18008003e819808203801680a8052020f006f02f815c09f0498104063f40be05d82a813403abc050027413409404001840bc050018008002200e,0x16ca168e165215fc15b3155d150714be145a141113c81372131c12c61270121a11db116a110610e11095104b0fd80f820f390ee20e8b0e3f0df50da90d5d0d060cd40c540c080bbf0b180aa70a0d0973092708c1083407eb07c6078a071a06ce067805eb055e04ee0470043403de03ac032c02e3028d024301ea015000ed00a40000) else (0x18d016c09e02080ff1a02b813c04101ffe83c81da0e6056d5507f02700fc01cf2072033c17c0af055029813f55415809e016007ae802400217481820a100f00700315541fc09e03f007aaa838013c06000f5d004c0062aa83f813007e00c55507f03800fc060ba009e00f5d004e0073f81f80f90600046000f207883a01a80cf06282c0109e40f1072033c19a0bb05682a6e8169c045748b52022ff07903bc1c80cff2077839019e0aff207503981c974822009c04c014008203000880380110007f03e81e40ec06e03400f8076038ae04001f40e204f01f00ec06002f0168046000fa07902b80dc04001900a73f07c03c81e00780384001fa0f907b036017197025c0ba05702b00dc03e018003ae008003c81c40dc05001800a6d80fe07903881b80bc03e01c00dc06401680030817809a04502080f806002d0148082c012c04001840bc04d02280f006002d01480822006102680c005a020008803af017009a03e01e00ec04001f00e804401d0007e83d019a0ad04ec001840bc05c02800f004001d00d0052800c003c818408203e01e00834019e0af05682441180888003f81f40f407902c013c07c03801bc001f40c205e02780b403a019008c001840bc04901c0064028011b002000c205c02c013c041fe0f1076034019e0c10587d027813406002d010007402200ebf40ac05401c4062011b002000c205e02e01400338d015c0a802080c75707140a204f008d0018004101f00f006e0300106ae0e281840a204fe204001820a08c01840920290100074033ac0cba1c50660322000f1075833c17c0af048f883b81d60e406783301920c505f02bc126091ff07582f815e09301d57e049813c02200f0024001840bc05002680b403a019f00560278126041018807b8013c09c0498104043e00ac054024c082031e284001fc0f907a03c01c00c806082bc130093,0x1545150614c7148b144c13e913aa1385133912fa12bb12961257121811f311ce1192112110be1099107410380ffc0fcd0f4d0ed00e460de30d970d4d0cda0c760bec0b620aca0a6609dd0993091608b2085c07df076f070c06b5065f05f005a4054d050e04cf046b042c03fc03a50366030f0278022f01e30180012a00e100980000))) else (if page < 24 then (if page < 23 then (0x7563819ac0cba1c50b80390100071037013c06002dff067827c13a093048c041fa0dd06082fc1780a4049c001fc0fd06f033c1980c506082f01740af050024c122040ff067828013e093048c001fe0e106082bc122040fd07883b81c80d00628304160093ba009d04980e6a413a09904982475707141fc0fc0780304126080030817807202000c80478a0e0049817c09e01feac6af07e03c012607d03201840bc054028013c09202d0100047fc1fa0f90668274127fa0cd05682741274007f030016c09303f0104070031017f402bf04b812606e032013c07c03701800bc009e20c005f02c012609103f8100075d58cba1c50b803b817c0af049823810007d03881b80d804f024dfc1fc0f805f024c10007f03e81e808003aeac72d31a05f81fc0be057824c10007f03e81e40dc05e01d75639682f81760af04d01fc0fa07b01d7f83f01e20e106c033c1980c9049f5638185f01c808003e81c80cc06402d8137811b0c12606102f813f811b0c2c009304001840b805002780832e871422009c04c024c0a0030010004401d70072038015209304001c40c8060028013c092030bc03f81f00c805b027013009303880738019a0c104e824c123f80e00608274126091c685d0054824c08203f01dff83f418209301d6af04981cf5783fc17c0bc04981f0075900a804c024c12008003c80e00600200085402000f204901c00c005202000cc001e40c205e02480a4040019008df02f015c0ac04980ebe01e00ac04982000d404502080f80780300148098040008d5e16004982000fe06102a014009a02000cdf02f015e0ad04980eb8013809304801040420108003f41f40f907003141820bc04e024f880bf057fb02f816e0a604b00da50118028812408a0300148080032008d6065d0e28397b587102020f206081e0041d58e0611104001c409e04d01c00c0052008c005f81840aa041ed610007f83f41f40f907903b81bc0ad03f4041f20f10600046740ba01f00f0076032006802f2e02fc13e03a0177f03e41ea0c0008e002000c2055028011408203e0180083c41dc0ec07403901a80cf06282c0109d58e0617c04001f40f40740388198079d58e0606f032013c05f97438a160070024c10007f027807c033ac0cba1c50b002000c205e02c013c0410007103701b00a003c01680a4019fa0e105e0274134099ba009c04c024c082021,0x1aef1a4819ff199b18dc1893183c17cc179a175e16aa166015921549150d148f13f5138512b7122c116b10eb107b0fee0fa20f220e950df00d720d290ce00c870c4b0c260bcd0b430ad30a630a1a095c08cf0886083007b2078f074606c80696063d05b0057404e704aa0446040703cb034e02d102510205018501050095004c0000) else (0x1c507c830417c0b704980eafc17402380f9070830417c0b8057824c08003b00f8077f41f20e406082f81700af054024c081ab8afc1c509d047023009302b80f807602000f8074033ab81fc0f9075830412607e030817403b8d01fc0f9072038419e0c506082f81700af054024c0fc04f02000f006c01d00d003b811b0c12605f027807e740ba01f00f007602300d7f82dc1271c02a811407602000f80770013a0930207e838414009d049f0207e824c0c001c00870236195f823c09302f013c07c03b010007c009c504f024c0c205f027f8036016e09302080d8062018ff078033c12604101880a403dabc2c00cc064024c10007903081780a0020e283c0126061028813ffc1fa0f10678314160093c004981e40c205e02c014008203b0180083fc1fa0be04980eb8a09304801840a204ffd07d02f812603ac804c024c0f206102cff83f41c20c10498078039f00c805c02a01320930487c033c17c09303c0104042019ba00a904e024c082021cba1c50b0024c100079030813c04197438a0c004982000f206102080f00700300106af060024c10007d03c818409e04101d80c003ff809e049818408202c010f141f80f806002f816e0a9049818408203b0177c033c17c0a90498184082021cba1c5060024c100079030810407802f0104001e20ee06783141600a9049e0024c100061028810407c030010007ee8030012608003c01840a004902080f806002000fdd007e83301920c005682a413a0930388186e8030013a09304881c40c37401f80f9078030013a093e046c30a0824c100061028013c09a045018008002200efc0780380126081020df8078033413a0930480104062011c004001840bc050024811408203c01c00c00400110076af07e03c01c00cd064030013a09302080e0040011ba00c005c027412605001f00f00600200088038019c507c82f81780b704980e806d74013a0930204001e20e4067832018a0b0057824c11dabc12607f03881b80c806102f016009e03e01d80dc041f80f806283041780b105782841276007c033012608003081780a004501000670413a099049f142c00f8078038016c09304001780a00360105f02f015409301d7f03e01e00e005b024c0c005e02780f807603800f8067a41a20cc062824f8a0e4070033012606a0330182000f107703901a00c505782b41270007f83e41e80e706c0327901a80cf066032418a0af0548274123d58cba1c5072024c10007103701840bc04f01800b4040019,0x1c3d1be61b321ab51a0119811872182617cf17ad1756172716eb169f160515bb155814f51468141e13c8133e130212b8127c123311dd1187112410d810650fcb0f310edb0e430de00d530cef0c720bcb0b3e0ae50a8c09d8098f091c086b07c4071d06b906870609055504e5045a042b0393035702a6026a02060195013e00c10000)) else (if page < 25 then (0x1abc1f80e0049817403babc38a09303f81dc0d405a01bf8833c17c0b6057824c12203afd06e027412608cff07e83e41d80dc056eb00e282b813806102e812005dfa0f907903901600af05682a79f83f81f00f203f01e3880fe04c024c0fc020bc02000f207603a0184070019bf45d105602a004bfe0cf05f02c015e0aa048dd204f027013001e00ac7009a03b010007c03a014cbc0ba05b027808203f01bc001fe0fd07a03ac1780adba409e04c0240082021a003701680a402200e006001fc81800be05b828013e09904b6001fc0a004101e00e006002000880380117e03f81e80f206102f00f806f7e04001fc0f407902780f806ff00e005c0280132093ba409e04e0260120021ba409e04e02600c2021c004001fc0ec06e02f010407c0300107703041600af055027c11d7804001e40ec06502280e38810107f03c81e00e003e80825808103881a405a02a0065001d80c004001d00c804401c00baaa0fc06001f00810007103701a00a003801800a404c0248e013407602000e80680330007f03c81d00dc06802f00f806fc507883b81ca0c005802478183c00e1fa0f107703a01a00b08003f81e80f207402f016007c037e2813400b7481fe0cf057824c09e01100780138181c80d40660324400a004d01800b404001100772035019e0cc06282c01520a004882381099702740ba03980f807802acba1c5096840019e0c105f02bc13807d038813c06002d01480472e871423c0d4049824007c03b010007c033780b803e01d808003e01d00c803b8a0b604e026012609002f00f807601f0087f027013009303f017807603700f80338a0e106682bc152093048c60092037010007c032014c680af054824c0fe03f00fff83c41dc0e106783141600a9049e5d0e283f81e00c0049817808203e018008357974038a0ee06002c015209c049815008203e01c007c009c20c80548264126091e2824c09d1c030813407802d0100074033c80cf066032418a0b005782b0152093048f142820b603c815c08203e01d80dc033fc0eb06082f812603ac680ff06782d812604101fc001fa0f407582b012603a,0x181917cd1767170416c8167f161915b6156a152014bc147d142713db1384132b12d41288122611c3113910d5107110280fdc0f900f130ebd0e660e020dab0d3c0cfd0c800c290bb90b620b3d0af40a840a6109ee09af094b08c10868079a070d069e06130596053f04e8048f041f039202d1028802650201017700f900b000570000) else (0x1fc0f90678320140093020fe027012604101eff03f01c80e0060027013009304001c40c004101f0083f81e00e00498204083fc0f907803801800bd0500274126041c806282f01700a004e824e800fe078030016c09c04982000e00410107f03e419e0a0049810407ffc0f9067824c082021f90648280132093f9070833c126041fe078030013009302080f806002000c70833c16e0af04f824ff41f20f0072024c1200410188046fc83fc19e093027804401e004f005f824c120041018ff02d812604101f807f8419e0be057827c127fc0e1067824c08203f01df141fa0f905f02dc12603acba5d00e2847813809301f008003fc08d8611e06d03580bc04f01f008003e01d00c803afc03f41f209303881040639742e009303e81c4082030cba1c508f026012603e01d80dc04001f00ec001fe0fd07a02b012603af9078833c126041fe07883b81ca0d0066024c12204101feaf32e87142c009304001fc0fa06102f0083819abc28209304001fc0fa064030817809e04501f0083a0030012608003f81840bc04101f00c0041c507f038012605fe006002d813c093030010407c03c0180083f01c00bb04f024c082021a003fc1c00cf04982000820300108046bf0440114086042014009e03001680a40400110024001fa0f9075838419a0bc8003fc1fa0f907582b71a050425c0b60570240114086042014009e04501f00e00600290106c307f024c0be04f00fdd02bf04401c20b805b824c0a003000e804401d0007c83d01e20c904cff03e41800ae04982400fc04101fcb00d804d01e00c005a02900efe83c41dc0e4070834018a0b0049ff03e019e0c5058024c102041c680fe077033c16c0b005782b412604101fdd0056824c0c2041010dd008083f01f20f0067830015e09f049f4006002000e405e02a010406e01f00e804801c004c680f907382bc126036d841c506a65d0e285f81c809304001fc0fa03ee285041fc0fc07c03c016c09304001c007803bfa05d82a813a093,0x16a9165316171566151d14a0144a13bf1369132012e412a8122b11e21172110c10c3107a10310fdb0f840f110e6a0e110db80d2b0cd40c980c1b0b8e0ada0a4d0a100986093008b2080b07b4076a068f064305a9055f04ef048b041b03b8032b02df025f01b8016c014700d4003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1655 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9768 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x4200000000008100000000010008000000000000000000020000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9769 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9769 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9769 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9769 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9769 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9769 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9769 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9769 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9769 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9769 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9769 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9769 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9769 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9769 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9769 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9769 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9769 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9769 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9769 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9769 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9769 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9769 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9769 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9769 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9769 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 55, refAt (1600+i.val)<9769 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1655) : refAt i<9769 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9769, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1655) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9769, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1655
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7fd829a81ff60c3a07fd851481ff6095607fd817281ff6011607fd804081ff600ee07fd804381ff615e607fd83e381ff60f8207fd827781ff6039607fd84f681ff615aa07fd83ae81ff60a3607fd80ff81ff603e20ad280f7c151403df054100f7c14f403df053900f7c14d403df061d00f7c28a403df0cd900f7c303403df01cf00f7c292403df0cb900f7c339c03df0cdd00f7c32bc03df031700f7c0c5403df031900f7c12ac03df02eb00f7c1ff403df02e500f7c01bc03df008b00f7c020403df008700f7c1f0403df0af300f7c1f1c03df04ef00f7c2b5403df052100f7c07bc192107fd817581ff6084607fd82a281ff60a8207fd829e81ff60a7207fd829a81ff60c3a07fd860681ff60f9e07fd848d81ff6095207fd825281ff6094e07fd83e681ff6145207fd82b281ff6053607fd81bf81ff60f6207fd856d81ff607be07fd831681ff60ad207fd809a81ff6017a07fd820281ff6117207fd83e181ff6078a07be82b4c30340ad304a502b4c321c0ad304a902b4c129c0ad30b4f02b4c21ec0e0103c5860680f1608d603c5823380f160bea03c5824080f16045603c5828b80f16141603c5816d80f160ad203c5818480f1611ae0828814dc0bac05370545014dc15040537053d014dc14e40537061d014dc30340537046b014dc119c053700a9014dc02ac053700a5014dc1f0c053707c1014dc1ff405370999014dc12040537022b014dc1e940537040d014dc0b6c053707c7014dc1f840537083f014dc0fd4053700cd014dc1e0c100501cf80df8073e197201cf866c8073e19ce01cf866e8073e0c3a01cf86578073e062e01cf86068073e062a01cf818c8073e095201cf82528073e094e01cf83e68073e0fea01cf82558073e08ce01cf82348073e138e01cf844a8073e115e01cf81e58073e0a8a01cf854c8073e0a8201cf829e8073e0a7201cf829a8073e053601cf81758073e015201cf80558073e014a01cf80568073e0f8601cf81cb8073e0ffe01cf84cc8073e0f5201cf82408073e0a2e01cf86638073e15aa01cf83c78073e0f4a01cf82068073e039a01cf85698073e15c201cf85d68073e113201cf85418073e0d0e01cf81008073e15e601cf82c48073e122601cf81388073e04da01cf85018073e0b6a01cf80e780f16078a09b5825e81a8205370895014dc151405370541014dc14f405370539014dc14d40537061d014dc303405370a99014dc12a4053704a5014dc129c053707cd014dc1fd4053708af014dc30dc0537060d014dc271c05370c87014dc32c40537029b04dac2d3c136b070104dac0bd4136b087b04dac0d5c136b0bad04dac289c136b0cd30192421ee0242087b8092821ee0ac6087b8401821ee021a056c814dc18340537061d014dc3034053704a9014dc1294053704a7014dc1f3405370895014dc1f3c053707f5014dc22bc053707eb014dc04d40537019b014dc1bac053706ed014dc0c3405370309014dc0a6c10f70ce1043dc26cc1415029b844a80a6e0a8a029b82a080a6e0a7a029b829c80a6e0a6a029b85b880a6e175a029b805f80a6e0832029b821080a6e17a2029b81c580a6e13da029b84c682a7a037f0cb900dfc3364037f0ce700dfc3374037f061d00dfc32bc037f031700dfc3034037f031500dfc0c64037f04a900dfc1294037f04a700dfc1f34037f07f500dfc321c037f046b00dfc11a4037f0cdf00dfc33b4037f0cdb00dfc26d4037f029b00dfc3394037f050b00dfc0bd4037f01bf043dc183410f70895043dc30dc10f708af043dc0f2c10f707cf043dc2a6410f70b4f043dc1fac10f70cb1043dc21ec138b019b04e2c1064138b042104e2c1bac138b099904e2c0e2c138b030d04e2c08bc138b07510667406fe053601bf830e806fe062e01bf8606806fe062a01bf818c806fe197201bf866c806fe19ca01bf8285806fe05ea01bf8300806fe19da01bf827d806fe09a601bf866f806fe19ce01bf866e806fe195e01bf8524806fe138a01bf80df81cba138b061d04e2c3034138b0a4904e2c32bc138b04db04e2c1eac138b0ae704e2c1514138b054104e2c14f4138b053904e2c3304138b090904e2c22241711029b867680a6e19b6029b830e80a6e09f6029b826980a6e19be029b865c80a6e19b2029b867380a6e19ba029b865780a6e062e029b860680a6e062a029b818c80a6e09b6029b814d82716079609c583d58271615ce09c585248271619d209c582a2827160a8209c5829e827160a7209c5866082716121209c5844482e2205370cb9014dc337405370cdf014dc33b405370cdb014dc26d40537061d014dc134c05370cd9014dc339c05370caf014dc0c5c05370c0d014dc0c5405370319014dc2f6c0537029b04e2c0d5c138b03c504e2c108c138b0125043d40a6e0c3a029b860680a6e1972029b85ed80a6e19ba029b866f80a6e19da029b866d80a6e136a029b826980a6e19b2029b867380a6e195e029b818b80a6e062a029b818c80a6e037e029b860980a6e09d2029b839780a6e1622029b829e80a6e026a029b80aa80a6e0a72029b838080a6e1272029b829a80a6e021e029b848d80a6e15c6029b848380a6e0242029b844b81f22037f0ced00dfc0b94037f008b00dfc0204037f007700dfc021c037f04ef00dfc122c037f029b00dfc2714037f053500dfc1f1c037f0af300dfc06fc137109c5867682716053609c582458271605ca09c5830e82716181a09c5865c8271617b609c5866e8271619be09c5866d82716136a09c582078271609f609c582698271605da09c5866c82716195e09c5818b82716062a09c5818c827160c6e09c582a3827160a8609c5829f827160a7209c582ba827160a7a09c584e082716100a09c584c682716137209c5848a82716037e032884dac1874136b04fb04dac134c136b031704dac3034136b031504dac0c64136b063704dac151c136b054304dac14fc136b04a504dac2bac136b033d04dac335c136b09b504e2c14d4138b02e504e2c01dc138b008704e2c15d4138b04ef04e2c072c1389) (ReplayFast.packedGroup 3 0x8b98179822e615e608b9832982baa113304ab044cc2cfc11330553044cc20241133062d044cc303411330a49044cc1f0c113307c1044cc331c1133078f044cc191411330c7f044cc13bc1133092b044cc055c09a108298404820a60c5a082983d8820a60c3a0829818a820a6111208298274820a61212082980aa820a61272061880f7c336403df061d00f7c303403df01cf00f7c292403df0cb900f7c339c03df0cdd00f7c32bc03df031700f7c0c5403df031900f7c151403df07cf00f7c150403df091b00f7c14f403df053900f7c14d403df0ae300f7c07bc105307fd0414c13a4105301350414c0554105309070414c1c04105306df0414c039c100507fd82a281ff60a8207fd829e81ff60a72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x553044cc292411330ce7044cc32bc11330637044cc20a4113302eb044cc02a4113300ab044cc029411330899046bc14f411af0b23046bc22e411af0a3f046bc32fc11af0b7f046bc13bc11af0645046bc263411af0cc701c0422e6084608b9830e822e6181a08b9831b822e602aa08b980ab822e6017a08b98583822e6132608b98173822e6081e) (ReplayFast.packedGroup 1 0x1133061d044cc303411330809044cc18b4113307b1044cc052c113304ab044cc2cfc1133))))
def a0 : List (Nat × Nat) := [(223,0x1fc0f90678280126041), (231,0x1fc0f9067824c0e0041), (247,0x35703f81f20cf04e024c0c2041), (333,0x6ae07c830012608003f81c40dc04101f80f0060020), (482,0x72c38b87141f20be05b824c1000710370184092030), (692,0x1c08d5c1c50b0024c10006102f014004001d), (1022,0xd5c0cf04981c4082031), (1044,0x6af07f03c018009304001c40bc05002080f8060020), (1085,0xe046c335707141b40d603081740b201d), (1100,0xd5e5d007f03e41e00e0060024c0e206102080c004001d), (1116,0x65d2e805c418009304001840bc05002080c004001d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3030115c05540457022b014dc0eec05370803014dc134c05370841014dc1a2c05370c7701c4408ae0952022b8252808ae094e022b83e6808ae0ade022b8255808ae079a022b82a9808ae0c3a022b8606808ae0f56022b83e7808ae0b42022b8524808ae133a022b85a5808ae0e5a04ee80dfc1eac037f054500dfc1504037f053d00dfc14e4037f053500dfc12a4037f04a500dfc129c037f07cd00dfc15bc037f04ab00dfc0f34037f055300dfc0f2c037f061d00dfc3034037f07cf00dfc1684037f0a4900dfc2ea4037f0bad00dfc0f44037f0ceb00dfc220c037f00c100dfc0514037f015500dfc2444100500d7866c8035e197200d7830e8035e062e00d786068035e062a00d7818c8035e09b600d7866e8035e19ce00d780e78035e01ae01bf83d5806fe15ce01bf82a2806fe0ffa01bf80a5806fe0a8201bf829e806fe0a7201bf829a806fe03de01bf814d806fe037e022b85d6833aa03df061d00f7c1eac03df07cf00f7c136c03df0ae700f7c267403df0c0d00f7c292403df0caf00f7c222403df09090529406fe0c3a01bf8175806fe015201bf8052806fe198e03a2806bc336401af061d006bc303401af01cf006bc292401af01bf006bc32e401af0ce7006bc337401af0caf006bc0c5c01af0315006bc0c6401af01ef006bc08ac01af0087006bc1ff401af04ef006bc202401af048b006bc18b401af09e1006bc1ec401af00d701efc223c07bf00a901efc268c07bf078f04db4035e010e00d782778035e091600d784f08035e0c3a00d7806b80f7e0bea03df842e80f7e05d203df820c82e7a01af00d701efc187407bf0c0d01efc052c07bf008701efc13bc07bf048b01efc278407bf080901efc18b407bf031501efc1d7407bf040501efc0f7c07f3070101fcc24dc07f304d101fcc10ec07f3089701fcc10cc07f3043501fcc268407f303f90442410ee0c3a043b831b810ee023a043b808f810ee100a043b8322810ee0a7a043b829c8330207bf013501efc066c07bf058d01efc1bac07bf02e901efc106407bf030d050b4035e0c3a00d786068035e029600d780438035e09de00d782458035e13c200d7818b8035e062a00d7806b80f7e07be043b821d81ece033607b383b781ece0dd607b3818481ece061a07b3850581ece0eba07b382c681ece05d207b3820c8285a0ebb063703aec151c0ebb054303aec14fc0ebb057703aec26dc0ebb053505d7410ee0c3a043b818b810ee062a043b806b810ee1012043b8316810ee09a2043b84a0810ee05ea043b8322810ee144e043b84c6826ea07bf013501efc065c07bf070101efc134407bf06eb01efc043407bf043b044b408ae0c3a022b8606808ae062a022b811580f7e09d203df841480f7e026a03df80aa80f7e0f9e03df838080f7e123603df848380f7e0dbe03df80738200a0457061d0115c3034045703150115c0bac0457022b01efc0dfc07bf07b101efc0f7c0ebb062d03aec20240ebb054503aec252c0ebb07cf03aec15040ebb091b03aec14f40ebb053903aec14d40ebb0baf03aec2b6c0ebb0b7103aec2eb40ebb0af303aec32640ebb053303aec12840ebb0a8b03aec1d740f670a7903d9c2cbc0f6707c703d9c10840f67083f03d9c2e941005075d825481d76094a075d825381d760f9a075d830e81d760f9e075d851481d760aca075d818a81d76198e075d81e281d760832075d840181d76120e00bc8115c0bac045706370115c151c045705430115c14fc0457061d0115c30340457014b0115c02a4045700a50115c02b4045709990115c1ea4045704930115c075c045701d50115c2e7c045705f10115c1ecc045703350115c247c045705770115c1f0c045707ed0115c2cbc0457053d0115c20140457083f03e3407be19b201ef830e807be181a01ef80e7807be149201ef865c807be19ce01ef866e807be195e01ef818b807be062a01ef818c807be0c6e01ef82a3807be0a8601ef829f807be0a7601ef8255807be08d601ef8233807be03de022b8404808ae167e022b8316808ae0aa6022b83d8808ae0296022b83ae808ae0a6a022b829c808ae0a7a022b8520808ae1646022b844c808ae1052022b8175808ae0152022b8055808ae014a022b82bb808ae0aea022b84cc808ae0902022b81158235e0a2e08d785118235e0f4a08d7816d8235e122e08d782778235e18d608d7809c8235e081a0c3e844cc187411330637044cc14d411330539044cc14f411330a41044cc20241133062d044cc151c11330543044cc14fc1133053b044cc303411330315044cc020411330077044cc021c11330573044cc15d4113304ef044cc2634113309ed044cc288c11330ceb044cc1914113300a9044cc32cc0b19075d80e781d760c3a075d860681d7603de075d840481d760c5a075d83d881d760296075d866c81d761492075d865c81d7619ce075d866e81d76195e075d818b81d76062a075d818c81d7615c6075d821181d761132075d804581d760102075d803b81d76010e075d857981d7609de075d824581d7613c2075d844781d7610ba075d83ae8235e0a7a08d7829c8235e0f8608d786608235e0b1a08d7863f8235e026a04d083aec108c0ebb061d03aec0c5c0ebb0c0d03aec0c540ebb031903aec18dc0ebb0b2303aec25840ebb039303aec10140ebb058d03aec26840ebb013503aec057c0ebb04d103aec0484112d0393825580e4e0726075d81c081d7615aa075d80e581d760eba08d782908235e03fe08d780f882b4a10bb0087042ec13bc10bb048b042ec278410bb061d042ec303410bb014b042ec17d410bb0a0b042ec0c2410bb085d046bc268411af02f3046bc103c17c1088f80e78223e010e088f82778223e0916088f84f08223e0102088f81728223e1972088f830e8223e181a088f80548223e014a088f80568223e1332088f83d48223e0392088f84478235e04ee08d7846b824ae0f1e092b85cf824ae092209a6846bc029411af0999046bc02a411af0637046bc151c11af0543046bc14fc11af091f046bc203c0701) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd82a0800360a7a000d860180036037e000d840180036094a000d8254800360776000d8269800360d16000d80a4800360986000d8157800360e66000d84cc8003606aa000d8253800360f9a000d82b7800360956000d81e6800360aa6000d83e7800360b42000d84ce8003615ae000d85248003608c2000d80aa800360dc6000d817f80036001a022b8651808ae131a022b824f808ae15a6022b834a808ae0546022b85c2808ae04ba022b8352808ae061a022b8308808ae0e7e022b8392808ae09da036c8006c12a4001b04a50006c129c001b07cd0006c3364001b056f0006c12ac001b03cd0006c154c001b0cb90006c0f2c001b061d0006c3034001b07ab0006c1f3c001b05a10006c1ff4001b0a490006c0554001b00d70006c0c5c001b03150006c0c64001b0bef0006c0e8c001b04050006c1514001b05410006c14f4001b0c030006c06fc001b08030006c0eec001b04d30006c1a2c001b01490006c1b8c001b00cf0006c130c001b02af0006c1ccc001b022b0006c0d54001b04230006c14e4001b05350006c0e24001b000d014dc325c05370c45014dc13bc0537094d014dc2f1c053704ed0656405260606014980a480a6e18ee03888115c0d54045704230115c2fbc045703a30115c1014045701bf0115c12a4045704a50115c129c045707cd0115c15bc045704ab0115c0f34045705530115c0f2c0457061d0115c3034045707ab0115c1f3c045705a10115c2924045708830115c03040457) (ReplayFast.packedGroup 1 0x3619b2000d806b800361972000d81e5800360c3a000d818b80036181a000d818a800360632000d83d5800360ffa000d85f7800360746000d8202800360a8a))))
def a1 : List (Nat × Nat) := [(6,0xa083e419e09c0498180090041), (107,0xfe07c833c126041), (223,0x3f01f20f0070030012606002080f8070030), (247,0x3f81e00e0060024c0e206002080f8060020), (457,0x1c80cf05f02d815209304880d805c02c), (942,0x1e00c005b0274126071030810406c031)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c382d08070e147e01c3865f8070e16fe01c382778070e0c8a01c384c68070e17aa01c3805180e02029300d700a4c2fbc0293029500a4c003402930cd900a4c32e40293061d00a4c0c5c02930c0d00a4c0c540293031900a4c18dc0293054700a4c150c0293014900e1c070c054702eb0151c300c0547053d0151c1504054705450151c2254054701b90151c0a6c054700bd0151c0b5c054700490151c261c054703650151c29bc05470c630151c2f541955029b817580a6e17de029b831b80a6e0a8e029b82a180a6e0a7e029b829d80a6e00de029b83ae80a6e0102029b805180a6e1332029b85ea80a6e0926029b85d680a6e0a6a029b82b980a6e165e057480e1c0524038700d700e1c2fbc0387029500e1c003403870cb900e1c18740387031700e1c30340387031500e1c0c640387063700e1c151c0387054300e1c14fc0387053b00e1c14dc0387046700e1c11940387005900e1c0234038700bf00e1c0b5c0387004900e1c015c0387005500e1c2f7c038704ef00e1c122c038709e100e1c261c038708a700e1c131c1155008d80068023601ae008d866c802361972008d830e802361752008d80468070e036a01c385b38070e138e01c380df8070e0386029b84e082a0a03870cb900e1c0034038701b500e1c06fc038700d700e1c336403870ba900e1c2d9c0387061d00e1c0234038705df00e1c271c038704c300e1c0c4c0387031700e1c12ac0387098d00e1c328c038704ef00e1c2b4c038709d900e1c2e14038701c3014dc26c40537026505584016601820059802c8030a052b0637014ac151c052b0543014ac14fc052b0405014ac2dc4052b0577029a40526001a0149806b8052619b20149865c805260c3a0149818b80526181a0149818a8052606320149831b805260a8e014982a1805260a7e0149829d805260a6e014982328052608d201498174805260832014984cc8052602920295811580a5604660295827480a5605ae0295865480a560092029584cf80a560d7a0295826180a56055e029585ea80a561976029580e180a56048a08aa8119c1094046704190119c0ba404670bef0119c0bac04670c030119c2cf40467053d0119c15140a81022b8212808ae0832022b8174808ae037e022b84f6808ae17aa0a0c80dfc269c037f09bd00dfc27c4037f098d0277405260832014984cc8052605d2014980068052601ae014985f78052606220149866c8052619720149825480526094a01498253805260f9a014983fa805260c3a0149860680526062e014982558052608c20149822f805260626014985d4805261336014980dc805260986014985b38052617aa0149865d80526054e0149856b8052607aa014982af80526094601498121805261946014984c680526163601498569805260e7e0149813980526055a0149814a81a92001b00d70006c2fbc001b03110006c3364001b0cb90006c1874001b03170006c3034001b03150006c0c64001b04a90006c1294001b04a70006c1f34001b04ab0006c1184001b045f0006c0f2c001b07ab0006c15bc001b099d0006c0e8c001b05450006c1ff4001b07e30006c2b5c001b04050006c1504001b053d0006c300c001b01bf0006c130c001b02af0006c003402930b6700a4c128c0293022b00a4c0524046705af0119c1064046709990119c2f5404670cbb0119c08cc05370243014dc328c0537098d014dc2c6c05370ad3014dc1cfc05370273014dc0ab4053702950352405260456014980068052601ae0149830e80526062e0149860680526062a0149818c8052619720149866c805260796014983d5805260ffa014985f780526074601498202805260a8a014982a0805260a7a0149860180526037e014981578052609860149825480526094a01498253805260f9a014982b7805260956014981e6805260aa6014983e7805260b4201498068805260292029b820c80a6e1332029b85ea80a6e1976029b811980a6e1902029b812180a6e131a029b816f80a6e072a029b82e2813ba0457045f0115c12940457061d0115c0c5c04570cd90115c267404570c0d0115c0c54045703190115c32e4045703cb0115c1eac045707fd0115c035c04570bef0115c0e8c045704050115c1514045705410115c14f404570c030115c06fc0457000d0115c2d9c045704a30115c14e4045705350115c0b5c04570cdb0115c2bac045700430115c014c0457036d0115c2df406450149806880526001a0149830e80526062e0149860680526062a0149818c8052619720149866c805260796014983d5805260ffa0149806b8052617de014981d180526080a014982a2805260a820149829e805261806014980df8052606f60149829c805260a6a0149856d805260a660149825480526094a01498253805260f9a014982b7805260956014981e6805260aa6014983e7805260b42014984a5805261492014982318052608c2014981678052608be014986568052609da014985be80526072a0149865080526148e014984468052609de014984c680e22001b061d0006c0c5c001b0c0d0006c0c54001b03190006c32e4001b0cd90006c0f2c001b07ab0006c1ff4001b00d70006c2fbc001b03a30006c1014001b05450006c1504001b053d0006c300c001b01bf0006c0dec001b05390006c14d4001b0adb0006c14cc001b04a90006c1294001b04a70006c1f34001b056f0006c12ac001b03cd0006c154c001b07cf0006c1684001b094b0006c2674001b045f0006c0d54001b04230006c0034029302ed00a4c128c0293074700a4c2664029301490115c2a6c04570cad0115c0344045704ed0115c0e5404570a47049f4052601ae0149866c8052605ae0149854280526009a014985bb82cb2001b0cd90006c0d54001b04230006c1eac001b05450006c1504001b053d0006c14e4001b05350006c035c001b0bef0006c300c001b03a30006c1014001b0cb90006c0f2c001b061d0006c0c5c001b0c0d0006c0c54001b03190006c0eec001b000d00a4c16bc029302d700a4c336c1601) (ReplayFast.packedGroup 3 0x2a3829980a8e08ae02a3822c80a8e184e02a383cd80a8e0f5e02a381f68156201ff0b51007fc2eac01ff00ff048340a6e0c3a029b818a80a6e1272029b860680a6e0bce029b82d080a6e09de029b842080a6e131a07c6804dc0fdc013704ab004dc202401370b3f004dc154c013705a1004dc1b7c013706dd004dc0c0c01370697004dc0c340137009b014dc1144053705a3014dc11340537044f05384070e029201c380aa8070e001a01c3806b8070e17de01c3865c8070e0c3a01c3818b8070e181a01c3818a8070e063201c3831b8070e095601c381758070e180601c3829e8070e0a8201c385208070e164601c382a28070e101201c3859f8070e112a01c383168070e0aa601c380dc8070e0536))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2a3815780a8e098602a380e180a8e01aa02a3806980a8e17de02a3814a80a8e062e02a3818c80a8e094a02a3864380a8e095602a3823180a8e08c202a3822f80a8e07ee02a3804d80a8e0a8a02a384a580a8e0f9202a382a080a8e0a7a02a3829c80a8e0a6a02a385d780a8e15e602a3802b80a8e01fe02a3844880a8e053602a3856d80a8e0aa6) (ReplayFast.packedGroup 1 0xa8e001a02a380dc80a8e0c3a02a3860680a8e197202a385ed80a8e062a02a380a480a8e02aa02a3849c80a8e083202a382f580a8e094202a3806b80a8e16ce))))
def a2 : List (Nat × Nat) := [(6,0xf9067824c0c0041), (44,0xa003000c204101f00f0070030), (70,0x3e419e09d0498204082031), (77,0xd5e17009d04d82000fd07a02f01740b604982000e2064028013c07c03c01d80e006e030), (127,0x1c08d86141067824c100071030814009e04d02280c0040011), (164,0x2800f90678274126041), (223,0x3e41e00ae04981f0082031), (225,0x1f20cf04e824c08203f), (277,0x3fc1f20f0049810407a031), (281,0x1fe0cf049810407e03d), (330,0xb604e824c082039), (333,0x75638197e02e00fd07c83c018009304001c40a004d02080f8070030), (337,0x1fa0f9067827412607102080ec06e030)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d80068027617b6009d806b8027617de009d866c80276062e009d818a802760632009d825480276094a009d8253802760f9a009d864380276138e009d830680276112a009d861b802760f2a009d81d28027606ae009d82a2802761296009d83e78027616a2009d829980276080a009d82118027600a2009d82a0802760aca009d829e802761806009d80a48027600b2009d85d4802760196009d8068802760536009d81cb8027609da009d81b78027617ca009d84cc8027604860bd48040c02340103061d0040c303401030cb90040c003401030bdb0040c035c01030bef0040c3364010303170040c0c54010303190040c129401030c870040c12ac010302e50040c08ac01030081004ec271c013b0895004ec30dc013b0795004ec0e94013b0357004ec2b5c013b0545004ec252c013b0b51004ec14cc013b0405004ec0144013b0541004ec14f4013b0c03004ec0524013b0313004ec2ea4013b01b5004ec06fc013b04ed004ec27b4013b036f004ec2f54013b05eb004ec0fdc013b0be5004ec009c013b00a1004ec0264013b009d00e1c0c34038702df00e1c19840387027902da4052600a20149830e80526181a0149825280526190e014985a8805260ad20149809a802fa01030cb90040c035c0103022b0040c02340103061d0040c30340103000d0040c2f6c01030bef0040c3364010303170040c0c54010303190040c06e4010307fd0040c021c010304ef0040c122c010309e10040c072401030a850040c020402930be300a4c14f40293053900a4c300c029307c300a4c14d402930cc100a4c101402930ae300a4c16bc02930c7f00a4c04d409a1008180438020609de008182458020613c2008180e48020601020149803b805260ffa0149865c8052601ae0149811580526011a0149830e80526181a014980068052617b6014985f78052619b20149818b80526062a0149818c805260c6e014982a3805260a86014982358052608d20149859180526029201c381228070e080a01c380e180a5601460295805380a5618c6029581b180a56150e0295824880a5603fa023080e4c035c03930cb900e4c119c0393046900e4c13b40393070d00e4c0724134501c385428070a048b00870122c13bc048b048b0122c2784048b00810122c01dc048b00d70122c2fbc048b0cb90122c0e4c136d01c380dc8070e062201c3809a816ba029304ab00a4c035c0293063700a4c187402930b2300a4c2b5c0293096100a4c284c0293008700a4c13bc0293048b00a4c27840293008100a4c1ff4029302e500a4c023402930bef00a4c32e40293031700a4c30340293031500a4c0c640293054700a4c150c0293053f00a4c14ec0293030f00a4c33040293098d00a4c2f54029301bf00a4c15dc0293057300a4c13b40293040500a4c028c02930c110572402360c3a008d8606802361972008d80068023617b6008d806b8023617de008d818b80236062a008d818c802360c6e008d82a3802360a86008d829f80236052a008d80a480236026a008d80e180236048a008d804680a8e054602ad83fe80ab600ee02ad804380ab6010202ad827780ab6055a0395829c80e560aea0395829e80e5609da0395859180e560622039585b380e56131a09c08188c187406230c0d0188c2f8c062306370188c2584062308090188c1f8c062305490188c2efc062309150188c2504100902ad829a80ab619820bac8151c0914054701c30151c0524054700cb0151c0034054700d70151c32e40547061d0151c0c5c05470c0d0151c0c54054703190151c129405470c870151c225405470c370151c1e54054705450151c252c05470b510151c14cc054705410151c14f4054705390151c14d405470bad0151c0c3c054701bf0151c13b4054709ed0151c0dbc05470bd50151c0a8c17c9024580e1809160292024580aa8091601a20245806580916001a0245806b8091617de0245865c809160c3a0245818b80916181a0245818a8091606320245825480916094a02458253809160f9a024586438091606220245815680916072a0245829e809160f860245812280f56138e03d5830680f56112a03d5861b80f560f2a03d584a580f560f9e03d585a880f560a6603d582b280f56053603d581cb80f5609da03d5812180f5606de03d584cc80f5600920be4814dc165c16c1024581ca809160a7a0245829c809160a6a0245830e80916062e0245860680916062a0245818c809161972024580a48091602aa0245818880916055a0245806b80916055e02458261809160386024580068091617b6024580dc809160536024584cc809161976024583db80916048a03d5864780f5605ea03d585f181cba072b00d701cac1874072b031701cac3034072b031501cac0c64072b0cb901cac0524072b015501cac0c44072b0b6701cac0abc072b04c301cac0034072b063701cac12ac072b054101cac2904072b054501cac1584072b080901cac2cfc072b089501cac154c072b01b901cac0a6c072b05e701cac32ec072b098d027740c46175a0311829a80c460a720311829e80c460a82031182a280c4610120311844a80c460c5a0311865f81912055b01c30156c0524055b00d10156c032c055b000d0156c035c055b0bef0156c32e4055b061d0156c3034055b04a90156c1294055b04a70156c1f34055b0c870156c2f54055b029b0156c271c055b060d0156c2254055b0c370156c1e54055b03a50156c1514055b094b0156c1f3c055b0b510156c14cc055b05410156c1594055b053d0156c14e4055b05350156c0a8c055b0be50156c2b94055b04ed0156c0e5c055b059705b040a8e05ae02a3802480a8e130e0ae4814dc035c05370b67014dc070c05370149014dc055405370bef014dc0a540537061d014dc303405370cb9014dc003405370bdb014dc0c5c05370315014dc0c6405370637014dc151c05370543014dc14fc053704ab014dc06e4053702a3014dc1f0c053703a7014dc15dc053703a1014dc14f405370553014dc15040537029b0156c20240a89) (ReplayFast.packedGroup 3 0x6582a2801961296006582a0801960a7a0065829c801960f860065829a8019615c6006582118019612b2006580a48019601a20065809a8019611220065856d801960a66006580da8019601f6006585f18019601fa00658276801960f820065836d8019613120065802e80196124a006582ac80196131a00658032832ea036b000d00dac0234036b054500dac1504036b053d00dac14e4036b053500dac2b8c036b005100dac0274036b01b900dac0204036b061d00dac3034036b0cb900dac2f6c036b00d700dac0c2c036b031700dac0c54036b031900dac1c04036b072700dac200c036b0bb300dac039c036b0ae500dac20e4036b04ed03e0402760102009d8046802760c3a009d8606802761972))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x995004dc24e40137072f004dc1c04013705a1004dc0bd4013702f3004dc1b7c01370733004dc0bfc01370999004dc026c0387047103354019601ae006581578019609860065800680196013a006580dc80196010200658046801960c3a00658606801961972006585ed8019617de0065818b80196062a0065818c8019608c6006582308019608be) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbef004dc187401370c0d004dc0c5401370539004dc1f0c01370535004dc2b8c01370423004dc014401370959004dc2c44013700d3004dc035401370135004dc05540137) (ReplayFast.packedGroup 0 0x4dc12ac01370b3f004dc154c01370809004dc0abc013704c3004dc06e40137))))))
def a3 : List (Nat × Nat) := [(50,0x35703f41f20cf049810407c038), (64,0xf9067824c082031), (70,0xf90678274126041), (77,0x1abcc680ff07e83e418009c04981c40c205002080f8070030), (78,0xf9067824c0e0041), (164,0x3811ab818009304001840a004101f00f007001d), (218,0x35705801f20cf049817808203e), (333,0x3a01c5cafc12e049819009e03e01b80c005e004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7829e8039e0a7200e7829a8039e15b600e782998039e0c3a00e784a58039e181a00e785458039e077a00e780838039e13d600e7813e8039e00ca00e7818b8039e062a00e7818c8039e011a00e7862c8039e062600e781ed8039e0526050e806bc11a401af02e9006bc108c01af0b0301ad4027605ae009d85f482f1a008f000d0023c0df4008f05550023c1f8c008f08090023c1514008f05410023c14f4008f05390023c14d4008f0adb0023c14cc008f061d0023c252c008f0c0d0023c1e4c008f0c0f0023c0c9c008f0a8b0023c0ef4008f01070023c27ac008f04890023c13dc008f02c90023c0194008f03170023c0c54008f03190023c12a4008f04a50023c129c008f07cd0023c1fd4008f04ab0023c0f64008f04250023c0274008f0ac90023c1d9c008f07fd0023c0234008f02d70023c2f1c008f0047006bc181401af0749006bc0dcc01af0999006bc1f1c01af07e9006bc2d0c01af0acd01cc40276001a009d81ec80276084a009d81be802760aaa009d83f1802761012009d82a2802760a82009d829e802760a72009d829a8027615b6009d8299802760c3a009d84a580276181a009d83c980276181e009d8193802761516009d84f5802761452009d852d8027607ae009d830480276062e009d818a802760632009d825280276190e009d81678027609c2009d806b80276013a00e781728039e139e00e784f98039e0c1e00e7860a8039e0e9200e786658039e12c600e781ad8039e06e600e7864f8322a01af027d006bc003401af061d006bc0c5c01af0313006bc13d401af05cd006bc0a4c01af0269028740276001a009d81be802760aaa009d83f1802761012009d82a2802760a82009d829e802760a72009d829a8027615b6009d8299802760c3a009d84a580276181a009d83c980276181e009d8193802761516009d81de80276020e009d84f5802760912009d827b802760592009d803280276062e009d818a802760632009d82328027608d2009d80468027605ae009d85e380276008e009d830280276051e009d81b9802761332009d845f802760d8a009d8664802760b4a009d816580276018a0a548046c1b64011b00c5005e40196001a0065830e80196062e0065860680196062a0065818c8019609520065825280196094e006583e6801960fea006582558019608be0065817380196080a0065820780196081a006582088019614fe006581a08019609de006582aa8019606fa006585f7801960fc6006584ba801961012006581758019613c2006582a280196129600658514801960a820065829e801960a720065829a8019616e2006585718019615b6006585e3801960a6600658032802361592008d8270802360b8e008d8046802760f26009d8607802760102009d81de80276064e009d827a80276020e009d85458027609d2009d806283272011b040d0046c13bc011b000d0046c1044011b05550046c1f8c011b08090046c1514011b05410046c14f4011b05390046c14d4011b0b710046c2f1c011b02e70046c1014011b0a7f0046c2fbc011b09750046c2784011b02eb0046c12a4011b04a50046c129c011b07cd0046c1fd4011b04ab0046c31c4011b06090046c1874011b03170046c3034011b03150046c0c64011b03cf0046c13c4011b0caf0658402060aaa008183f18020610120081851480206062e008183c980206192a008184f58020603f607628032c003400cb04110032c0df400cb05550032c1f8c00cb08090032c151400cb05410032c14f400cb05390032c14d400cb0adb0032c14cc00cb040d0032c13bc00cb0b710032c2f1c00cb0ae30032c187400cb094b0032c0b9c00cb04050032c29fc00cb0bef0032c25d400cb09e10032c0bac00cb04a90032c129400cb04a70032c1f3400cb07f50032c12ac00cb0c710032c182400cb040f0032c0d0400cb03170032c303400cb03150032c0c6400cb01af0032c13a400cb00c50032c0194010303cf0040c1e4c01030c0f0040c0ef4010303270040c042401030a8b064e401960c3a0065860680196094a006586438019616a20cb08006c1874001b03170006c3034001b03150006c0c64001b06370006c151c001b05430006c14fc001b04ab0006c32e4001b00d70006c2fbc001b000d0032c2f6c00cb008d0032c020400cb009d0032c06e400cb022b0032c019401cf04050073c103401cf034d0073c224c01cf07c30073c0e9c01cf05770073c13bc01cf053d0073c154c01cf05350073c150401cf0b230073c258401cf05450073c202401cf09950073c168401cf08b90073c2dfc01cf009b0073c26340f8d0065811580196001a0065804e8019603720065804080196011a0065830e80196181a0065865c8019617b60065806b8019617de0065866c80196062e0065818a801960632006580328039e19d600e7805e8039e026a00e780aa8039e125e00e7804d8039e0a7a00e7829c8039e180600e7829a8039e15c600e780e48039e036a00e780a48039e01f600e783168039e0dbe00e783228039e107a00e784358039e01ce080280e4c187403930c0d00e4c265403930c7f03974026e0a82009b865f8026e0a8a009b83228026e0c5a08088032c035c00cb0bef0032c18dc00cb05470032c150c00cb053f0032c0194013702eb004dc2f54013709f5004dc13b414dd0065811580196001a0065804e8019603720065804080196011a0065830e80196181a0065865c8019617b60065806b80196062e0065818a801960632006582558019600ca009b85888026e09d2009b84048026e167e009b804d80726132a01c980aa807260aa601c9829e80726127201c980e4809160b4201c28115c02340457000d0115c035c04570cd90115c0b5c04570a850115c015c04570b77059640726181a01c9831b80726148201c982d080726164601c984c08072616fe01c9827780726131a034880e1c06e40387061d00e1c30340387031500e1c18dc0387005100e1c25640387090700e1c04d40387015500e1c201403870b0700e1c039c0dbd) (ReplayFast.packedGroup 4 0x5c70040c138401030c950040c0f64010304250040c182401030c0d0040c1f3c01030c150040c31c4010307eb0040c2edc010303130040c011c010303410040c0df4010305450040c15040103053d0040c14e4010305350040c2b6c010305330040c252c010300650040c0c54010303190040c321c01030081004ec0e64013b060f004ec01bc013b0a47004ec138c013b064f004ec032c013b0197004ec0dcc013b0869004ec1fe4013b056302b640206001a0081830e80206062e00818172802060aaa008183f1802061012008185148020608be008182528020609560081825480206094e008183e6802060fea008183fe802061592008182e38020609c20081864a8020607b200818212802060c1200818606802060f9e0081860a8020618e2008183f580206176e00818189802060a8a008182a0802060a7a0081852d8020606fa0081818a8020606320081864380206059e008184f6802061996008184b18020606e6008182c680206193e008180cb8251a008f000d0023c1554008f07e30023c2024008f05450023c1504008f053d0023c14e4008f05350023c12a4008f04a50023c129c008f07cd0023c1fd4008f061d0023c12ac008f04890023c13dc008f07930023c303c008f02c90023c27ac008f03270023c09f4008f00470040c0a340103009d0040c035c010300e70040c1ff40103060f0040c2b240103029f00404039e001a00e781be8039e0aaa00e783f18039e101200e782a28039e0a82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x61d0040c0c5c010302e50040c1554010307e30040c202401030a290040c117c010304a50040c12ac010304a90040c129c010307cd0040c1fd4010307fd0040c2b240103) (ReplayFast.packedGroup 0 0x40c00340103))))
def a4 : List (Nat × Nat) := [(6,0x7c833c126041), (35,0x38419e0a904c824c0f0041), (50,0x67824c082039), (64,0x70833c15209303c0104062020), (70,0x30010005002080f0070030010004401c008), (77,0x19742e00fc04981c4082030), (107,0x7e83e01c209904981e008203d), (225,0x32e824c0e206e03081780a004101f00e006001d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5382548014e094a005382538014e0f9a005383fa8014e0aaa005383f18014e1012005380388014e0ffa005385648014e062e005385148014e08be005382e38014e05ca005382708014e01020053861a8014e0532005384f58014e0076005381e78014e181a0053818a8014e063200538029803fe0ea609ce8040c01c4010302e50040c1874010303170040c0034010305550040c1f8c010308090040c28a4010304ab0040c12a4010304a50040c129c010307cd0040c1fd4010307fd0040c2b24010304e10040c2edc010303130040c011c01030c0d0040c00ec010303cf0040c2a6401030c870040c2d44010305450040c15040103053d0040c0194010303150040c0c64010303d90040c1adc01030bef0040c300c010309150040c0524010303c70040c200c0103035b0040c1d140103083b0040c273c01030b6f01a0401c6008e00718006801c60aaa007183f1801c610120071830e801c6181a0071801d801c6079e0071854c801c6094a00718643801c616a200718032801c6062e0071818a801c6063200718254801c6094e00718061801c6026a007180388020607b20081827980206122600818268802060e020081840180206023e00818086802060ac6056c8038c011c00e300c30038c04d400e300d10038c003400e305550038c1f8c00e308090038c187400e30c0d0038c00ec00e303cf0038c2a6400e304a50038c321c00e30b510038c0df400e305450038c150400e3053d0038c14e400e305350038c2b6c00e305330038c12a400e304a70038c1f3400e307cf0038c28a400e305650038c252c00e306090038c0c5c00e303150038c0c6400e300710040c0d6c010305690040c141c010305cf0040c299401030bef0040c0864010303a90040c300c0103029b01cc401c6018a007181e7801c606fa007182aa801c60fc600718404801c60a8a007182a0801c60a7a0071829c801c60a6a0071856d801c60a66007184a5801c6181a00718231801c608c20071822f801c600a6007183e3801c600e200818177802060ea600818401802060fce03268038c155400e307e30038c202400e305450038c150400e3053d0038c14e400e303cf0038c014c00e307c70038c031400e30c0d0038c2a6400e30a290038c252c00e303170038c0c5400e304a50038c321c00e3045f0038c27ac00e303c70038c020400e305c7003840206079e008182aa802060fc600818404802060a8a008182a0802060a7a0081829c802060a6a0081825480206094a00818253802060f9a008183fa80206095600818564802060b9e008185d78020601fe03268038c0df400e305550038c1f8c00e308090038c151400e305410038c14f400e305390038c14d400e30adb0038c14cc00e304e10038c0a6400e30c350038c086400e302250038c0e6400e303270038c291c1575005382aa8014e0fc6005384048014e0a8a005382a08014e0a7a0053829c8014e0a6a005385148014e0952005382528014e094e005383e68014e0fea0053818b8014e09560053822f8014e16ca005384f58014e1762005385648014e09c2005382e38014e04460053814c830d2008f000d0023c00ec008f03cf0023c1554008f07e30023c2024008f05450023c1504008f053d0023c14e4008f05350023c1874008f0a290023c0c5c008f0c0d0023c0c54008f03190023c12a4008f04a50023c129c008f07cd0023c1fd4008f04ab0023c117c008f04210023c1094008f04230023c0e34008f03d90023c0d6c008f0b650023c27ac008f0bb10023c2b24008f04e10023c171c008f02230023c0a641869003b8006800ee06fa003b82aa800ee0fc6003b8404800ee0a8a003b82a0800ee0a7a003b829c800ee0a6a003b856d800ee0a66003b830e800ee0f9e003b84a5800ee0c12003b8254800ee094a003b8253800ee0f9a003b83fa800ee181a003b8643800ee0956003b8231800ee08c2003b822f800ee008e003b81a0800ee0102003b8029800ee020e003b8193800ee1516003b854e800ee1322003b8062800ee0076007180388042601860109820c80426084201098212804260846010984cc80426071a010981ec8042606b6010982728042606e6010985f9804261186010981d48042617de010983d28042618e201098425804260732010983f5804260e52010983738042610c60109800b8042607da05588061c0034018705550061c1f8c018708090061c1514018705410061c14f4018700650061c1874018703170061c3034018703150061c0c64018700c30084c1f84021303db0084c2fbc1805010780068041e008e010781a08041e00a6010780408041e05f2010781be8041e0aaa010783f18041e1012010782a28041e0a820107829e8041e0a720107829a8041e15b6010782998041e0c3a010783e78041e1296010783048041e0952010782528041e094e010783e68041e0fea010786068041e190e010782558041e059a010783278041e06e6010785f98041e12e6010780738041e020e01098065804261186010981d48042617de0109823e8042618e2010984ba804260fd60109805680426013a010985f28042607320109811e82662020f000d0083c1554020f07e30083c2024020f05450083c1504020f053d0083c0194020f061d0083c0c5c020f0c0d0083c0c54020f03190083c030c020f07e10083c2bfc020f0bef01ed4039e0aaa00e783f18039e084a00e782118039e17ce03d8804ec118c013b0461004ec117c013b00cb004ec0344013b06e7004ec1b94013b06db004ec005c013b03ed02ac4014e001a005380218014e00a6009d81b9802760c9e03268040c0034010300470040c0d04010305550040c1f8c010308090040c1514010305410040c14f4010305390040c14d40103061d0040c28a4010304a90040c1294010304a70040c1f34010307f50040c0c5c010304ab0040c117c010302e50040c1ff401030ac90040c1384010305c70040c325401030081004ec2f24013b0b01004ec0054013b09ed004ec27cc013b0327004ec1da413ad) (ReplayFast.packedGroup 3 0x4210023c1504008f0a410023c2c8c008f05450023c2024008f059b0023c263c008f01970023c192c008f09ed04d4400ee001a003b801d8011e079e004780238014e05ae0053802a8014e0ed603408023c011c00a7000d0029c155400a707e30029c202400a7061d0029c303400a7003b0029c0f3c00a70a990029c151400a705410029c14f400a70a290029c019400a703170029c0c5400a703190029c12a400a704a50029c129c00a707cd0029c1fd400a704ab0029c01c400a702e50029c1ff400a70ac90029c138400a70bb70029c0c4c00a700810029c2f6400a70c710029c014c00df035b0037c052400df006f007fc02b401ff00a9007fc0e6401ff099701b94014e001a0053830e8014e0956))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x650023c0034008f06370023c151c008f05430023c14fc008f053b0023c14dc008f04ab0023c0b5c008f0bbb0023c0124008f00570023c0144008f00550023c1dac008f02eb0023c2c74008f0aeb0023c22a4008f033f0023c0cbc008f08a30023c14d4008f07510023c154c008f0b7d0023c14e4008f05730023c32bc008f03450023c14f4008f) (ReplayFast.packedGroup 1 0x8f02f90023c1874008f03170023c3034008f03150023c0c64008f003b0023c1784008f))))
def a5 : List (Nat × Nat) := [(29,0xcf054824c0f0041), (35,0x19e0a90498184082021), (78,0x57e0a0824c0dc05e01f00c005e02000f806401c004), (97,0xa0033c12607802080f0060020), (115,0x3e0126078030010407a010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81817c802060ed6008186068020608ce008182328020608be0081825280206178a0081829e802060a720081829a802060f8e008185718020608da008185b78020603aa008185348020617a6008185f18020616ca00818380802060946008181798020603820678802ec0be400bb000d002ec1dac00bb0489002ec011c00bb061d002ec0c5c00bb0c0d002ec0c5400bb0319002ec00ec00bb05e1002ec019400bb04a5002ec321c00bb0081002ec0b8c00bb0bb9002ec138c00bb053d002ec031400bb0135002ec14e400bb0535002ec041c00bb00ff002ec03ec00bb0be3002ec03f400bb0caf002ec2d4400bb01dd002ec075400bb0bef002ec224400bb0af3002ec183c00bb0ae3002ec300c00bb07c3002ec2b6c00bb0a55002ec21f400bb0533002ec01740c850107830e8041e00760107818b8041e181a0107818a8041e0632010782f08041e008e010780408041e17720107829e8041e0a720107829a8041e05c60107817c8041e001a010783b58041e0912010785e98041e17b6010780ee8041e1396010785728041e15fa0107844f8041e13ae0bb48040c0be40103000d0040c1dac010304890040c011c0103061d0040c0c5c01030c0d0040c0c54010303190040c00ec010305e10040c118c0103045f0040c0204020f0ab30083c0314020f01350083c2f14020f053d0083c14e4020f07c10083c14d4020f00ad0083c03fc020f02f10083c2f4c020f0bdb0083c2dbc020f01dd0083c072c020f09cb0083c085c020f05930083c134c020f089f032a403fe091200ff817c803fe08ce00ff8232803fe09a200ff8380803fe05ea00ff8179803fe022a00ff8055803fe0cf200ff8329803fe0a8a00ff8164803fe038200ff8579803fe101200ff8315803fe0f2e00ff8316803fe023e00ff8090803fe0c8a00ff82e1803fe18f200ff80ea803fe059600ff8572803fe001e06f08056c0be4015b0c0d0056c2f8c015b04ed0657402ae091200ab8233802ae08ca00ab8179802ae022a00ab833c802ae038207be8040c0be40103000d0040c1dac010300470040c1874010303170040c3034010303150040c0c640103003b0040c1784010302eb0040c0204015701350055c2f140157053d0055c14e4015707c10055c258c015705350055c17d4015700a90055c300c01570aff0055c32bc015707b10055c0774015701d50055c18b401570bd30055c2b8c0157080902b44020605d60081817c80206001a008183b580206008e0081830e80206062e0081860680206062a0081818c802060076008182f08020600ca0081825580206017a0081817280206010200ab82a2802ae145200ab82a0802ae0a7a00ab829c802ae0f8200ab84b1802ae0a6a00ab856a802ae0bea00ab803b802ae15fe00ab8648802ae03ba00ab83e3802ae00fe0af28040c0be40103000d0040c1dac010300470040c1874010303170040c3034010303150040c0c640103003b0040c1784010306370040c20240103062d0040c02ac010300810056c14d4015b05390056c14f4015b0bc50056c258400e100ab8032802ae0c3a00ab818b802ae181a00ab818a802ae063200ab801d802ae0bc200ab805e802ae05d600ab8244802ae0c6e00ab82a3802ae0a8600ab829f802ae095600ab822f802ae094a00ab83e0802ae0a7a00ab8591802ae015600ad85f7802b613fe00ad84fd802b613ee00ad81b1802b603ba00ad8502802b6135a00ad856e802b6113e04a28055c0bac0157000d0055c1874015703170055c3034015703150055c0c64015706370055c151c015705430055c14fc015707b10055c163401570975048f4020600ca0081830e80206062e0081860680206062a0081818c802060076008182f080206017a00818175802060912008180068020600ee008183d8802060b1a0081805680206014a008184ba8020606ca008184cc8020603ba008184ea8020609220b2e803bc0b9400ef02eb003bc187400ef0637003bc12ac00ef0bef003bc0a8400ef04ed003bc300c00ef0a6f003bc2b9400ef053d003bc266400ef0a8d003bc029c00ef0b23003bc2b4c00ef01f1003bc148400ef0683003bc07f413a9007180c0801c602d200718255801c6167e007182a9801c6101200718316801c605d60071831b801c60a8e007182a1801c60a7e0071830e801c60a72007182ba801c60a7a00718511801c6148200718591801c6015200718051801c60ace007183d8801c617aa00718546801c60c8a007182ae801c6118a0071844b801c602de0071808f81ed200df00470037c187400df03170037c303400df03150037c0c6400df003b0037c178400df06370037c151c00df05430037c14fc00df0aeb0037c14d400df05390037c14f400df05410037c258400df0bc50037c151400df01350037c066c00df08090037c265400df062d0037c014c00df0ab30037c2ee400df02eb0037c15d400df0a230037c02a400df00a70037c1ec400df04ed01974014e15d60053829a8014e0a720053829e8014e0a82005382a28014e1012005383168014e0c6e0053830e8014e12c2005385918014e14820053819f8014e062e005386068014e062a0053818c8014e0bc2005382a38014e0a860053829f8014e0a76005381748014e0832005382108014e084a005382b98014e0c8a00538029801be09d2006f8037801c60aea007184f682cba00df02e50037c202400df062d0037c12ac00df05530037c187400df03170037c303400df03150037c0c6400df05e10037c01dc00df0b0b0037c183400df098f0037c2f640f610053831b8014e0a8e005382a18014e0a7e0053829d8014e15d6005382108014e0ae60053820c8014e05d20053829a8014e05d6005381198014e165e005381a28014e015605748024c1874009300470024c0c5c00930c0d0024c0c54009303190024c00ec009305e10024c14e40093053d0024c2f14009301350024c18dc009305470024c150c0093053f0024c2acc00930bb90024c0bac009305750024c261c00930a230024c029c0c81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x61d007fc003401ff003b007fc0c5c01ff0c0d007fc0c5401ff0319007fc178401ff0047007fc017401ff02e9007fc108401ff0423007fc020401ff0169007fc055c01ff012b007fc04d401ff0489007fc147c01ff0425007fc106401ff0401007fc18dc01ff0ae3007fc2b9401ff0b6f007fc2bcc01ff000f007fc03fc020f053d0083c1504020f05450083c2024020f062d0083c1914020f01070084c0424021b0a930086c1464021b02910086c0b24021b05b70086c0b2c0de101098255804260a82010982a280426167e010982a98042610120109830e804260c6e010985208042609120109818b804260a3e0109860680426062a0109818c804260076010982f08042600ca010982338042608ca0109817680426038201098402804260cf2010981798042604c60109812f804260dea0109838480426089a0109818480426122e010980848043609c2010d861a8043613ce010d826b82cd2021304ab0084c2cfc021305530084c20240213061d0084c3034021308950084c26ec021305a1050e4041e08be010782528041e16ca010782518041e17620107844f8225201ff0489007fc187401ff0317007fc147c01ff0c0d007fc0c5401ff0319007fc00ec01ff05e1007fc003401ff0467007fc119401ff045f007fc129401ff0539007fc1f1c01ff046d007fc29a401ff0b65007fc128c01ff01c1007fc19e401ff0263007fc26e401ff02e5007fc083401ff0afd02744020609120081818b802060a3e) (ReplayFast.packedGroup 0 0x1ff))))
def a6 : List (Nat × Nat) := [(36,0x5f92d3833c1520a0049818408203c), (41,0x5f82800cf04c024c0f205e02080f4040018), (46,0x33c152099049818408203c), (55,0x33c1520980498184082018), (56,0xd5e5f90b083e015209304001e40c205402080fc07802e), (59,0x5d007f833c15e0a9049810407e031), (64,0x1c50b003e01780a904c824c10007903080b004001c), (85,0x1a1815209904981e40c2059), (86,0x38a0cf057824c0c205f), (127,0x5d006782a413c09904981840a0041)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4710040c0ba4010304a10040c1274010304930040c278401030ab30040c2f0c010300d10040c04d40103053d0040c2aa4010305390040c0bd4010305350040c1b14010302cb0040c020401f30b7d007cc2ebc01f301c5007cc32bc01f306b7007cc2e5401f300ff007cc255c01f300f90084c091c158900ff84cc803fe062e00ff8361803fe190600ff814f803fe04320bb68040c303401030bd30040c2bcc010307010040c03f4174100738007801ce130e00738175801ce00760073802e801ce00de0073808c801ce094a00738253801ce05f200738006801ce0d2600738023801ce0c3a0073818b801ce181a0073818a801ce0632007382f0801ce00ca00738230801ce08be007382ce801ce0a160073817a801ce15520073809a801ce025a007380b4801ce09ae00738559801ce09d2007381ff801ce0802007384d9801ce13c2007384f6801ce0daa0073837a801ce08e600738164801ce05fe00738353801ce0e7600738256801ce097600738251801ce0cf6007382e3801ce05060cce8007c011c001f061d0007c0c5c001f0c0d0007c0c54001f03190007c00ec001f05e10007c18dc001f05470007c150c001f053f0007c1294001f00810007c003c00e707a90039c2b9400e706410039c1e8400e70bef0039c14d400e705330039c0d9400e705390039c14f400e70bc50039c04d400e701090039c167400e700ff0039c2a4c00e708150039c2e0c00e707510039c15d400e709fd0039c0d8400e7007302744042605d2010982498042618c60ab2807fc187401ff0c0d007fc18dc01ff0ae5007fc14d401ff0539007fc14f401ff0a13007fc1ea401ff0cd1007fc25bc01ff0be3007fc0be401ff0317007fc119401ff0469007fc180401ff0a01007fc0b9401ff008b007fc2f6406dd000f80408003e0c3a000f86068003e17c6000f801d8003e00ba000f80378003e0232000f80238003e05f2000f818b8003e062a000f818c8003e0bc2000f831b8003e08ca000f822f8003e094a000f82348003e01fe000f85e98003e0e02000f809a8003e025a000f80868003e020e000f80848003e0f86000f82f88003e093a000f829e8003e001e011f83008047e0b3a011f85918047e1402011f85498047e05ca011f84db8047e0532011f82e38047e09c20c34807fc020401ff061d007fc303401ff0be3007fc00ec01ff005d007fc01bc01ff0119007fc011c01ff0317007fc0c5401ff0319007fc178401ff000d007fc1d4401ff011f007fc032c01ff0135007fc2f1401ff0701007fc1bf401ff053d007fc2a6401ff0957007fc0bd401ff0809007fc230c01ff050b007fc289c01ff062d007fc1f0c01ff0471007fc124c01ff0645007fc2fbc01ff0975007fc266401ff09e105e0402060c3a008186068020617c60081801d8020600ba008180378020602320081825280206094e0081817c80206001a0081834980206008e0081818b80206062a0081818c802060bc20081835780206038e00818040803fe01fe01af8572806be023e01af8065806be026a01af80cb806be178a01af8380806be0dfa01af829e806be153201af84ab806be01f201af817a806be101201af8461806be144e01af83a6806be0c5a01af83e1806be0c8a01af84cc806be17de01af846a81ec201ff0047007fc187401ff0317007fc303401ff0315007fc0c6401ff003b007fc178401ff0535007fc03fc035f053900d7c2f140a79011f801d8047e00ba011f80378047e0232011f80238047e0c3a011f818b8047e181a011f818a8047e0632011f82f08047e0212011f82c58047e021a011f81748047e025a011f82738047e05ea06fc8084c011c021306370084c151c021305430084c14fc021301070084c0424023f0577029a40206093a008183af80206096600808086c162c021b03ff046340426008e0109830e80426062e0109860680426062a0109818c804260076010982f08042600ca0109831b804260a8e010982a1804260a7e01098083804260702010982108042615660109805e80426199a0109803b827ea020f061d0083c0c5c020f0c0d0083c0c54020f03190083c00ec020f05e10083c0034020f0bef0083c11f4020f09750083c0bac020f09e10274403fe026a00ff8252803fe094e00ff817c803fe001a00ff802e803fe0d2600ff8023803fe0c3a00ff818b803fe181a00ff818a803fe063200ff801d803fe0bc200ff8032803fe0c6e00ff82a3803fe0a8600ff829f803fe0a7600ff829a803fe0a7200ff829e803fe0a8200ff8591803fe12c200ff82a2803fe010200ff82b9803fe084200ff8559803fe09c600708040c12ac0103045f0040c12940103049d0040c205c0103075f0040c139c010304bf0040c09a401030ad30040c128c010305bf0040c0974010302970040c0a0c0cf5005d817c80176001a005d830e80176181a005d83b58017600ba008185b78020603aa008185e9803fa00bb061d002ec003400bb003b002ec0c5c00bb0c0d002ec0c5400bb0319002ec178400bb0047002ec0174010302e90040c1084010304230040c0204020f01690083c055c020f04190083c2664020f04890083c147c020f04010083c0194020f06370083c12ac020f0ae30083c26ac020f05350083c14e4020f053d0083c1504020f0a410083c1514020f01070084c0bbc02130add0084c2014021308c9044a403fe0c3a00ff8006803fe007600ff818b803fe181a00ff818a803fe063200ff82f0803fe008e00ff802e803fe05d200ff8210803fe084600ff8040803fe02ae00ff8244803fe0a3e00ff817c803fe0c6e00ff82a3803fe0a8600ff829f803fe0a7600ff807f804260a6a010982b9804260a7201098236804260a7a01098534804260a820109852080426020e010982698042616ca0a1a8083c12ac020f05450083c2cfc020f05530083c2024020f04890083c18dc020f04670083c1194020f045f0083c1294020f04a30083c1584020f01c10083c227c020f06790083c2254020f02630083c1684020f09b90083c0b94143d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xfb8175803ee08d600fb830e803ee001e00fb807c803ee0bd600fb8118803ee045e00fb8260803ee181a00fb8039803ee03ae00fb85e9803ee007600fb802e803ee00de00fb808c803ee008e00fb818b803ee062a00fb818c803ee0bc200fb8032803ee08ce00fb8056803ee165e00fb80e6803ee0e0200fb8343803ee025a00fb80b4803ee04ee00fb8136803ee01f600ff805e803fe07fe00ff8200803fe084200ff8369803fe18da00ff804780e0201f7061d007dc0c5c01f704ab007dc0b9401f709bb007dc279401f70529007dc07c415a500f9831b803e60a8e00f982a1803e6133200f984fb803e609da0a788068c003c01a300730068c075c01a3003b0068c017401a3006f0068c046401a300470068c187401a303170068c303401a303150068c0c6401a305e10068c019401a3000d0068c0ba401a304a10068c127401a304930068c266401a300810068c2acc01a300bd0068c138c01a302eb0068c028c01a30bbd04ea402060c3a008186068020617a60081817c80206062e0081818a802060632008182f0802060c6e008182a3802060a860081806880206026a008185e2802060e020081807d8020601fa0081865780206015a008185f78020613ee008184d682b1200e7000f0039c00ec00e7005d0039c01bc00e701190039c011c00e702f90039c187400e703170039c303400e703150039c0c6400e705e10039c019400e7000d0039c119400e704690039c261c00e702eb0039c01cc0103) (ReplayFast.packedGroup 0 0xfb8068803ee08d2))))
def a7 : List (Nat × Nat) := [(7,0x33c15209e04e824c0c2041), (46,0x19e0a904c824c0c2041), (57,0x33c1520a004e824c0c2041), (64,0x50419e0ba056024c1200790308160082020), (104,0x33c17a0a904e824c0c2041), (124,0x33c1740b604f824c08203f), (125,0x2800cf05b02bc15209d049818408203f), (131,0xa0033c16e0a9049810406c020), (134,0x28011806002000b004101b808003e019)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b1003ac31b400eb06f5003ac0b9400eb0075006dc0b2401b70351006dc113401b7034b006dc2854122d00d1803980346001e00d1801d8034600ba00d1803780346023200d1825280346094e00d1817c80346001a00d1834980346008e00d1830e80346062e00d1860680346062a00d1818c803460bc200d180328034608c200d180688036e025a00db80b48036e01b600f98171803e609c600f981ff803e6080200f98211803e6135600f9836a803e60dea00f98236803e6044200f98164803e605fe00f9838e803e60d5200f98353803e606a200f9823e803e60e7600f9825d803e60506067a806dc034401b70169006dc04b401b7000f006dc00ec01b7005d006dc01bc01b70119006dc011c01b7061d006dc0c5c01b70c0d006dc0c5401b70319006dc178401b70065006dc12ac01b700f9006dc0d2c01b70217006dc036c021303ff0084c1004021304190084c33ac021309ab0084c1b54021306f50084c26640213046d0084c1d2c021302c90084c0bfc021306a70084c07c415f500f98068803e602d200f98096803e6025e00f98007803e6007600f9802e803e600de00f9808c803e6008e00f9830e803e6062e00f98606803e6062a00f9818c803e60bc200f98032803e60c6e00f982a3803e60a8600f9829f803e608c600f98230803e608be00f98211803e607de00f983c2803e6116600f984aa803e607c200f9806d803e60f8200f983d6803e606ee00f982ba803e60a7a00f9829a803e60a8200f9856d803e60a8a00f98299803e60ab200f98388803e6024200f9863a803e6112e00f9838e803e6086e068c806dc011c01b70065006dc187401b70317006dc303401b70315006dc0c6401b7003b006dc178401b70073006dc02f401b702e5006dc2acc01b702eb006dc034401b7000d006dc18dc01b704ab006dc072c01b700db007cc14f401f30541007cc2c8c01f30961007cc151401f30ad5007cc01c401f30521007cc179401f305b5007cc14d401f301f1007cc01dc01f30ad3007cc29e401f3020104cc4036e007600db80398036e008e00db830e8036e062e00db86068036e062a00db818c8036e156600db81758036e00ca00db82f08036e017a00db80078036e0a7200db84b18036e0a6a00db82fa8036e0b1a00db80518036e00ee00db863d8036e0f6200db86708036e0c5a00db840481ff201a300730068c003c01a3003b0068c017401a3006f0068c046401a300470068c187401a303170068c303401a303150068c0c6401a305e10068c019401a30bc50068c14f401a305390068c14d401a30ae30068c108c01a30ab30068c138c01a302eb0068c2d0c01a307c10068c02b401a309630068c1c0401a305f50068c31ec17b500738007801ce00760073802e801ce00de0073808c801ce008e0073830e801ce062e00738606801ce062a0073818c801ce0bc20073816e801ce00ca00738063801ce026a007380b3801ce178a00738554801ce0a7a0073829c801ce0a6a00738571801ce0f0a00738092801ce116600738090801ce00e600d181668034601b600d180568034601a207c0806dc0f9401b70315006dc0f8401b70c0d006dc046401b70aa9006dc10c401b70701006dc1c8c01b70a99006dc1c2c01b70897006dc036c01f30717007cc1174085900d1830e80346062e00d1860680346062a00d1818c80346007600d182f080346008e00d1802e8034600de00d1808c80346018e00d1809a80346178a00d1829e803460a7200d1829a80346001e00d185718034600e600d1855480346024e00d1809280346084600d182188034605f200d1825280346190e00d1865780346132a00d185a88034617de00d1860180346100600d183168034610e600d1832280346186e00d1811282f6200e7061d0039c303400e70aa90039c049400e703150039c10c400e70bd30039c2bcc00e707010039c252400e7099504014003e0076000f802e8003e00de000f808c8003e008e000f830e8003e062e000f86068003e062a000f818c8003e0bc2000f8007801ce00e600d180eb8034617a600d18068803e601f20109806280426026a010985e280426155201098380804260a7a0109817a8042601fa01098056804260a72010982db804260c1e0109829a8042605960109836b82bca01f300d1007cc003c01f30073007cc075c01f3003b007cc017401f3006f007cc046401f30047007cc187401f30317007cc303401f30315007cc0c6401f305e1007cc003401f30637007cc12ac01f304a9007cc118c01f300f90084c2acc021304e90084c1064021302e50084c2664021300fb0084c0424023f01d1008fc074c023f09e1008fc27b4023f0ccf008fc11cc023f09ad008fc183c023f0745008fc17dc023f053d008fc161c023f0a93008fc2c8c023f0281008fc2b4c023f04e1008fc097404f50109830e80426062e0109860680426062a0109818c8042615660109820c80426133201098212804260bc2010982748042617a60109826d80426142e010980848047e09da011f81538047e113a011f803a80ca20213061d0084c0c5c02130c0d0084c0c54021303190084c2acc021304190084c285c0213030d0084c1084021304010084c1784021304e90084c0be4021300650084c32bc021307010084c21dc021307310084c066c021304470084c2734021300ff0084c2d8c021303910084c2cbc073500ff80a681baa01f705f5007dc2fbc01f7047d007dc08fc12e900f98006803e60c3a00f98175803e601f200fb82fa803ee17de00fb823e825d201f302eb007cc034401f3000f007cc01cc01f301d7007cc011c01f3061d007cc0c5c01f30c0d007cc0c5401f30319007cc00ec01f305e1007cc019401f30637007cc151c01f30543007cc14fc01f3046b007cc11a401f300f9007dc17ac01f7022f007dc0c3401f700fb007fc247c01ff0b35007fc24b401ff053d007fc150401ff0bc5007fc151401ff0181007fc202401ff062d007fc1ec401ff0233007fc2cf401ff00bd007fc27e401ff09a3007fc1d140ac1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x758211801d6156600758175801d6130e007585f1801d60e0200758096801d60daa00758164801d6017a00758083801d613aa007584db801d6073e00758537801d60d960075823882cba0093061d0024c0c5c00930c0d0024c0c54009303190024c01740093000f0024c0be4009300d10024c1afc00930bd30024c00ec0093006f0024c0464009300470024c1784009300650024c18dc009304ab0024c2b8c009305c30024c2124009303590024c0c74009305350024c154c009305390024c012400eb053d003ac0ffc00eb0401003ac26ac00eb0541003ac284c00eb0a41003ac2c8c00eb0bc5003ac11b400eb0545003ac2a2c00eb012d003ac04ac00eb0169003ac202400eb0b4d003ac1b5400eb) (ReplayFast.packedGroup 2 0x47c0bac011f00a70047c028c011f008f006dc1ea401b708b5006dc2f5406e90075802e801d600de00758032801d60092007581f7801d6008e0075801d801d602320075830e801d6181a00758068801d617a60075818b801d6062a0075818c801d60bc200758007801d605f20075835f801d600e6))))
def a8 : List (Nat × Nat) := [(7,0x19e0a904e824c0c2041), (36,0x19e0a9049818408201c), (57,0x2820cf054824c0c2041), (58,0x6782bc1520930308120082036), (71,0x17804f024c0f205802080fc06e017), (104,0x19e0a904982440c2041), (125,0x7141f00bb05b82a413e093), (127,0xbf02000fe07a035817809e03e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f0068c30bc185500a7810b8302200eb0073003ac332c00eb005d003ac05f400eb0155003ac032c00eb061d003ac0c5c00eb0c0d003ac0c5400eb0319003ac00ec00eb05e1003ac019400eb0637003ac151c00eb0543003ac14fc00eb053b003ac14dc00eb04ab003ac0b8400eb046d003ac083400eb00750053c029c01a30bef0068c0a4c01a302a10068c305401a300d1007cc301c01f300db007cc2b9401f3079f007cc0dc401f307a3007cc1e8401f30369007cc0dbc01f30535007cc154c01f304d3007cc14e401f3036b007cc14f401f30541007cc151401f30809007cc225c01f305a1007cc287c01f30819007cc022c01f30375007cc22ac01f30a7b007cc0ac401f301cb007cc2b4c01f3092103314036e01a600db80658036e018e00db830e8036e181a00db818a8036e059e00db800c8036e12a200db83c08036e11ba00db83688036e119e00db80178036e006200db81f98036e07ce00db81f08036e08ae05828068c0b8c01a304a50068c258c01a3039f0068c0d9401a3053d0068c13ec01a3039306114029e00e600a786658029e00ba00a780658029e05c600a7801d8029e00ca00a7830e8029e181a00a782528029e190e00a783d48029e193e00a7803b8029e0f1e00a784b18029e073e00a7829e8029e09f600a781c98308a00ef00d3003bc032c00ef00c7003bc187400ef0c0d003bc0c5400ef02cf003bc17d400ef0c07003bc006400ef0951003bc1e0400ef08c3003bc136400ef08dd003bc1b4400ef08cf003bc00bc00ef0013003bc0fcc00ef03e1003bc115c0b050075830e801d60bd600758665801d600ba007580cb801d601a600758065801d605a20075818b801d6181a0075818a801d606320075801d801d60bc200758006801d6094a00758643801d6093a0075824f801d600ea007783d4801de00ee00a7864f8029e003200a783ea8029e119e00a780ac80d7a00eb0471003ac083400eb046d003ac129c00eb0bef003ac0a4c00eb02a1003ac01d4014f069d0053c1ce4014f04b90053c12d40cbd00758150801d605260075824f801d6093a00758665801d6181a0075818b801d6095200758253801d6094a0075839a801d603fe0075825e801d618d2007582da801d60d46007584ed801d60cce00758137801d604d600758269801d60d2206708039c266400e70073003ac1244165d007384cc801ce19960073801d801ce0c3a0073818b801ce181a0073818a801ce0632007382f0801ce00ba007380cb801ce00de007380be801ce05a200738006801ce0c6e00738254801ce094e00738235801ce08c20073822f801ce094a00738234801ce00ea007380398029e17de00a785468029e011e00a781868029e014e00d184b180346075600d1829e8034613f208048053c0c34014f005d0053c05f4014f00cb0053c1874014f03170053c3034014f03150053c0c64014f003b0053c1784014f00a70068c1efc01a303bf0068c0da401a305450068c116c01a307190068c2b2c01a307030068c1e0401a3043d044b4029e054200a781498029e02ce00a780638029e007600a7830e8029e095600a782548029e094a00a782698029e09f600a7813f8029e15a600a784f38029e061200a781558029e0a4a00a781798029e116a00a7846380dd2011f02a10047c0a4c011f03170047c08bc011f069d0047c11c4011f04770047c124c011f07390047c12e4011f04b50047c1484011f06ad0047c199c011f06690047c0994011f02610047c19c4011f04d30344401ce00760073830e801ce062e00738606801ce062a0073818c801ce0bc20073802e801ce032e00738037801ce019600738063801ce05ba00738032801ce094a00738643801ce059e007383d4801ce193e0073803b801ce0032007383dc801ce12a200738461801ce0f02007380398023e0fbe008f83688023e0226008f80098023e08b2008f82208023e07c2008f82bf81c2a00ef078f003bc258c00ef039f003bc0eac00ef03ad003bc14f400ef04fb0642401d619960075802e801d6032e00758065801d60c3a0075818b801d6181a0075818a801d606320075801d801d60bc2007585e8801d617aa00758186801d60f5200758039801d60f1e00758511801d612c6007581cf801d60a6a0075829e801d609a6007582ed8331200e704a50039c321c00e70c0d0039c327c00e703170039c006400e70c550039c1f7c00e703c10039c0cac00e704d30039c13ec00e702170604401be0c3a006f8606801be05d2006f820c801be0842006f8506801be142e006f8597801be14da006f8186801be0f8e006f81c8801be18aa0a22802ec003c00bb061d002ec0c5c00bb0c0d002ec0c5400bb0319002ec00ec00bb05e1002ec019400bb0049002ec02fc00bb04e9002ec0ba400bb0419002ec108400bb09ed002ec2cbc00bb0a0d002ec26ac00bb0389002ec0e1400bb04d302ed40126001e00498175801260092005d80548017600ba006f8665801be09da03d2802ec012400bb00a3002ec266400bb00a7002ec0bac00bb000f002ec187400bb0317002ec303400bb0315002ec0c6400bb003b002ec178400bb0065002ec136c00bb04ab002ec2bb400bb07a9002ec1e8400bb0a8d002ec0a8400bb0233002ec2b4c00bb00bd002ec07c400bb02e5002ec148400bb0683002ec305400bb01fd04dd4012605d600498007801260c3a0049818b80126181a0049818a8012606320049801d801260bc20049803280126020e004985118012607460049829a8012619960049857280126199a0049803b80126046600bc8007c1874001f03170007c3034001f03150007c0c64001f003b0007c1784001f00650007c18dc001f05470007c150c001f053f0007c0be4001f00470007c0174001f006f0007c0464001f000f0024c01cc009300d10024c2f4c009306bf0024c012400eb0423003ac0fbc00eb0ab3003ac138c00eb02eb003ac261c00eb0be3003ac1c0400eb07ef003ac04b400eb0169003ac023c00eb0107003ac17c400eb0949003ac01d40f95) (ReplayFast.packedGroup 3 0x738643801ce199600738039801d600ea0077806d801de0f520077864f801de00ee00a783c78029e12c600a781cf8029e0a7a00a782698029e09f600a780538308a01b70075006dc01cc01b70ccb006dc017401b700cb006dc00ec01b70065006dc187401b70317006dc129401b70bef006dc01fc01b700d1006dc258c01b7039f006dc14f401b704d3006dc13ec01b700a70611403460c3a00d186038036a00ff005d003fc031400ff0637003fc151c00ff0543003fc14fc00ff053b003fc14dc00ff061d003fc303400ff0317003fc0d8400ff0ae5003fc190400ff07a1003fc0da400ff0535003fc14cc00ff04d3003fc14e400ff036b003fc14f400ff0c31003fc029c00ff0815003fc28c400ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ab0021c1514008705410021c14f4008705390021c14d400870adb0021c14cc0087061d0021c258c008705f50021c252c008705e10021c3034008704db0021c2bb400870aff0021c2dac008700430039c25cc00e708c30039c032c00e7018d0039c01bc0b15005d802e801ce01960073801d801ce00ca0073830e801ce181a0073818b801ce094a) (ReplayFast.packedGroup 0 0x21c0dec0087))))
def a9 : List (Nat × Nat) := [(7,0xcf054824c0c2041), (33,0x3801800be05782a413c09303c8180082019), (36,0xa0033c15e0a9049810407e020), (46,0x70833c17c0af054824c09004101f0080032014), (55,0x2fc0be05782a412608003c810407c03d), (63,0x3fc19e0af05602a413c093024010404001e), (71,0x7141fe0fc07d03e01c20da06b035019e0c005f02ec16c0b205782a413c09a04c021810803a), (104,0x14105b024c0f204101f00ec070037010007c032014)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d8024801761996005d80be801760f52005d85728017617de005d81198017614de005d84cc8017617aa005d80478017606ea005d81868017608b6005d83828017610f2005d81818201a0087053d0021c14e4008705350021c2b94008700a70021c2bac0087005d0021c0bac00870ccb0021401760a7a005d829c801760a6a005d857280176014e005d857580176132e005d830e80176062e005d860680176062a005d818c801760076005d82f08017600ea005d802e8032e13da04e88053c265c014f04ed0053c003c014f061d0053c0c5c014f0c0d0053c0c54014f03190053c00ec014f05e10053c0194014f000d0053c12a4014f04a50053c129c014f07cd0053c136c014f04ab0053c01fc014f056f0053c1eac014f03cd0053c2674014f0ae70053c32bc014f076b0053c1f3c014f05530053c260c014f00a90053c0754014f059b0053c0d54014f042304d0401fe03c207e8802ec034c00bb061d002ec14f400bb0539002ec14d400bb0ae5002ec265c00bb05f5002ec13b400bb02e3002ec003c00bb0317002ec303400bb0315002ec0c6400bb003b002ec178400bb0065002ec01d400bb0b15002ec301c00bb03f7002ec01fc00bb079b002ec007400bb0159002ec0174014f03d30053c0fbc014f07e90053c076c06bd007f8252801fe190e007f8253801fe0ada007f80cb801fe02ce007f8069801fe0192007f82fa801fe181a007f818a801fe0952007f8231801fe08c2007f822f801fe00fe00a780ac8029e13a600a7862a8029e0f3a00a781f98029e02ea00a7856d8029e0f7a00a7844b8029e0a6600a783f48029e0c9e00a784a58029e0ab200a780ed8029e15e600a7846982b8a00ff04ed003fc118c00ff0461003fc117c00ff03d3003fc1ec400ff037f003fc1fa400ff064f003fc18b400ff0adb003fc076c00ff032b003fc202400ff0533003fc2b8c00ff08d3003fc252c0ab1005d830e801760bea005d817180176062e005d860680176062a005d818c801760076005d82f08017605ba005d8032801760952005d825280176094e005d83e680176059e005d802e801fe0a7a007f829c801fe0a6a007f803a801fe15ca007f84f6801fe162a007f8276801fe09d2007f820c801fe180e007f81fb801fe018e007f8069801fe01aa007f8049801fe012a007f8369801fe0da2007f822b801fe02c6007f80ac801fe02b6007f81f9801fe07ce007f8217801fe07c2007f82bc801fe0f62007f83ab801fe0896007f82e4801fe0afa007f83dd8160200bb000f002ec187400bb0317002ec303400bb0315002ec0c6400bb003b002ec178400bb0065002ec150400bb0545002ec1eac00bb007f002ec27b400bb005d0053c1c6c014f00c70053c0624014f006f005f401fe0c3a007f818b801fe181a007f831b801fe1482007f8591801fe0a82007f82a2801fe1012007f8007801fe0f56007f8255801fe167e007f82a9801fe00ee007f8316801fe15aa007f818a801fe0632007f801d801fe0bc2007f8032801fe09d2007f8063801fe02aa007f838d801fe100a007f850f801fe0026007f861b801fe14b2007f810c801fe182a07b0803bc18b400ef04ab003bc2b5400ef05a1003bc166c00ef0c37003bc1ec400ef0219060a4004e0c6e0013830e8004e100a0013818b8004e181a0013818a8004e06320013801d8004e0bc2001382748004e032e001380aa8004e0956001382a08004e0a8a0013859f8004e0aa6001384048004e0c5a001380078004e0f56001385918004e15aa001384b08004e1482001384c78004e143e001383d88004e186e001382768004e00fe0013811183052002305410008c1514002308090008c22440023000f0008c1eac002306370008c1874002309610008c284c002302e30008c0c5c00230c0d0008c0c54002303190008c00ec002305e10008c0b74002300650008c0b3c002300190008c25ac002300770008c029c002309ed0008c13a4002300c70008c032c00230c190008c1b44002308c30008c1f7c002300130008c004401b7057b03854029e003200a7830e8029e062e00a786068029e062a00a7818c8029e007600a782f08029e00ca00a7802e8029e0e3600a7808d8029e031200a7803781ee200ef0637003bc187400ef0961003bc150400ef0545003bc303400ef096b003bc006400ef05f5003bc202400ef0891003bc284c00ef0317003bc0c5400ef0319003bc00ec00ef05e1003bc0b7400ef0065003bc0b3c00ef03ff003bc0fec00ef00bf003bc032c00ef00d3003bc230c00ef0093003bc025400ef0013003bc004400ef015b003bc15f40ead0075830e801d60bea00758021801d619960075818b801d6181a0075818a801d606320075801d801d60bc200758032801d6094a00758643801d609560075822f801d60a6a00758572801d6003200758039801d6017e00758062801d6018e00758065801d601a6007584a8801d600ea007781fd801de07e2007781f7801de01260077804a801de15c60077822b801de0612007780ad801de05b6007781f9801de0aa60077856d801de0a66007784b9801de11860077817b801de01ee0077864f801de12d6007785f9801de0542007783e7801de14520077848b801de0a4200778331801de13ce00778579801de056e00778251801de174e0990803ac187400eb0317003ac303400eb0315003ac0c6400eb003b003ac178400eb0065003ac01cc00eb00bf003ac031c00eb0043003ac332c00eb0535003ac2b9400eb0c19002e401ce05d20073820c801ce08420073859781f1a0087000f0021c1874008703170021c3034008703150021c0c640087003b0021c1784008700650021c12a4008704a50021c129c008707cd0021c136c008704ab0021c15bc008707ab0021c0f340087099d0021c1514008707cf0021c154c008705410021c14f4008705390021c258c008700430039c261c00e704ed0039c0b5c00e70ae70039c32bc00e700a90039c260c00e7059b0039c268400e702e90039c106400e704210039c2cbc0f8d) (ReplayFast.packedGroup 3 0x809003ac159c00eb0c0d003ac0c5400eb0317003ac0c6400eb003b003ac178400eb02dd003ac003400eb02e3003ac151c00eb0543003ac14fc00eb04a9003ac129c00eb046b003ac118400eb045f003ac129400eb0469003ac266400eb0bd5003ac023c00eb0375003ac0c3400eb045b003ac1c1400eb0879003ac0c0c100d005d8255801760086005d82a0801760a8a005d859f801760aa6005d830e801760c6e005d8520801761646005d8404801760ace005d8007801760f56005d860680176062a005d818b801760632005d801d801760bc2005d816e80176001a005d8171801760a8e005d82a1801760a7e005d825480176094e005d82358017608c2005d822f80176094a005d82348017605d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f81b28023e07ee008f83208023e0a66008f82318023e08c2008f822f8023e0f5e008f80198023e087a008f82ac8023e0f6a008f83cd8023e06ea008f81848023e05620662803ac003c00eb0541003ac151400eb07ab003ac332c00eb07a9003ac2fbc00eb0ae5003ac12ac00eb0b3f003ac154c00eb061d003ac18dc00eb0a41003ac2c8c00eb) (ReplayFast.packedGroup 0 0x23e17de))))
def a10 : List (Nat × Nat) := [(8,0x197419e0af054824c08203e01b808003e019), (9,0x65d06782bc152093037017809004101f00c004001e), (33,0x32e033c15e0a9049810404001e), (46,0xcf05782a413009302080fc04001e), (57,0xbf00be057824c08203d), (58,0x32e85f019e0be05782a413009302080f007401e), (59,0x3ab1c0c1c80e1067831415e0a904981bc0c804f), (63,0x1c20cf057827c132093), (71,0x1c50be04e826c0ff07703841bc0be04f024c10007a03c816c07c03c01d80e003c004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d3003ac315c00eb005b003ac05cc1859005d830e801760a0e005d82d280176032e005d802180176026a005d865780176181a005d818b8017608ce005d82328017608be005d82528017608d2005d8024801761012005d82a2801761532005d82a0801760a7a005d829c801760a6a005d85798017615d6005d85718017618a6005d8238801760b56005d8285801760946005d817a80176037a005d837f8017605e606768024c1694009301670024c1874009303150024c18b4009306090024c1ec400930049002ec111c00bb0449002ec213c112500498255801260b4a004980cb801260c3a00498606801260c5a004983d8801260fba004982a9801260832004982cd80126110e004983758012602e609cc8021c32bc00870c0d0021c12a4008704a50021c129c008707cd0021c136c008704ab0021c0f3c0087056f0021c1eac008703cd0021c267400870ae70021c0e8c008707cf0021c154c008701590021c166c0dd90013830e8004e181a0013818a8004e062e0013818c8004e00ca001382548004e094a001382538004e0f9a0013826d8004e09560013801d8004e001e001382f08004e00260043816b8010e008600498024801760f52005d83f480176130e005d82b7801760f56005d81e680176133a005d857380176195e005d84f680176048e005d8120801760f9e005d82a9801760746005d84cc801760b36005d80ac80176083208868024c010c009300130024c0b5c0093061d0024c3034009303150024c0c5c009303190024c00ec009305e10024c003c009300650024c136c009304ab0024c117c009304a50024c13b400930aed0024c2b94009303710024c1e8c009307a10024c0a4c009305350024c154c009305390024c14f4009305410024c1514009308090024c01dc009300150024c306c009301cb0024c085c185100158572800560a6a0015829c800560a7a0015816b800560c3a00158606800560c6e001582a3800560a860015829f800560a760015829b8005608d20015862f800561156001582dd800560912001583c98005609aa0015800a80126114a004982ab8012615260049845b801260bde004983a4801260fb2004980608012606c2004981b78012602aa08448021c004c008702d70021c003c0087061d0021c3034008703150021c0c5c008703190021c18dc008705470021c150c0087053f0021c14ec008705370021c136c008704ab0021c0bac008709870021c2bb4008707a90021c1e8400870bef0021c0a8400870a6f0021c266400870a8d0021c2b4c008701f10021c148400870c5f0021c16ec008704890021c1e4c008708a50021c124c19c5001380078004e0c3a001386068004e0c6e001382a38004e0a860013829f8004e0a760013829b8004e0086001382a08004e1426001382a28004e0f56001380098012605d6004980248017600ba00758665801d6018a00758244801d609ee007583c9801d6181e007583d4801d615ca00758164801d6152600758455801d617de00758518801d6185e00758537801d610aa007584cc801d6114205728009c003c002700430009c1504002705450009c1eac002708090009c12ac002706370009c187400270b230009c2b5400270a130009c3034002703150009c0c5c002703190009c00ec002705e10009c151c002705430009c14fc0027053b0009c14dc00270013003ac332c00eb00750045c1ea4011706410045c0cbc011705330045c1224011704f70045c1e4c01170c0f0045c2054011702c90045c28c401170c2f0045c00cc011702e50045c022c014f0c15061b400ce09d20033806281b620027061d0009c0c5c00270c0d0009c18dc002700430009c290400270b230009c1504002705450009c20240027000f0009c1eac002704ab0009c2cfc002705530009c01dc0027062d0009c2584002703150009c0c640027003b0009c1784002709ed0009c13a4002701970009c004c006704ed0019c1ec400670a5904c74004e0c3a001386068004e062a0013818b8004e06320013801d8004e0bc2001384f68004e09d2001380628004e001e001380218004e0a82001382a28004e0f560013831b8004e1426001382a38004e0a860013829f8004e0a760013829b8004e0f52001383208004e0486001384cc8004e0026003382e0800ce09120033827b800ce0f2600338607800ce059200338455800ce14620033861781b62002704190009c1ea400270bef0009c0d94002706410009c14cc0027000f0009c010c002705410009c1514002707ab0009c0a4c0027061d0009c3034002703150009c0c5c002703190009c00ec002705e10009c13a4002700d50009c12ac002706370009c2c8c00270ad50009c258400270a410009c003400270c070009c225c002700130019c1ebc006701710019c023c006702b101ba4004e0c3a001386068004e062a0013818b8004e06320013801d8004e0bc2001382748004e018e0013831b8004e0086001385208004e1646001382a08004e0a8a001384048004e001e001383d58004e09560013859f8004e0aa60013803b8004e1426001382318004e08c20013822f8004e00660013821f8004e0ab2001380098029e003a00a780008029e023606c08047c2fbc011f04a70047c0c34011f01770047c1a6c011f06190047c0bf40e7100758168801d600ba00758007801d60086007582a0801d60a8a007583d5801d60c3a00758606801d6062a0075818b801d606320075801d801d60bc200758032801d61996007583d4801d600ea008f805f8023e05d2008f820c8023e084a0b3c803ac003c00eb0043003ac150400eb0545003ac1eac00eb0ccb003ac1ea400eb0bef003ac0d9400eb0293003ac0b4400eb005d003ac12ac00eb0637003ac187400eb0b23003ac2b5400eb0961003ac284c00eb0c0d003ac0c5400eb0317003ac0c6400eb003b003ac178400eb0065003ac034c00eb00d5003ac05f400eb0197003ac01bc00eb00750047c301c011f08970047c023c014f030d0053c05c4014f06610053c0ac406e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5582348015606da0055854280156015a0055802a8015e00ae005d84b780176065e005d84558017618a6005d83a88017608e2005d81b0801760b56005d8285801760842005d803c801760946005d817a8017600b2005d80de80176026a005d833b8017605e606fe8028c0b5c00a300130028c13bc00a3061d0028c303400a303150028c0c5c00a303190028c019400a3000d0028c18dc00a307a90028c1fa400a309870028c32bc00a305070028c27b400a302470028c090400a309990028c169400a300d30028c065c00a300430028c015400a300570028c014400bb005d003ac0bec00eb0a29003ac140c00eb04fb003ac2c8c00eb0809003ac2cfc00eb09eb003ac13e400eb053d003ac1f0c00eb) (ReplayFast.packedGroup 2 0x15600a2005582768015615ca0055829a801560a720055829e801560c3a0055860680156062a0055818b801560632005580068015606e6005582f0801560f420055816b801560026005582778015600ca0055831b801560a8e005582a1801560a7e0055829d801560a6e005582338015608ca0055822f80156094a))))
def a11 : List (Nat × Nat) := [(9,0x19e0af054824c08201e), (10,0x3fc1c20de06002a413c09304802000dc04101f00e004201e), (25,0x180080028010407c030010004401c008), (33,0x38a17e07f03e01c00b604982000c003e), (36,0xe060fe07c03901800b604982000bc04101f00ec070030), (40,0x7f033c15e09302080f804201e), (42,0x70033c15e09302080f804201e), (71,0x1abc2000ff07c03b81bc09303d81900b603b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778032801de0c3a00778606801de062a0077818b801de063200778277801de00ae00778175801de0bea007784ba801de08fe00778238801de0a0e00778657801de0c6e00778255801de08ce0077803b8022e071a008b83e38022e0722008b81c48022e0666008b829c8022e014a008b808c8022e0a7a008b85078022e1646008b85e18022e12de008b85398022e15a6008b82008022e0e62008b80f98022e06120b26803bc0bac00ef000d003bc187400ef05f5003bc25d400ef047f003bc141c00ef0caf003bc13bc00ef0c0d003bc0c5400ef0317003bc0c6400ef0065003bc108400ef00bd003bc033c00ef0135003bc01dc011705550045c0f3c011703410045c1f8c01170abd0045c1c8c011708090401401de00ca00778006801de0a0e0077830e801de181a0077818a801de062e0077818c801de08420077805e801de026a00778067801de09de007781fa801de05d6007782fa801de12ea0077823f801de195e0077826d801de00ee008b81e98022e0f62008b85748022e157a008b83168022e11f2008b84048200a00ef0065003bc003400ef0507003bc187400ef0c0d003bc0c5400ef0317003bc0c6400ef0421003bc02f400ef0135003bc033c00ef00cd003bc13bc00ef03f5003bc0bac00ef05f5003bc25d400ef047f003bc11c400ef0caf003bc18dc00ef045f003bc129400ef00a5003bc2e3c00ef02df003bc1bdc00ef06f9003bc17e400ef02cb003bc0c0c00ef00770045c200c011708050045c1eac0117053d0045c14e4011705350045c2bac011701190045c2aa4011707010045c0bd401170bd30045c2f6c011706a10045c087c011706850045c32dc01170b0f0045c099c094500778277801de167200778429801de0676007780748217a00af0507002bc017400af0075002bc01e400ad007581c8801d601520380802ec12a400bb04a5002ec129c00bb07cd002ec1fd400bb04ab002ec31c400bb00a901d44015e08420057805e8015e026a005780678015e0c3a005786578015e181a0057818a8015e00ae005d82a2801760a82005d829e801760f86005d80548017607a6005d855e801761532005d840180176022a0700802bc187400af0809002bc1eac00af062d002bc2f0c00af07b1002bc14f400af00a903e14015605d60055802680156002600558277801560c3a0055860680156062a0055818b8015606320055803280156001a005582558015606e6005583d48015606e2005583d1801560f42005582f08015617de00558601801560466005582a98015614de0055829e80156151a005585ea8015600a2005582a08015615a6005581ba8015606c2005582a28015605fa0055822d8015600f20055840480156140e005583ed80156017a005583178015608a6005580be81c12009b00130026c13bc009b061d0026c3034009b00650026c0034009b06370026c151c009b05430026c14fc009b053b0026c12ac009b02d70026c013400ab02eb002ac02e400ab00bb002ac02dc00ab0987002ac0dcc00ab07a9002ac2b9400ab0371002ac1e8c00ab07a1002ac2fbc00ab0c03002ac154c00ab0a6f002ac14f400ab0999002ac2a3400ab0bd5002ac150400ab0ad3002ac0dd400ab0cab002ac151400ab02fd002ac116c00ab0809002ac159c00ab0051002ac31ac00ab0361002ac18bc00ab0055002bc11c400af0493002bc145400af0a6b002bc270c00af0bcb002bc04fc00af01cb002bc31ec00af036f002bc0a1c00af088b038a4015613320055850b80156171e0055843c8015605be005580bd81be200a309990028c1244165d004d80098013609de004d830e80136062e004d831b801360a8e004d82a1801360a7e004d829d8013600a2004d8276801360542004d8572801360f42004d802a80136009a005785ef8015e00f2005781428015e056e005785c3815ca009b00550026c0144009b04ed0026c2b94009b05350026c14e4009b053d0026c1874009b0c0d0026c0c54009b03170026c0c64009b000d0026c0dcc009b05e10026c1904009b02d70026c004c009b04ef0026c0194009b06370026c151c009b05430026c14fc009b053b0026c14dc009b00570026c0bbc009b027d0026c2014009b013f0026c013400bb08ab002ec072c00bb0743002ec145400bb05c3002ec108c00bb00c1002ec033400bb0167002ec017400eb02c9003ac214c00eb0c6b003ac084413bd005d813e801760c3a005d860680176062a005d818b801760632005d80068017606e6005d82f08017600ca005d82338017608ca005d833b801760ce6005d81798017604d6005d84f7801760a5a005d815880dd2009b061d0026c134c009b02d70026c0c5c009b06370026c151c009b05430026c14fc009b053b0026c14dc009b04610026c0b34009b004d002ec1d9400bb0c5f002ec229400bb0519002ec11c40b39005780288015e00aa005781498015e09da005785728015e0a6a0057829c8015e0a7a005782a08015e0a8a005784048015e0c6e0057830e8015e1426005782558015e06e2005782a98015e181a0057818a8015e062e0057818c8015e001a005781b98015e0bc2005783d08015e17de0057816b8015e0026005782778015e00ca005782a38015e0a860057829f8015e0a760057829b8015e08ce005782328015e08be005782528015e08d2005781b58015e09460057813f8015e00ae005d862f801761156005d82dd8017612fe005d8144801761462005d861780176114a005d8238801760fa2005d833b8017616aa005d83c5801760592005d81b7801760596005d858f81bba00af02f9002bc2b9400af0535002bc14e400af053d002bc150400af0545002bc202400af0373002bc178400af061d002bc1e8400af07a3002bc0dc400af0365002bc0b5c00af04ef002bc0c5c00af0637002bc151c00af0543002bc14fc00af053b002bc1e4400af0515002bc1aec00af0a25002bc1d4400af0375002bc31ac00af0361002bc137400af045b002bc21b400af0a69002bc1f6c00af0493002bc189c1331) (ReplayFast.packedGroup 3 0x5780e68015e1996005783438015e195e005782838015e04ee005781388015e04da0057802b801de00a200778051801de014a0077853c801de12ea007781ed801de07a6007783d8801de08fe00778316801de15d200778404801de023200778514801de15320077847e801de17ae007781e0801de05ca00778043801de010a00778269801de0a3600778457801de065600778547801de03e60ad2802bc0bac00af04ef002bc187400af0c0d002bc0c5400af0317002bc0c6400af0065002bc003400af04ab002bc015c00ef05f5003bc25d400ef0471003bc01dc011702e50045c2a0c011700790045c27440117051b0045c30e4011703910045c07cc011700a50045c2b4c01170a730507401de001a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x778569801de03fe0077825f801de1506007784e8801de161e0077832d801de09a60a8e802bc0c5c00af09e504e340156009a005580098015609de0055830e80156181a0055818a80156062e0055818c80156001a0055825480156094a00558253801560f9a005583fa8015609b6005582558015608ce005582348015605d60055802a8015e09da) (ReplayFast.packedGroup 1 0x1de09de0077830e801de062e00778006801de09560077822f801de094a00778172801de010e0077828d801de0b6a007780f9801de00ae))))
def a12 : List (Nat × Nat) := [(38,0x19e0af049810404201e), (40,0xbe05782b412603a), (42,0x19e0af049810407e01e), (43,0x7141dc0e506802c0126070), (46,0x3f81f00b604981e008203f), (58,0x3f816c0ac049810407e02c), (59,0x3b81a00cf05f02dc15e0a80498238082031)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f0054c32bc015300430054c01240153053d0054c14e4015307c30054c14d4015300a70054c202401530a990054c1c040153072f0054c15a4015302f30054c0bd401530ae30054c163c015301d50054c11c40a1500a782748029e032e00a780b38029e0c3a00a786068029e062a00a782558029e0c5a00a783048029e0f6200a780ac8029e0fba00a786248029e189a00a782a98029e0b3600a780a78029e029a00a7830c828a200930c0d0024c150400930bc50024c1514009305550024c1f8c10110005830e80016181a0005818a80016062e0005818c8001609d2000580b3800160102000582768001600ca00058006800160c6e0005825580016000a004981a28012615d6004981a080126066a0049819f801260a6a004980ac801260aa60049829c8012618920049829e801260a82004985918012614b2004982a280126189a004982cd82022000b061d0002c3034000b03150002c0c5c000b03190002c13a4000b01970002c059c000b01350002c0314000b00810002c13b4000b04ef0002c0194000b000d0002c18dc000b05470002c150c000b053f0002c14ec000b05370002c0294000b07e90002c332c000b064f0002c076c000b02410002c0014009300fd0024c03dc009300490053c2bcc014f032b0053c14d4014f0a590053c14f40a710049800182b42000b09990002c13a4000b00c50002c13bc000b061d0002c3034000b00050024c029c009300490054c2024015305450054c15040153053d0054c14e4015305350054c2bcc01530ae30054c000c0153000b03eb4029e098a00a786068029e09f600a782fd8029e06a200a780018029e001607d68002c2664000b04e90002c0354000b00cd0002c031c000b00c50002c0324000b04ef0002c1874000b00050053c2024014f062d0053c0124014f06090053c140c014f04fb0053c2ce40771000584cc8001609de0005860680016062a0005825480016094a00058253800160f9a000583fa800160956000581678001614b6000584018001605da0005859c80016000a00a785928029e0c1200a781eb8029e18e200a781d48029e064e00a781ad8029e0fca00a781fb8029e101600a783908029e11a608008052c3034014b03150052c18dc014b04ab0052c32bc014b00430052c24dc014b07230052c022c014b00a30052c200c014b08050052c2024014b0b3f0052c14f4014b062d0052c154c014b07c30052c1824014b07b10052c0564014b0c490052c166c131d00a381778028e020a0b948045c303401170a290045c140c011704fb0045c27ac01170bdd0045c04140771008180e68020609da0081830e80206181a0081818a80206062e0081818c80206001a008182338020608d2008182fa8020619aa008181238020612ea00818657802060a0e008183438020608fe0081813b8020604da0081803b8020609d20081809a802060102008b85148022e0a06008b827d8022e133a008b84f58022e13d2008b85ee8022e0e46008b808280ee20103000d0040c13b401030cd50040c141c0103061d0040c3034010303150040c0c5c010303190040c0734010302470040c119c010304690040c1a1c010302770040c09b4010300770040c13a4010301970040c17d4010309750040c11fc010304710040c32bc010304ef0040c0194010304db0040c12ac0103046b0040c118c010300810045c12bc011701f30045c2bdc01170b270045c146c011702030045c0c240117064d0045c17ac0117022f0045c0c340117052f0045c0f6c011703d30045c1ec4011703910045c2ba401170b390045c2afc0117062d0045c20241005008180068020609da0081866a802060a0e0081830e80206181a0081818a80206062e0081818c80206039a008181238020608ce00818234802060d0e0081813b8020604da0081803b8020609d20081806680206094a00818253802060bea008184ba8020608fe008183498020604e60081823a80206130e008186578020609de00818032802060956008182c28020615a6008185938020606020081816d802060102008b866b8022e1826008b835c8022e0cba008b829e8022e0a72008b829a8022e00e6008b80458028e014600a580ff80296042205b48051c13a4014700c70051c13bc0147061d0051c0c5c014703150051c11840147045f0051c1294014706bf0051c196401470af30051c19ec014700030051c23bc014704a30051c24cc014704030051c0bbc01470ab70051c2e8c0147071d04014022e0c3a008b818a8022e1252008b85998022e0f8e008b81648022e000a008b81fa8022e0cf6008b81de8022e14ee06fa8040c119c010302470040c1874010305f50040c13b40103000d0040c129c010305850040c2c9c010302db0040c3354010305070040c3034010303150040c0c5c010303190040c0734010304690040c1a1c010302770040c09b4010300770040c13a4010301350040c0334010300c70040c1294010309750040c11fc010306930040c09cc010304750040c11c4010304ef0040c0194010306370040c151c010305430040c14fc0103053b0040c11840103045f0040c022c010302130040c087c010302070040c196401030b8f0040c17ac010304190040c028c010302ff0040c19ec010300a50040c0cec010303410040c2f3c010100a5830e80296062a00a580528029e0f0600a7847780c7a014b04030052c0fd4014b071d01c24028e121e00a384998028e18d600a385758028e00060af28045c12ac01170ad30045c187401170c0d0045c119c011704690045c0734011706870045c09b4011702770045c0034011704ed0045c141c01170caf0045c13bc011703150045c0c5c011703190045c18dc011705470045c150c0117053f0045c14ec0117045f0045c1294011705b50045c0804011701ff0045c1304011704bf0045c266401170b0f0045c19bc011704190045c0bfc0117065b0045c1adc0117090f0045c134c011706990045c31ac011703f50045c0e1c011702f50045c2bac011703890045c04141541) (ReplayFast.packedGroup 3 0xc0d0054c12a4015304a50054c129c015307cd0054c20240153056f0054c151401530a990054c15040153053d0054c14e4015305350054c01cc01530af30054c0524015301d70571400160102000582768001609de0005830e80016181a0005818a80016062e0005818c80016001a00058002802a60a0e00a982f0802a609ea00a98649802a60a2600a98533802a60c9e00a9803f802a60aaa00a981a0802a609ca00a98109802a6064e00a983f1802a606b600a984d5802a6071a00a98404802a6153600a98004802a6153a00a980628256a000b00810002c13b4000b061d0002c3034000b03150002c0c5c000b03190002c0194000b000d0002c119c000b04e90002c04d4000b01970002c00140153))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5860680016062a0005818b8001606320005803280016001a000582338001608c2000582348001609da000580e6800160102000580028021605ca008584f680216010e00858042802a6192600a98665802a6130e00a98343802a604ee00a98136802a60a3600a9839e802a6096e00a98054802de186e00b78336802de186a06b68054c18740153) (ReplayFast.packedGroup 0 0x58277800160c3a))))
def a13 : List (Nat × Nat) := [(2,0x6782bc15009f049810407c020), (36,0x32e87142c00f804982000c2020), (69,0x38a16007c03941260800308178090020), (81,0x5801f009304001840bc04f0268114040019), (82,0x38a17e0bc05801fc0f807002d812608001f00e0040019), (83,0x70307f03e0180093040017808203e01c00dc060020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb82f6802ee194a0736805cc0d94017303f7005cc303401730ae5005cc14d401730539005cc14f4017304db005cc2bbc01730a59005cc1074017304ab005cc0dc401730553005cc0dbc01730541005cc151401730809005cc1e8c017305a1005cc18dc01730a13005cc1e840173079f005cc190401730533005cc151c01730543005cc14fc0173053b005cc14dc01730463005cc11840173045f005cc174c01730a33005cc05b40173018b005cc064c01730195005cc066c017301a1005cc1ebc017308e3005cc32d40173002b005cc225c01730aed005cc15640173015f005cc14440173079b005cc1024114d00b781b3802de090e00b7805b8096200c306410030c14cc00c306370030c2b9400c305350030c14e400c3053d0030c284c00c30c0d0030c2a2c00c304ab0030c0dc400c305530030c0dbc00c305410030c151400c308090030c1e8c00c305a10030c28f400c304970030c126c00c303610030c0dd400c300830030c291400c300090030c2a9400c30a2d0030c201400c300690030c054400c308370030c19f400c301370030c01840c3100b78320802de0a6600b7831b802de15ca00b7829a802de0a7200b7829e802de06de00b7803d802de142600b78606802de151600b781b3802de090e00b7851e802de0f4200b782a0802de0a8a00b78172802de041e00b7810a802de145a00b781b0802de09de00b785fd802de00d200b78522802de0012093a8040c0b34010300050040c0d9c010304870040c004c0103036f0040c01ec010307a10040c303401030ae50040c14d4010305390040c14f40103046b0040c11a4010305eb0040c123c010302350040c08c4010307590040c0144010302df0040c13bc01030bfb0040c0d84010306390040c0dd4010304290040c30941245007b8572801ee0a6a007b829c801ee0a7a007b82a0801ee0a8a007b8404801ee0fc6007b81b3801ee0c6e007b82a3801ee0a86007b829f801ee0a76007b829b801ee09b6007b82a5801ee0a9a007b82a8801ee0c6a007b831e801ee0b4e007b823d801ee17de007b8247801ee0aaa007b8452801ee15de007b841a801ee1156007b803d80206152e008183ac8020604b20081816b8020609de00818107802060c8e0081840e80206080e008181b08020618d6008181978020606ea00818004802060986008185288020617f600818437802060962008181b4802060516066a803dc18d400f70555003dc18f400f704ab003dc2c8400f702c505154004e15ca0013829a8004e0a720013829e8004e0a82001382a28004e1012001383f18004e000a001381b38004e0026007b82a8801ee0c6a007b82d3801ee091e007b846581552002700050009c0d9c0027021d0009c0a7c0027045f0009c1294002703170009c1e84002705c70009c2dcc002700790009c293c002709790009401e606ea00798182801e615ca0079829a801e60a720079829e801e60a82007982a2801e6101200798316801e606e200798255801e6062600798161801e6058e007982cc801e60572007981b9801e600aa007981b6801e606ca00798026801e613320079811a828ea009b041f003c4004e062e0013814f8004e000a001381b38004e043a0013822f8004e094a001383d08004e0b8e001385b98004e06ea001385728004e0a6a0013829c8004e0a7a0013826d8004e06c2001382148004e0026004d857780136009a007b8189801ee0586007b8163801ee06e6007b81b6801ee00aa007b81b2801ee00f2007b84cc801ee046a0a3a803cc116c00f30c0d003cc296400f3016d003cc02c400f30875003cc28bc18650055811b82932009b07a10026c1e8c009b0c0d0026c2b94009b05350026c14e4009b053d0026c1504009b05450026c2024009b04ab0026c0dc4009b05530026c136c009b0aef0026c166c009b0a590026c0c5c009b029f0026c0014009b03670026c0874009b045f0026c1294009b05c70026c2dcc009b03750026c290c009b066f0026c2b7c009b03730026c0c0c009b02ff0026c013400ab0365002ac08dc1499004d822d801360346004d861d8013611fe004d8175828ea00270ae50009c18dc002705470009c150c0027053f0009c14ec00270c6b0009c0d84002704ef0009c0c5c0027045f0009c1294002707a10009c171c002705350009c14e40027053d0009c284c00270c0d0009c0014002703670009c0874002706410009c14cc002705370009c12ac002704630009c118400270bef0009c08ec002702b90009c2a9c00270adf0009c1e34002700a90009c0c0c002702ff0009c0b5c002708ab0009c30bc00270a310009c01ec0027090b0009c329c00270af10009c01a411b10005831b800160a8e000582a1800160a7e0005829d800160a6e0005826d800160956000582318001608c20005822f800160c3a000580068001600ca0005818a80016062e00058606800160632000580098001609de000580268001600aa00058002801e606e6007983d4801e615ca00798320801e606e2007983d1801e60f42007982f0801e617de0079829a801e60a66007982a9801e60a720079829e801e60a8200798509801e60a8a00798404801e6010200798062801e6026a007980aa801e6009200798576801e600f200b78043802de06de00b7815b802de010a00b781b0802de015200b78455802de14620ca68054c0c5c0153045f0054c1294015305c70054c072c0153021f0054c278c17350087851e8021e0b420087809e81b7a010b02a10042c117c010b04a50042c0adc010b05c705c3401e609b600798009801e6009a0079802a801e6000a0079830e801e6001a00798606801e6062a0079818b801e60632007981b9801e60bc200798572801e60a6a0079829c801e60a7a00798032801e601020079809a801e6009200798576801e60f5200798150801e60f4200798277801e608be00798252801e617be0079803c80216056e008582e380216170e0af48040c136c010300bf0040c13a4010304190040c1084010309ed0040c014415e9) (ReplayFast.packedGroup 3 0x81808b80206021e0081840280206112e008185988020602ea008180cd81baa00c300050030c0d9c00c304870030c12ac00c303710030c154c00c300130030c0dbc00c30ae50030c14d400c305390030c14f400c305410030c151400c308090030c01ec00c30c0d0030c1e8c00c305a10030c18dc00c30a3d0030c1e8400c303170030c151c00c305430030c14fc00c3053b0030c14dc00c304db0030c229400c300810030c266400c3041d0030c0184016f00b7005ec0bac017b023b005ec08dc017b0aef005ec2964017b00b9005ec0dd4017b00bb005ec0db4017b0b2b005ec06b4017b0993005ec0c34017b019b0375402ee098600bb8254802ee094e00bb822f802ee094a00bb852f802ee0946))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81824c802060956008181b8802060aa600818572802060a6a0081829c802060a7a008182a0802060a8a008184048020600f600818606802060f46008182d080206147a008183cf8020609b60081817580206046a0081811d80206046e00818105802061332008185778020606ca0081812b8020614b2008180f38020606da008180d6802061732) (ReplayFast.packedGroup 1 0x2060c6e008182a3802060a860081829f802060a760081829b8020606ce008185c980206114e))))
def a14 : List (Nat × Nat) := [(2,0xcf057824c08201e), (9,0x1e20cf057827812601e), (38,0x197438a0e004982000fe07d03c8184076037), (42,0x7141fc0f806082dc15e093), (48,0x2000f906782bc13c09c049808003c011), (60,0x1c508083f01e20c1057827812601e), (61,0x71015e09e04981c408001e), (64,0x40017e0b8057827813a093038810004001e), (66,0xff07883901c20cf06282bc15a093), (67,0x7563819ac0cba1c50b802000f2071032013c060029), (84,0x7142000f1072033c16c0af05602a0126091), (92,0x38a0fe07c83c01820b604f024c0fa03e01d808003c01d), (93,0x8003f81fa0f9072038418a0bc05d02e016c093)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61829c801860a7a006182a0801860a8a0061840480186000a0061803d80186181a006183d1801860b42006183d0801860f3e006181b38018609b6006181898018600c200bd815d802f6058200bd8577802f600aa00bd81ba802f614b200bd81b2802f6017a00bf80cf802fe131e00bf8298802fe05d60a3a805ec00dc017b0373005ec0014017b0367005ec0184017b02c1005ec0dd4017b045b005ec129c017b02bb005ec004c017b036f005ec01ec017b0055005ec1d04017b0365005ec136c017b0aef005ec0c4c017b04ab005ec1e84017b0ad5005ec1e8c017b0ae5005ec14d4017b0539005ec14f4017b0541005ec1514017b0809005ec0dc4017b0553005ec16e4017b0629005ec213c017b0917005ec04f4017b09e702774018606260061801b801860026006181b7801860c6e00618572801860a6a0061829c801860a7a006180028018600f60061860680186147a0061818b8018606ce006182a3801860a860061829f801860a760061829b8018606da006180568018600c200bd8024802f605ae00bd84a7802f6114e00bd8627802f6154200bd824c802f605ea050a8030c0db400c303130030c0dcc00c307a10030c1e8c00c3079f0030c0dbc00c30ae50030c14d400c305390030c14f400c305410030c151400c308090030c12ac00c303710030c154c00c306370030c066c00c301690030c060400c30061005ec2fbc017b02b3005ec0d94017b0375005ec102c017b045b005ec2314017b08c9005ec18a4017b0897005ec2d4c1009006181898018606e6006182558018606e2006182a98018606de00618572801860a6a0061829c801860a7a006182a0801860a8a0061840480186181a006183d1801860b420061826d8018615de0061802a801860d66006181b28018609360a18801bc12ac006f0371001bc154c006f0013001bc0dbc006f0ae5001bc14d4006f0539001bc14f4006f0541001bc1514006f0809001bc0014006f007b001bc3034006f07a3001bc1684006f0637001bc28f4006f07a1001bc1e7c006f07e3001bc0d9c006f0547001bc150c006f053f001bc14ec006f0537001bc136c006f030b001bc121c006f00370030c0c4c00c302bf0030c16a400c302b50030c0b1400c30aef0030c32bc00c3036d0030c0184017b08a5005ec31fc017b00b9005ec02fc017b019b005ec3214017b02eb005ec02f4147500bf82a0802fe0a8a00bf831b802fe0a8e00bf82a1802fe0a7e00bf829d802fe0a6e00bf865a802fe0dfe00bf8627802fe05e604de805ec05b4017b046b005ec119c017b0531005ec1c1c017b0365005ec0c24045100b98189802e60a8200b982a2802e6101200b9816b802e6049600b9865a802e6147600b98097802e6033600b980c0802e602da00b98471802e6104a00b98383802e602ba08968030c0db400c30caf0030c136c00c30aef0030c0c4c00c304ab0030c0dc400c305530030c2b9400c305350030c14e400c3053d0030c150400c305450030c202400c30c0d0030c1e8c00c305a10030c18dc00c30a3d0030c284c00c306410030c14cc00c305470030c150c00c3053f0030c14ec00c305370030c2e4c00c304990030c2d1400c308a70030c188c00c306010030c22ac00c30cb50030c092c00c30a8b0030c066c00c3012b0030c28ec00c305310030c25ec00c30a230277400de000a003781b3800de090e0037831b800de0a8e003782a1800de0a7e0037829d800de0a6e00378030800de11560037810d800de006e00b9824c802e603ca0256801bc0014006f0367001bc18dc006f0547001bc150c006f053f001bc14ec006f0537001bc0184006f08ab001bc086c006f01cb001bc121c006f04ab001bc004c006f036f001bc01ec006f07a1001bc2b54006f0371001bc154c006f0ae5001bc14d4006f0539001bc14f4006f0541001bc1514006f0809001bc3034006f07a3001bc1684006f0a3d001bc1e7c006f04db001bc2294006f0037005cc02e4017b01e9005ec07b4017b08a7005ec319c017b036d005ec02b4017b00bd005fc1654017f02eb005fc08d4017f023b005fc08dc017f0999005fc2bbc017f0365005fc06b4017f0b99005fc2084017f0117005fc225c017f0805005fc0474017f0827005fc05d4017f00ed005fc00b40eed00bd81b6802f6095600bd81b8802f60aa600bd81b7802f615ca00bd829a802f60a7200bd829e802f60a8200bd82a2802f6101200bd8606802f60f4600bd82d0802f60c6e00bd851e802f6092e00bd8124802f6093600bd81b0802f606ea00bd863f802f6148a00bd80d9802f6154200bd8544802f602ae00bd85ae8201201730367005cc121c01730037005cc0dbc0173007b005cc1e3401730257005cc0bac01730235005cc08ec01730237005cc126c01730999005cc02e406e900378255800de06e2003782a9800de06de00378572800de0a6a0037829c800de0a7a003782a0800de0a8a00378404800de00f600378606800de0f46003782d0800de0f42003783cf800de06ce0037826d800de05ae003783c6800de04ae00378175800de046a0037811d800de046e00378174800de092e0037824d800de133200378577800de06ca003781b0800de06ea00378522800de0ba600378519800de02da003780ca800de0342003783d7800de006e069e8030c001400c303670030c121c00c306370030c151c00c305430030c14fc00c3053b0030c14dc00c302cd0030c0184017b02d7005ec02dc017b0c51005ec1444145500b7824c802de12d200b781078095a00c300050030c0d9c00c304870030c12ac00c303710030c154c00c300130030c0dbc00c30ae50030c14d400c305390030c14f400c305410030c151400c308090030c01ec00c30c0d0030c1e8c00c305a10030c1e8400c306370030c151c00c305430030c14fc00c3053b0030c14dc00c30061005bc2e4c016f0499005bc229c016f0081005bc0964016f0945005bc0b94016f020f005bc0854016f036d005bc0d84016f0bfb005bc02b4016f0b81005bc06cc06e9) (ReplayFast.packedGroup 3 0x30d0060c1cd4018308f30060c17ac01830051057a402fe06e600bf822d802fe095600bf81b8802fe0aa600bf8572802fe0a6a00bf829c802fe0a7a00bf82a0802fe0a8a00bf8404802fe181a00bf83d1802fe0b4200bf831b802fe147a00bf83d0802fe06ce00bf82a3802fe0a8600bf829f802fe0a7600bf829b802fe09b600bf8253802fe02d600bf80b4802fe030a00bf8486802fe05ca00bf83c6802fe05ae00bf85e2802fe15da00bf8149802fe03ce00bf8330802fe0cc600bf8452802fe061a00bf839c802fe085600bf817e82c32017b0c0d005ec2964017b0a19005ec14c4017b048f04cc40186006e006181b9801860956006181b8801860aa6006180098018606de00618572801860a6a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x610060c12ac018300130060c0dbc0183007b0060c1e8401830ad50060c0dc4018305530060c2b94018305350060c14e40183053d0060c1504018305450060c202401830c0d0060c1e8c018305a10060c18dc01830a3d0060c151c018305430060c14fc0183053b0060c14dc018304db0060c12a401830b750060c0a4c018308ab0060c19840183) (ReplayFast.packedGroup 0 0x60c0014018303670060c08ec018300370060c0dcc0183045b0060c0c3c0183))))
def a15 : List (Nat × Nat) := [(27,0x1f20cf057827812601e), (48,0x2020cf057827812601e), (91,0x10006082e015e0a004e824c120040), (92,0xeac65d0e284041fc0fc060828412607f03e81c40dc06102f01700a801d), (94,0x32e87142fc0c104982000fe07d03c81c40dc037), (95,0xe285e42000ff07c03b819e0be05b027812608003e81c408001e), (96,0x1fe0ea070833c15e09e04982000fa01e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53f0009c14ec002705370009c136c002704630009c11840027045f0009c2b94002706410009c0d9c002705350009c14cc002705390009c14f4002705410009c1514002708090009c18b400270013000ec0dbc003b007b000ec3034003b07a1000ec284c003b0a3d000ec00dc003b0373000ec0184003b00bd000ec0d94003b040b000ec00ac003b01a9000ec06c4003b01b7000ec1ec4003b0375000ec2bb4003b023b000ec126c003b0b41000ec2dd4003b0293000ec1944003b0bcd000ec0314003b08ab000ec239c003b04ef000ec2a2c003b08a7000ec319c003b0c51000ec0224003b0003000ec207c003b0c43000ec00740ab1002b8002800ae06ce002b8009800ae06de002b803d800ae006e002b805e800ae06ca002b8030800ae06e6002b8255800ae06e2002b82a9800ae15ca002b829a800ae0a72002b829e800ae0a82002b82a2800ae1012002b8606800ae0f46002b82d0800ae0c6e002b851e800ae0f42002b8316800ae00ce002b80cd800ae033a002b80cf800ae0056008183d8802060476008180568020608b600818486802060c5200818172802060c32008183c68020606020081816b802060182008185e280db2005700050015c0d9c005700130015c0dbc0057007b0015c00dc005700bd0015c0d94005700670015c06840057019f0015c0dcc0057040b0015c2b94005705350015c14e40057053d0015c1504005705450015c2024005704ab0015c0dc4005705530015c05640057002b0040c123c0103049b0040c26640103088101ba400ae000a002b81b3800ae0026002b81b7800ae00f6002b801b800ae017a002b81b2800ae06e6002b80ac800ae00ce002b80cf800ae0336002b80ca800ae0326002b80c5800ae0816002b8030800ae00560081806280206018e008182778020606ea0081809e817a2005703650015c05640057040b0015c18dc00570ae50015c14d4005705390015c14f40057007b0015c284c005707a30015c3034005705410015c1514005706410015c14cc005703670015c151c005705430015c14fc0057053b0015c14dc005704db0015c118c005704610015c117c005702eb0015c08d40057020b0015c2664005703f70015c274c0057079b0015c1564005700c90015c13bc005704830015c095c005702d70015c020400570bc50015c229400570aed0015c10740057002b0065c07ac01970b170065c319c0d9d00c984cc8032607ee00c9809e8032600b600c98427803260c3200c9820081e62018f00050063c0d9c018f00130063c0dbc018f007b0063c00dc018f00bd0063c0d94018f00670063c067c018f019d0063c063c018f00610063c0dcc018f04ab0063c0dc4018f05530063c2b94018f05350063c14e4018f053d0063c1504018f05450063c2024018f0c0d0063c1e8c018f05a10063c18dc018f0a3d0063c0c54018f05470063c150c018f053f0063c14ec018f05370063c136c018f00c50063c13bc018f013d0063c28e4018f084f0063c1b84018f097d0063c0b94018f00890063c0c1c018f03030063c2bd4018f08ab0063c1ac4018f01cb0063c1d54018f09430063c28dc0bfd00bd85f78015200cf00370033c0dcc00cf04ab0033c0dc400cf05530033c004c00cf036f0033c2b9400cf05350033c14e400cf053d0033c150400cf05450033c202400cf00050033c01ec00cf0c0d0033c1e8c00cf05a10033c0d9c00cf04db0033c019c017b0375005ec126c017b00ad005ec2bbc017b0a59050c402b6000a00ad81b3802b606ea00ad824d802b6006e00ad81b9802b6081600ad8030802b6002600ad81b7802b60c6e00ad8572802b60a6a00ad829c802b60a7a00ad803d802b6181a00ad851e802b6142600ad83d1802b60a8200ad82a2802b6101200ad8255802b606e200ad82a9802b60c8200ad8299802b60a8e00ad82a1802b60a7e00ad829d802b60a6e00ad826d802b6047600ad859e802b6018a00ad8277802b6017e00ad857a802b6041e00ad83c6802b604b200ad816b802b6090a00ad8453802b6015a00bd8576802f616ea00bd8455802f6151600bd8044802f612f600bd80a882602015b06370056c151c015b05430056c14fc015b053b0056c14dc015b00050056c0d9c015b00610056c126c015b023b0056c083c015b02590056c1214015b08a70056c1e34015b02d70056c00dc015b03730056c004c015b036f0056c0314015b04ef0056c04f4015b04ab0056c0dc4015b05530056c2b94015b05350056c14e4015b053d0056c1504015b05450056c2024015b007b0056c3034015b07a30056c1684015b07a10056c159c015b0a3d0056c02b4017b00bd0063c0c1c018f0c610063c2f14018f055d0063c055c018f08fd0063c1b84018f0141040240316090600c5810a80962017f040b005fc1504017f0545005fc2024017f0c0d005fc1684017f0637005fc28f4017f007d005fc0fd4017f013d005fc2604017f0c3f005fc054c017f005b005fc21440c3100bd831b802f615ca00bd829a802f60a7200bd829e802f600f600bd8606802f6147a00bd81b3802f60a8e00bd82a1802f60a7e00bd829d802f60a6e00bd8107802f612ee00bd83c6802f604b200bd8277802f605ae00bd8242802f6027a00bd8453802f6023208768033c00dc00cf03730033c102c00cf00050033c004c00cf036f0033c01ec00cf05f50033c018400cf04ab0033c1e8400cf0ad50033c0dc400cf05530033c2b9400cf05350033c14e400cf053d0033c150400cf05450033c202400cf0c0d0033c1e8c00cf05a10033c18dc00cf0a3d0033c1e7c00cf062d0033c0d9c00cf05470033c150c00cf053f0033c14ec00cf030f0033c116c00cf00bd0033c1ec400cf023b0033c02fc00cf06290033c208c00cf06190033c0c0400cf00c10033c0db400cf08c90033c231400cf03690033c201400cf08970033c134c00cf01230033c03bc00cf0b530033c05bc00cf06570033c060c00cf017f0033c1dec00cf090d0033c1b8400cf06f30033c0b7c00cf013d0033c019c1269) (ReplayFast.packedGroup 4 0x18608c20061822f8018603c6006180ef80186047200618062801860cb20061827780186181a0061852480186062e0061818a80186060a0061800e8018608ce00618234801860d0e0061817b8018603b20061816b8018609520061825380186094a0061801580186017a006183498018600c20067823a8019e05ce006781288019e0a360067816d8019e0e7a006782578019e096e0067833d8019e0946006782f68019e0e6e006784078019e0c720067801b8019e16760067809e8019e00ce007b848d801ee0296007b806c80f0200cf08c10033c30fc00cf03f501c240186017a006180628018609de006186068018614920061818b80186060a0061800e8018608d6006182328018604b20061817280186041e0061826e8018608f20061818380186006e006180308019e0c5a006783d88019e0296006785618019e033a006780ab8019e14320b908030c04f400c304150030c303400c30a490030c12a400c304a50030c129c00c307cd0030c202400c3056f0030c1f3c00c308770030c246c00c301190030c2b0c00c303450030c0cd400c3016b0427400de181a0037818a800de0aaa00378193800de0682003781ad800de071a003783f1800de082600378213800de108e0037848c800de101208028015c121c17f5001d8189800760baa001d827f800760ba2001d818b80076090e001d824d800760a3e001d806282fea002700050009c18dc002705470009c150c0027))
def a16 : List (Nat × Nat) := [(9,0xcf057827812601e), (14,0xfe07803801820be057824c102040), (21,0xfd07c83901820be05782a0126040), (27,0xe283e015809c04c024c12007803880c0052020), (48,0x38a10007f03f41dc0e4070034018c0c105e02bc14209f04982380e2040), (94,0x38a0f806082dc15e093), (95,0x3ab197438a09304001e40e206401d80dc05a029), (98,0x4001820be05e02bc152040)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x253005cc0c5c0173051f005cc0b5c01730637005cc151c017304ab005cc02e4019b0ae30066c0d64019b035d0066c14d4019b05530066c23a4019b08670066c14e4019b03530066c14f4019b04d30066c1504019b0a410066c155c019b05450066c2da4019b08c10066c0d24019b09310277402e6147600b98606802e605ae00b98182802e6095600b981f7802e6083a00b984c5802e6019600b980b6802e6024e00b9805c8033611da00cd822b8154a019706450065c0f240197062d0065c134c019708090065c0efc01970b6d0555402e6181a00b980a5802e6147600b98524802e604a600b9816b802e608d600b98233802e611d200b980b6802e6120200b9805c8032e11da00cb829e8032e061208428060c0c14018302d70060c01ec01830c0d0060c2924018306370060c151c018305430060c14fc0183053b0060c14dc018304ab0060c0d1401830aeb0060c0cfc01830af10060c0cec018303430060c052c018305350060c154c018301270060c23a4018305390060c02e40a790003816d8000e060a0003803d8000e181a000385248000e062e0003828f8000e062a0003815f8000e017a000380608000e018e000382f58000e000600cb81a28032e066a00cb80a58032e081600cb850c8032e016200cb80c98274a000704a50001c129c000706930001c0b6c000704170001c032c000701190001c000c019b07010066c0cac019b05f10066c066c019b014b050c4032e09b600cb85738032e074600cb80a58032e143200cb80588032e032609d28001c105c000704ab0001c032c0007091d0001c2b4c000701f10001c13bc000700030066c04f4120900cb808c8032e082e00cb82318032e08c200cb83268032e095e00cb81808032e098200cb825f8032e0e7a00cb806580336060e00cd843b803360e6200cd822382732019707010065c05a40197046b0065c1194019704790065c1a64019701f70065c07d4019702f50065c19ec01970b490065c0fbc0197041d0065c2aac019704cf0065c0024070900c7828f8031e095600c782358031e08ca00c785e88031e180a00c780288031e055200c785698031e08f200c780f881372018302bf0060c02f40183030f0060c16a4018303cf0060c0c9c018303410060c0d6c018303a90060c1f8c018303ef0060c1024018308090060c2aac018308030060c2a240183098b0060c0e340183041d0028401ee0956007b831a801ee0c8e007b8623801ee0682007b815f820c200c300050030c004c00c304ed0030c0c1400c309650030c08e400c3001d0030c119c00c304690030c073400c306870030c0bdc00c309850030c077c00c301e30030c0b5c00c306370030c151c00c305430030c14fc00c3053b0030c14dc00c304a50030c018400f7054b003dc153400f7054f003dc154400f70635003dc191c00f70c6f003dc02c400f7047b003dc123c00f70759003dc0d0400f7033b003dc22a400f7081d003dc185400f7010b003dc20c400f7002b003dc130c00f70a51003dc147400f70833003dc21c400f7066b003dc0c2400f7030d003dc0bcc0999006180028018600260061827680186060a006184b28018604720061800e8018608ce0061823480186039a006183438018605ee006184c28018603b2006180ef8018603c60061823080186062e006186068018604ee006181388018604e6006181368018600f6006180628018600c200c18256803060a3e00c1823d8030604a200c1839e8146a00f702d7003dc12a400f70463003dc129400f70497003dc123c00f7049b003dc093400f7050d003dc266400f70589003dc16d400f7064d003dc12fc00f706a1003dc01ec0183032b0060c0c8c018303290060c219c0641007b8606801ee1492007b826d801ee00f600c185738030606aa00c181c48030607a200c181e180306029600c180418204200f700c1003dc01ec018f03430063c0e3c018f035d0063c2a240791007b8433801ee06a6007b819c801ee155a03868030c303400c30a490030c0c1400c302390030c007400c304670030c11a400c306870030c0bdc00c301d90030c077c00c301e30030c0b5c00c304a90030c129400c304a70030c1f3400c307f50030c12ac00c300c50030c13bc00c30061003dc28ec00f7007b0063c0204018f00ad0063c031c019704870065c11ec019703d90065c31c4019703cf0065c0d6c019703a90065c052c0197012704804031e147600c780628031e09de00c786068031e149200c7818b8031e060a00c7800e8031e09b600c782358031e08ca00c7812c8031e041e00c7826e8031e08f200c781838031e019200c780638032e15ce00cb81c48032e029600cb80b6823ca018f0c0d0063c031c018100c9860680326062a00c981a1803260c8a00c981c78032606ba00c98209803260c5a00c9820d80326108e00c9848c80326101208028063c3034018f014b0063c107c018f016d0063c2384018f08f30063c0ccc018f03870063c0d24018f03ef0063c104c018f04d30063c2aac070900c1825480306094a00c18253803060f9a00c183fa8030609b600c185748030606be00c181c880306155a08b08056c28ec015b0c0d0056c2924015b02d70056c18dc015b05470056c150c015b053f0056c11ac015b04670056c1894015b032b0056c0c9c015b03230056c0c74015b03290056c14d4015b014b0056c121c015b01270056c05b4015b09010056c23b4015b05770056c0c240451008181728020601120081812c80206090e0326803dc118400f7045f003dc196400f704ef003dc303400f70a49003dc0c5c00f702d7003dc129c00f704a5003dc0c2c00f700bd003dc1a4c00f70b97003dc146c00f702db003dc1cf400f704b7003dc19ec00f704a3003dc0bbc00f7007b0040c02240103031b0040c0c8c010308fd018f401ee09de007b820a801ee181a007b8524801ee062a007b859d801ee00ce007b80a5801ee1586007b8460801ee02ae007b81dd801ee1006007b849e80efa00cf04db0033c2b9c00cf0ae90033c2cdc0781) (ReplayFast.packedGroup 3 0xcd84c58033616da00cd85558200a01730305005cc1acc01730a3b005cc093c01730253005cc0c5c0173051f005cc0b5c017300b90066c0d54019b03d10066c0fbc019b016d0066c0334019f01450067c2344019f01290067c05e40d3d00cd81bd803360f5600cd82a2803360a8200cd829e803360a7200cd829a8033615b600cd8299803360f9e00cd825580336079a00cd82a98033607a200cd825480336094a00cd8253803360f9a00cd82b780336181a00cd80a580336062e00cd818a80336060a00cd82318033608c200cd822f80336078600cd840180336118200cd84068033609de00cd80418033612620388805cc30340173014b005cc0c14017306b3005cc28ec01730a49005cc093c0173))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x380f18000e03be000380ec8000e0d0e0003817b8000e003a000380308000e04aa000381298000e049e0003803d8000e181a0003813b8000e04e6000381368000e0a36000382da8000e05b600038001802b6147600ad8359802b6061600ad8056802e6018200b9805c803360f6200cd85738033606be00cd83168033607de00cd820e803361012) (ReplayFast.packedGroup 1 0x381828000e0026000380e68000e09da000380028000e09b6000382338000e08d2000384b28000e130a0003811c8000e05ae))))
def a17 : List (Nat × Nat) := [(1,0x19e0c1057824c0e201e), (51,0x7f038019009804982000fc07902f00a4040011), (61,0x1c408083f81e00e00608260126020), (64,0x4001820be05e024c1200780388100062029), (99,0x8083f81fa0c506082f81780b8057829c12603a), (100,0x1c507e02b013809804981f00e203b01800a4040011), (101,0x7141fc0fc078030412608003e01840bc04c0100064028011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3982e5800e615a600398301800e605b20039817d800e608de003982cf800e6070600398417800e609de00398551800e60012003980c7800e6160a003983c482822001700050005c000c001703790005c18dc001705470005c150c001705710005c14e4001705350005c2b6c001705330005c2fac0017034f0005c004c001704ed0005c0edc001707c50005c0c1400170c0d0005c175c00170a130005c28f400170a590005c0184001700390005c1fa400170ccb0005c193c00170cd50005c01fc001702d70005c0bac001702410005c22b40017039d0005c0cdc001709990005c2a2c0017041d0005c027c0017000b0041c14041441000b85f58002e069e000b81f78002e06f2000b831b8002e0a8e000b82a18002e0ae2000b829c8002e0a6a000b856d8002e0a66000b82558002e0986000b80058020e12da008386218020e05ca008380448020e010600b98277802e618e603828005c2fac0017034f0005c136c0017000b005cc00240173089b005cc0e0c0173028d0363402b607de00ad8231802b608c200ad822f802b6025e00ad8096802b611a600ad838981562013f07c5004fc1504013f0545004fc2024013f04ab004fc0ec4013f0553004fc0edc013f03b5004fc2b84013f096701d9400e6000600398002800e60bae003983e2800e60a82003982a2800e61012003982ec800e60ace00398606800e6002600398276800e6076e0039852c800e60956003981d8800e60aa6003985f5800e6069e00398234800e6075e003980d6800e60072009f804f802b6133200ad8120802b6130e00ad8028802b6015a00b981c1802e6076a00b9863f802e6028e00b9865a802e616ae00b980c081a7a013f03b7004fc0ebc013f01ad004fc3034013f014b004fc1f14013f0a59004fc18dc013f0a3d004fc2584013f0541004fc1514013f0beb004fc0d3c013f00cd004fc0cdc013f03ef004fc0304013f002d004fc0e74013f0897004fc091c013f07f7004fc027c017300b90067c0604019f03b30067c0ed4019f0c7f03b040336076e00cd80d6803360c6e00cd82a3803360a8600cd82558033608ce00cd80668033e073a00cf81238033e18b600cf823f8033e09d600cf80568033e12ea00cf8570822b2019b03b70066c06b4019b0c0d0066c052c019b07c50066c2964019b05d90066c1504019b05450066c18dc019b05470066c150c019b00b10066c2e64019b02f30066c033c019b048d0066c033401a706530069c02b401a70ae104564033e035a00cf86068033e029600cf83e28033e14b200cf81d98033e009200cf80cd8219200730005001cc004c007304ed001cc000c007303b7001cc0ebc007301ad001cc0184007305d7001cc1f1400730541001cc151400730809001cc176400730567001cc30340073014b001cc296400730637001cc28f400730379001cc151c00730543001cc15c400730539001cc14d400730adb001cc14cc007304ab001cc0ec400730553001cc2fac0073034f001cc0c14007302d7001cc013c007300390067c012c019f09870067c2054019f03370067c0bac019f02470067c0904019f039d0067c2664019f00cf0069c0ed401a7004d0069c1fc401a703b30069c066c01a7048d0069c1bfc01a702f303294033e073a00cf82338033e08ca00cf82638033e095600cf81d88033e0aa600cf81db8033e094e00cf85108033e098600cf82468033e19b600cf83298033e109a00cf81798033e095e00cf837f8033e0aba00cf80cd81fca00c300050030c004c00c304ed0030c000c00c303b70030c303400c3014b0030c1f1400c30a590030c18dc00c30a3d0030c176400c303790030c151c00c305430030c15c400c305390030c14d400c30adb0030c14cc00c305410030c151400c30beb0030c0d3c00c303050030c0c4c00c300610067c2884019f02bd0067c0ebc019f00ad0067c261c019f02eb0067c091c019f02410067c0e74019f09990067c0334019f004f0067c00e4019f004b0067c2054019f03370067c1234019f06530067c0bcc019f06ff0067c066c019f07f30067c20ac0c3100cd860680336029600cd83e28033614b200cd831b80336147a00cd84b0803360bb200cd82a0803360a8a00cd85f580336069e00cd82338033608ca00cd85cc8033605e600cd806080336066e00cd8246817ca018303ef0060c20840183002d044b402b6181a00ad83e2802b614b200ad831b802b6147a00ad84b0802b606f200ad82a3802b60a8600ad82b8802b60a7200ad829a802b615b600ad8299802b60a8200ad82a2802b617d600ad81a7802b605ae00ad805680306102a00c180ee80306066e00c181f780306017200c1812380306048200c181ce80306133200c1841080306005a0896805cc2fac0173034f005cc0fbc01730305005cc2884017305d7005cc1f1401730541005cc151401730809005cc176401730567005cc30340173014b005cc296401730637005cc28f401730961005cc12ac017303b1005cc154c0173046b005cc11a40173009f005cc266401730cc7005cc2f4401730051005cc125401730231005cc08040173039d005cc0c3401730383005cc0b7c0173055d005cc208401730a89005cc050c01730897005cc2014017300f1005cc1de40e45009f85f58027e069e009f81f78027e181a009f83e28027e14b2009f831b8027e12c2009f82eb8027e0bb2009f82a08027e0a8a009f84048027e0956009f81d88027e0aa6009f82a38027e0a86009f82b88027e005a009f844b8027e0fee009f84108027e0336009f81ce8027e1912009f85058027e122e009f81848027e1026009f804f81c1a005b041d0016c0484005b002d055a402b6060a00ad8510802b60c6e00ad83e2802b6181a00ad851e802b6142600ad82eb802b606f200ad82a3802b60a8600ad82b8802b60a7200ad829a802b615b600ad8299802b617d600ad81a7802b6095600ad8545802b6132600ad8095802b6145a00ad8172802b6011200ad8041802b609de00ad863980e0a00c304ed0030c32340d69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x39818b800e6000600398231800e608c20039822f800e6099200398252800e60bae003982e3800e60a82003982a2800e61012003982ec800e60ace0039814f800e60956003981d8800e60aa6003985f5800e6069e00398009800e609da0039858c800e616260039842d800e6170e00398172800e60432003981c1800e6145a00398277800e6084e00398004800e618ba00398034800e607ea003982ac800e60dee00398416800e600c60039860081572001700030005c118c001704610005c117c001700050005c13240017029f0005c004c001701cd0005c18dc001705470005c150c001704db0005c152c0017054d0005c153c001705510005c18d400170b290005c1d3c001703b30005c261c001702f70005c20d4001706150005c1204001702d70005c1924001708ad0005c310400170b190005c185c001705cb0005c21c4001706130005c08b40017076d0005c089c0b65000380098000e039a000382768000e000a0003831b8000e0a8e000382a18000e0a7e0003829d8000e09b6000382558000e060a000380018002e0f8a000b81db8002e17d6000b81d88002e069e000b82a08002e0aa6000b82a28002e1012000b81ee8002e0016003982a5800e60a9a003982a7800e60aa20039831a800e60baa00398594800e60e9e003982fe800e6083a003981d9800e6130e0039817b800e6075e0039841a800e60c2a00398240800e605ae00398324800e6115a00398620800e602160039830b800e6092a) (ReplayFast.packedGroup 1 0x398002800e606f20039831b800e60a8e003982a1800e60ae20039829c800e60a6a0039856d800e60a66003983e2800e6001600398509800e6181a00398545800e61462))))
def a18 : List (Nat × Nat) := [(1,0xcf057824c0e201e), (5,0x3880cf06002bc12601e), (22,0x8003081780b605001d808003a014), (28,0x1fa0f9067830015e09301b808003c011), (86,0xafc16104980ec06e02000e8064022004), (96,0x357824c10006102f01500a003b01b808003a019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7590005c00ac15910009844a800260a8a000982a0800260a7a000984e38002609520009825280026094e000983e6800260fea0009845780026016a0009805980026182e000981d28002614760009801580152000b03250002c2254000b05450002c1504000b053d0002c14e4000b05350002c2e74000b0ae30002c11ac000b04690002c2664000b00510002c123c000b07590002c08c4000b038b0002c13bc000b02df0002c109c000b00090002c18e4000b03f504814000e05c6000382338000e08d2000380028000e0026000382768000e039a000380018002e0016004b84b28012e130a004b811c8012e05ae004b80f18012e03be004b80ec8012e0d0e004b817b8012e00960061844a8018607960061819e80186064a0061800e8018606ae0061832380186181a0061854c8018600c200698401801a61512006984c5801a607160069820e8014200c308950030c30dc00c306470030c303400c30a990030c15a400c3012d0030c0fbc00c30aab0030c2a5400c3040903ff4012e0016004b80098012e130a004b80ef8012e05ae004b80018012e09da004b80028012e00960061830f8018618de0061840e818ca0097029f0025c004c009701cd0025c002c009702390025c08740097051b0025c312c009704670025c11a4009706870025c2614009704ed0025c11840097045f0025c1294009703170025c30340097026d0025c279400970b730025c28ec009705eb0025c00e4009700bd0025c012c00c302530030c093c00c30a690030c013c00c30b0f0030c081400c304bf0030c26fc09b9004f825b8013e03ee073c8025c002c0097021d0025c0c5c009700390025c02f40097029f0025c119c009704690025c004c009701cd0025c08e4009706870025c30340097026d0025c27940097051b0025c12ac009704630025c11840097045f0025c129400970a4f0025c2e1c00970adf0025c27240e79003981618290a001700030005c004c001704ed0005c0014001706370005c151c001705430005c12ac0017046b0005c119c001704630005c1184001704650005c117c001704a50005c15c400170beb0005c13240017029f0005c002c00730317001cc175c007305c7001cc00e40097039d0025c265c00970cd50025c091c009709870025c012c009f08ad0027c1afc009f047f0027c210c009f09750027c145c009f0b190027c2b84009f0b130027c2b4c009f029d0027c326c009f06810027c1d94009f02a5033c4012e0016004b86068012e000a004b83e28012e0c6e004b80098012e0072004b81ce8012e19aa004b81d78012e12de004b81238012e0a8e004b82a18012e0ae2004b84cb8012e062e004b80018012e08c6004b82308012e08be004b82648012e094a004b82eb8012e0b8e004b82768012e076e004b852c8012e053e004b85f58012e069e004b82558012e043e004b82758012e0a4e004b83108012e066e004b80f98012e15a6004b85488012e03fe004b825f8012e0626004b81c18012e161e004b82c88012e1512004b832d8012e05da0804801cc002c00730317001cc000c00730463001cc11840073045f001cc0014007304c9001cc1294007305d7001cc171c00730013001cc13b4007303b7001cc3034007307c5001cc150400730545001cc2024007304ab001cc0ec400730553001cc17640073059b001cc296400730379001cc18dc00730547001cc150c00730571001cc14e400730535001cc2b6c00730533001cc0a7c00730beb001cc0d3c007300390025c20540097064f0025c087c009703af0025c012c009f03b50027c31fc009f01a70027c013c00c305310030c018c00c301a10030c0ecc00c307d30030c0c0c0b21004f810f8013e1332004f812082d7a009700050025c004c009703790025c18dc009705470025c150c009705710025c14e4009705350025c2b6c009705330025c00e4009708150025c193c009703af0025c000c009704630025c11840097045f0025c13240097021f0025c002c009703170025c1294009705d70025c171c009704ed0025c0edc00970c0d0025c1f14009705410025c1514009708090025c12ac009703b10025c154c009705d90025c166c00970a590025c25840097029f0025c07340097085b0025c30d400970a650025c0ecc009701590025c012c009f00490027c0184009f019b0027c02c4131d004b810f8012e17d6004b81a78012e08c6004b816b8012e0096004f833a8013e066e004f80dd8013e037a004f84d78013e1392065a801cc002c00730005001cc2fac0073034f001cc004c007304ed001cc01a4007300390027c0b5c009f004f003fc1fa4075d006982eb801a60f8a006982a0801a60a8a00698404801a60bb2006982b3801a6076e00698606801a60956006981d8801a60aa6006982cd801a614b20069831b801a60a8e006982a1801a60ae200698234801a6076a00698570801a60766006982ee801a600c6006984cc801a60482006985ab801a616b60b588031c056400c7040b0031c02c400c7016d0031c2b3c00c705ad0031c2abc00c700eb0402400e6000a003981bc800e60c6e003982a3800e60a86003982b8800e60a720039829a800e615b600398299800e60f8a00398005800e6142600398606800e6151600398518800e6062e00398001800e608c600398230800e608be00398264800e6094a003982eb800e60b8e00398009800e609da003981db800e60a82003982a2800e6101200398255800e60762003982a9800e60bb2003982cd800e614b20039814f800e617d6003981a7800e60072006381d98018e0bba006380ac8018e00c2006380588018e0dda006380c38018e0336006385168018e1326006381728018e192a03ae8030c004c00c304ed0030c001400c303b30030c177400c3000b0030c175c00c303b70030c303400c307c50030c150400c305450030c202400c304ab0030c0ec400c305530030c176400c3059b0030c296400c309990030c090400c30ccb0030c2f4400c303af0030c0c3400c300490030c066c0e0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa350009c2664002708fb0009c00fc00270c6504014002e112a000b82a28002e0a82000b829e8002e0a72000b829a8002e173a000b85718002e07de000b80208002e181a000b84a58002e0f2a000b82998002e12e6000b83068002e0952000b82528002e094e000b83e68002e0fea000b84578002e0f9e000b83f58002e138e000b861b8002e190e000b864f8002e0012000b86618002e007e000b801e8002e0142000b80c68002e0016001386328004e17f2001384018004e0ada0013860c8004e0ac6001385258004e0612071e8005c12a4001704a50005c129c001707cd0005c1fd4001708af0005c12ac001709990005c28ec00170bd10005c0c34001706eb0005c132c001703130005c05840017) (ReplayFast.packedGroup 2 0x1704a50005c321c00170c0d0005c327c001702e30005c2254001707950005c0cf4001705450005c252c001705330005c1504001709730005c14f4001705390005c14d400170b9d0005c2b8c001700410005c0fbc0017000b0009c0bac002702350009c29840027))))
def a19 : List (Nat × Nat) := [(1,0x6782bc12601e), (2,0x100078030417c0af04982400e004902000e804000e), (4,0x7141fc0f006082f815e093038010007e01f), (5,0x38a0fe078030415e09804981c008001f), (28,0x3e41e20cf0628304160093), (39,0xe905b029c14a086), (49,0x1ac0cba1c504001fc0fa079037013c076037)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5770025c14f4009700410025c14d419890031831b800c60a8e003182a1800c60a7e0031829d800c60a6e0031820e800c60bd600318013800c617e20031856c800c6094a00318643800c6181a0031864f800c607ee00318017800c6068a00318575800c60ad600318390800c60a6a0031829c800c60a7a003182a0800c61426003184b0800c60a8a003184b9800c6112e0031801081ba2005f004103954004e000e001381058004e046e001381758004e0006001386068004e062a0013818b8004e0632001380058004e094a001386438004e193e0013831b8004e0a8e001382a18004e0a7e0013829d8004e0a6e0013826d8004e08c6001382308004e08be00138009800be15c6002f8424800be068e002f857c800be065a002f81a6800be0a6a002f856c800be0296002f8204800be0032002f81fb800be0a72002f8560800be0a7a002f81ad800be0a82002f8509800be12c2002f8243800be0a8a002f84b9800be10ae002f8374800be05ae002f82de800be005e003180188012e058a004b82ac8012e112e004b812b8012e02be004b824d8012e0f36004b80c9801a20027020b0009c08dc002702eb0009c17ac002700030009c3034002703150009c0c5c002703190009c002c002704a50009c321c00270c9f0009c0b54002706370009c151c002705430009c14fc0027053b0009c14dc002704a90009c129c0027045f0009c2e74002704990009c14d4002705390009c15dc0027053d0009c150400270a130009c290400270b230009c258400270a3d0009c15140027091b0009c20240027062d0009c2244002707b10009c2b64002700130025c064c009701950025c06640097019b0025c01140097056b0025c25cc0097001f0025c0d0c009706510025c19fc0097033b0025c06b4009709710025c188c009702d70025c072c009707550025c139c00970b470025c2de400970c290025c142416f5001f84b98007e07ee001f82318007e08c2001f822f8007e02da001f820f8007e124e001f804c8007e07da001f80188007e0ab2001f844b8007e003e004b80af8012e01c6004b80488012e0202004b802f8012e08aa06188022c2e74008b05350022c14e4008b053d0022c1504008b05450022c2024008b062d0022c18dc008b09610022c151c008b05430022c14fc008b05770022c0fdc008b05eb0022c1024008b00190022c012c008b00930022c1914008b015f0022c05b4008b041f0022c225c008b0031004c4004e173a0013829a8004e0a720013829e8004e0a82001382a28004e1012001383168004e0f62001383f18004e181a001380058004e0c6e001385208004e1236001382a38004e0a860013829f8004e046e001382bb8004e07ee001381758004e0bd6001382528004e190e0013864f8004e062e00138009801160ee2004584328011608120045800c801160c8a004582aa80116009600458030801160266004581848024a000f02370003c0bac000f00030003c3034000f03150003c0c5c000f03190003c002c000f06370003c151c000f05430003c14fc000f00970003c04c4000f01650003c0634000f00070022c004c008b0045003fc0d3400ff0577003fc14d4173900458606801160c6e004582a3801160a860045829f801160a760045829b8011607ee004582048011600320045804980116012a004581848011607e60045856c80116008a007f8034801fe173a007f829a801fe0a72007f829e801fe0a82007f82a2801fe1012007f8316801fe0f62007f83b88191200d304db0034c22ec00d3077101ae401160812004582f580116094a0045864380116181a0045864f80116062e004581878011600c200458022801a614c600698328801a602960069843280d6a008b04a50022c321c008b0c0d0022c327c008b04fd0022c2e34008b004500524018609360061825380186094a0061824380186057e00618261801860a4600618563801860d920061805d81a3a00970c0d0025c2e74009706510025c14d4009705390025c14f4009705410025c2c24009705450025c06b40f550013811b8004e05d6001382528004e190e001386068004e193e0013831b8004e0a8e001382a18004e0a7e0013829d8004e0a6e001381a28004e11460013819a8004e0296001383b88004e10ca001381a18004e06820013853e8004e0ca20013815f8004e09860013819d8004e1502001383b78004e061206c88003c0634000f00a10003c08dc000f02eb0003c17ac000f04a50003c321c000f0c0d0003c000c000f0c9f0003c0c5c000f02d30003c1074000f00270003c001c002703450009c0cd40027014b0009c1dc4002708650009c1ebc002703430009c0d0400270a7d0009c0c340027049b0009c0afc0027051f0009c02ec16550007820e8001e05d6000782f58001e0142000780018001e004e000785f88001e031a000780818001e007a0007801f8001e04160007811b8001e094a000786438001e181a0007864f8001e062a000781718001e0c6e000782a38001e0a860007829f8001e08c6000782308001e08be000783188001e0082000781f78001e187a000781f18001e0ee6000785f68001e00260007829e8001e0a82000785208001e147a000785088001e100a000782a28001e0ac20007848d8001e075a000782bb8001e1012000783b88001e0a6a000783168001e0c8a0007856d8001e0936000782998001e000e004b82ac8012e01c2004b845e8012e112e004b821c8012e12e601008003c0b2c000f041d0003c0b4c000f00030003c237c000f00070025c307c009707c70025c072c00970953051b40006062a000181f180006181a000182318000608c20001822f8000601ca000180008012e0202004b81f581562002703ef0009c01040027003f0009c18c40027041d0009c0bac002700a10009c009c00270bf10009c025c0027003d0009c118c002704610009c117c002705390009c2984002705350009c0fdc002704090009c006400270adb0009c2c5c002700950009c1b44002705330009c0f9c0ab1) (ReplayFast.packedGroup 3 0x53b0009c14dc002703310009c2b640027056b0009c284c002709730009c0d140027014b0009c129400270c870009c327c002702d50009c257c002700310009c16f400270c510009c0654002709430009c1dc40027086502d44001e0006000786068001e062a0007818b8001e0632000780058001e094a000786438001e193e000781718001e05d60007811b8001e0416000780038004e0026005f80138017e0096005f80178017e0062005f81a28017e15d6005f80ca8017e0296005f829a8017e0ee2005f84328017e0a72005f81a18017e0682005f853e8017e0a7a005f824d8017e057e005f84ae832f2009702d30025c0bac009706370025c151c009705430025c14fc00970a610025c0cd40097))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f829d8017e0a6e005f81988017e15b2005f82b58017e0296005f804b8017e0142005f80818017e031a005f800f8017e10ca005f81a18017e0682005f831f8017e0936005f8062800aa002702d30009c2bac002705350009c14e40027053d0009c1504002705450009c2024002707e30009c3034002706370009c151c002705430009c14fc0027) (ReplayFast.packedGroup 1 0x5f85758017e0a6a005f829c8017e0a7a005f82a08017e0a8a005f84048017e0c5a005f831b8017e0a8e005f82a18017e0a7e))))
def a20 : List (Nat × Nat) := [(0,0x2bf071429c09303701780a004900c803801a009), (3,0x38a0fe078033c1820bf057826012603b), (9,0xe284781fc0c105f02bc130093038810007c03b01b807c03a018), (15,0x6af2bf053827413605d02d812607f03e81b80c805e02a014009e03e01d80dc03e004), (23,0x8f017807c03700f8074034019), (24,0x71427411e07f026012603e01d80dc03e01d), (34,0x7142c013a09b030416c09d04981fc0e204001f00ec03e019), (37,0x71423c0c105f82d813009301b00b803e01d), (47,0x47c1c80c105f02e816c0af04c024c0fe07103201780a8050027810007c03b01b807c030004), (48,0x1fc0fd07c83d818a0c105d02d8130093)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1781608005e09de0017809e8005e07ea0017843f8005e128606388009c0ea4002706370009c3034002707c30009c14f400270a3d0009c109c00270b910009c0e8c0027012f0009c055c00270c0b0009c1b840027013b04024001e13320007811a8001e17fe00548000c000c00030c0d0000c0c54000303170000c0c640003000b0000c129400030c870000c327c000304a90000c129c000307cd0000c1fd4000304db0000c001c000300010009c02cc002700af0009c00d4002707b10009c0dfc00270ae90009c0eb40027062d0009c11ec0027078f0009c0154002708090009c15140027094b0009c28a4002705410009c00ac0027053d0009c22c4002705390009c107c002705350009c2e7400270adb0009c2be4002705330009c0104002703ef0009c25cc00270bf50009c29240027001d0009c2b9c00270127055a40006000e0001800180006181a0001818a80006062e0001818c80006001600018009800060002001781a28005e15d600178022814d2000304a50000c321c00030c0d0000c000c00030c9f0000c0c54000303170000c0c64000304a90000c129c000307cd0000c1fd4000304db0000c12ac00030001000bc1ec4002f037f000bc0eb4002f062d000bc11ec002f078f000bc0154002f0517000bc2024002f0545000bc252c002f0a29000bc1504002f002b000bc2b4c002f053d000bc22c4002f0539000bc107c002f0535000bc2e74002f0adb000bc2be4002f0533000bc009c002f0041000bc25cc002f0c21000bc2fd4002f0bf70573400060bd60001825280006190e0001860680006193e0001818a800060c6e000182318000608c20001822f80006029600018022800060a6a000185ce8000615c60001820e80006004e000180208000607de00018041800060ee20001804480006007e0001801e8000601420001808180006187a000183188000617da000182958000617e20001856d800060a66000184b98000601220001829e800060a820001851e80006100a000182a2800060002001784048005e0c5a0017804a8005e06120017804b8005e00360017800b80266112e009982ac8026602ea009981f48178a012f0645004bc11ac012f0467004bc1c6c012f08f5004bc0b9c012f0417004bc0bcc012f0229004bc0ea4012f063f056340256119a0095844b8025600360095806e80256022207748048c14d401230b9d0048c2b8c012304a50048c321c01230c0d0048c327c012307c30048c292c0123047b0048c0154012303090048c2ff40123001d037640226173a008985718022600820089804180226004e008986068022602960089825280226190e0089825480226094e008983ea80226198a008983948022600360089829e8022615e6008982b68022614960089818480226119a008983b7802260dda008983de80226062609428041c009c0107041d0041c17ac01070c0d0041c0c540107018b0041c0634010701950041c14ac010708610041c2fc4010709730041c2b6c0a65004586068011602960045831b801160a8e004582a1801160a7e004582558011608d600458233801160a72004582bb801161446004583d3801160a7a0045823d801160f0e0045802a8011609de004582a0801161482004585918011604520045816d801160a8a004580158011615a60045818480116101200458180801160c5a0045830c801160c8a0045809c801160ee2004580d2801160efa004580ce8011601be09a48009c001c002705eb0009c000c00270c0d0009c0c54002703170009c0c640027000b0009c129400270c870009c327c002706370009c004c008b00450041c017c0107014b0041c1dc4010708650041c01a40107007f0041c2e74010704990041c14d4010705390041c14f4010705410041c2c8c010705450041c20240107062d0041c18fc010706450041c1824010700c50015401fe06ba007f81ad801fe0936007f815f801fe018a007f852e800aa00d300190034c102400d303f70034c17d400d305eb0034c303400d300270034c010400d307250034c00bc00d308fb0034c05d400d301730034c00fc00d300970034c30f400d300930034c31f41005005f82528017e190e005f86068017e193e005f818a8017e0f62005f81bf8017e0c5a005f84048017e0a8a005f84a58017e0a82005f829e8017e0a72005f829a8017e15b6005f85ce8017e0a66005f82e18017e183a005f84b98017e083a005f80138017e0082005f84788017e11f6005f80798200a008b018d0022c0654008b00310022c011400bf07b1002fc0d7c00bf062d002fc2e7400bf0809002fc14d400bf0545002fc14e400bf0541029e401160bea004582048011607ee0045800c80116032600458049801160612004580c680116032a00458018801160342004580cd801160332004582f580116094a0045864380116181a0045864f80116062e0045818a801160c6e004580a580116008a005f80ac8017e15c6005f84248017e06b6005f829a8017e00c2005f829c8017e06ba005f829e8017e034a005f820f8017e11d6005f82a08017e1426005f84b08017e147a005f800f81512002705f50009c001c002705eb0009c000c00270c0d0009c0c54002703170009c0c640027000b0009c129400270c870009c327c002706370009c151c002705430009c14fc0027053b0009c14dc002704ab0009c0d1400270aeb0009c0cc40027014b0009c14d400270ad90009c14e40027056b0009c14f4002705410009c284c00270a410009c2c8c002709610009c28f4002705450009c25cc00270ad50009c017c002700130034c228c00d304990034c01a400ff0193003fc066400ff007f0041c06540107001f0041c2054010703430041c19440107001d0041c0cec0107063b04b8401fe0396007f810d801fe10b2007f828d801fe05ce007f853e801fe05b609d28034c2bac00d305350034c14e400d3053d0034c150400d305450034c202400d3062d0034c052c00d307710034c219400d303430034c0d0400d3063f0034c03140055) (ReplayFast.packedGroup 4 0x6e181a001b818a8006e062e001b818c8006e0006001b82548006e094a001b82538006e0f9a001b826d8006e0956001b805a8006e0046001b83d88006e15d2001b81c88006e0c5a001b82048006e1012001b82a28006e0f9e001b85148006e0a82001b848d8006e0aca001b85698006e0a7a001b82ad8006e0a72001b80a18006e0a6a001b85ce8006e15c6001b82138006e002e001b83a08006e07b6001b800d8009e09de0027809e8009e00fa002781fa8009e10fe0027837c8009e01ea077e800dc136c00370ae9000dc1ec40037062d000dc202400370545000dc15040037053d000dc14e400370535000dc303400370315000dc0c5c00370319000dc2e7400370ae3000dc0fbc00370003000dc0104003704ab000dc28a400370ad5000dc129400370c87000dc327c00370759000dc1d6c003709e7000dc0c4c00370a49000dc2b9c00370bcf03f74005e046a001780158005e057e07588009c08d40027000b0009c129400270c870009c303400270c9f0009c12ac00270a570009c2b4c002702fd0009c1e9c002705350009c1f1c00270b9d0009c2bac00270ae30009c0104002703ad0009c1f0c002708930009c14f4002705410009c151400270a090009c004c002f002b000bc0afc0eb10013831b8004e181a001383e18004e0a7a0013851e8004e0296001382138004e046a001381d48004e0352001380098005e0eb6))
def a21 : List (Nat × Nat) := [(0,0x1c507f03c019e0c1057826012603b), (3,0x7141fc0c105b82bc12603a), (9,0xe283f81fa0f007503041760b605782b013009302000d805401f), (11,0x7e83e41c80c105d82bc126040), (13,0x1c507f03f41d40cf06082ec16c0af056026012607a03880fc06e02a), (34,0xbf21c507f03c01820be057824c0fe07102000ec06c01f), (47,0x7141fc09804981f808003e01d80dc03e019), (52,0x38a09303f817807c03b01b807c03a019), (63,0x7f03141820be05d02bc13809303e01e008001c), (65,0xba01c50bf824c0bc03e01d808003e01d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb81188002e000e000b85078002e14e6000b850b8002e0a3e000b80288002e15aa000b85698002e002e000b83a08002e00160013826e8004e08f2001381548004e0b2a0013812c8004e0e1e001385e58004e0d9a001381048004e0cfe001382698004e04ba001382c38004e0d4a001385c5809ea00170c0d0005c0c54001703170005c0c64001704850005c123c0017051f0005c005c001704ab0005c17ac001702350005c29cc00170ad30005c2b5400170a170005c11ac001704650005c1d64001702150005c279c001701f10005c0aa4001705290005c1464001704790005c09d4001701f9035240006181a0001818a80006062e0001818c800060002000b84cc8002e091e000b811a8002e141e000b80058004e090e0013828f8005a001700030005c3034001703150005c0c5c001703190005c002c002700010009c2664002702350009c123c00270a0f0009c29cc002700510009c11a40027046b0009c08c4002702df0009c285c0027030d0009c001c00270013000cc006c003302d5000cc18dc00330547000cc150c0033053f000cc14ec003304ab000cc129c00330461000cc117c00330741000cc0064004707590011c1d6c004704830011c08540047061b0011c0c4c004700c70011c29240047025b0011c2b5400470ad30011c1484004702d70011c0bf4004709e70011c1994004706690011c2e74004706ab0011c14d4004705730011c0bfc004705390011c14f4004705410011c2904004705450011c246c00470a090011c1eac004706e10011c055c00910019825280066190e0019860680066193e001982558006609de001982038006600320023817e8008e0886002382228008e00b6002385698008e14ea002382818008e09f6002382828008e09f2002384f58008e13ba002384158008e00fa08f6800cc129400330c87000cc303400330c9f000cc008c0033014b000cc0064004b0aeb0012c0ccc004b03410012c14d4004b007d0012c06a4004b08650012c14e4004b019d0012c28fc0a790019860680066029600198203800660032002580128009e1012002783168009e0c12002780d48009e027a002785608009e07fa0c3a8012c3034004b05450012c296c004b094b0012c1f3c004b05410012c14f4004b05390012c14d4004b07c70012c2e74004b007d0012c0fd4004b0ae30012c0104004b04270012c0094004f06f90013c17e4004f01430013c200c004f060b0013c06a411c9002580a580096059e002580358009603220025803680096005e002584328009610360025846d800960052002580128009e0c12002781eb81fea004704a50011c321c00470c0d0011c327c004704db0011c1ec40047037f0011c2ba4004703910011c18b4004700190011c01f4004703f50011c2024004705450011c252c004707cf0011c1504004706070011c14f4004701430011c14e4004705350011c2e7400470adb0011c2b8c004705330011c0104004704270011c25cc004706e70011c01ac0df1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2383de8008e0f9e002385148008e0b36002380d581bb200370caf000dc303400370637000dc12ac0037035f000dc2b8c0037035b000dc0d5400370359000dc14d400370159000dc06ac00370553000dc14e40037053d000dc150400370a41000dc2c8c00370bc5000dc15140037019b000dc20240037059b037640066075a001981a6800660be2001981d18006607420019805980066083a0019809282ae200270c0d0009c18dc002705410009c2014002705450009c1864002707ab0009c03bc0027077900244002e090a000b86068002e062a000b818b8002e0632000b80018002e05aa000b82558002e0952000b82538002e08d6000b82318002e08ca000b82348002e0bd6000b82478002e046a) (ReplayFast.packedGroup 1 0x86190e0021860680086095200218253800860816002180ac800860126002180108008e0ada0023844b8008e0ac6))))
def a22 : List (Nat × Nat) := [(0,0xe283f81e00cf06082bc130093), (5,0xe283f819e0c105d82bc132093), (9,0xcba1c507c038012608003d01b80d80660320120054020), (12,0xfe070033016c09c04982400bc03b01b008003e00e), (13,0x38a0fe07c038013809301f00dc04001c), (16,0x7560e285f826c0e006a02d812607f03c81780b405401f00dc06401f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1655 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1655 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1655 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1655 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1655 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1655 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1655 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1655 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1655 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1655 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1655 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1655 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1655 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1655 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1655 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1655 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1655 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1655 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1655 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1655 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1655 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1655 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1655 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1655 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1655 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1655 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1655 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1655 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1655 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1655 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1655 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1655 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1655 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1655 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1655 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1655 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1655 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1655 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1655 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1655 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1655 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1655 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1655 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1655 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1655 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1655 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1655 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1655 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1655 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1655 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1655 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1655 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1655 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1655 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1655 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1655 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1655 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1655 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1655 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1655 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1655 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1655 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1655 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1655 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1655 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1655 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1655 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1655 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1655 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1655 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1655 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1655 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1655 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1655 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1655 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1655 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1655 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1655 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1655 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1655 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1655 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1655 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1655 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1655 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1655 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1655 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1655 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1655 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1655 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1655 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1655 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1655 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1655 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1655 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1655 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1655 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1655 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1655 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1655 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1655 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1655 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1655 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1655 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1655 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1655 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1655 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1655 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1655 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1655 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1655 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1655 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1655 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1655 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1655 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1655 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1655 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1655 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1655 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1655 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1655 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1655 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1655 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1655 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1655 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1655 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1655 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1655 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1655 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1655 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1655 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1655 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1655 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1655 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1655 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1655 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1655 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1655 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1655 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1655 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1655 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1655 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1655 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1655 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1655 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1655 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1655 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1655 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1655 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1655 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1655 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1655 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1655 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 19, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1655 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9747) : outRef i%2≠0 → outRef i/2<1655 ∧ newAt (outRef i/2)=i := by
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
      · by_cases he133_143 : i<9152
        · by_cases he133_138 : i<8832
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
        · by_cases he143_148 : i<9472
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
          · by_cases he148_150 : i<9600
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9747 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9747 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9747 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9747 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9747 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9747 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9747 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9747 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9747 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9747 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9747 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9747 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9747 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9747 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9747 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9747 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9747 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9747 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9747 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9747 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9747 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9747 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9747 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9747 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9747 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 55, newAt (1600+i.val)<9747 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1655) : newAt i<9747 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
