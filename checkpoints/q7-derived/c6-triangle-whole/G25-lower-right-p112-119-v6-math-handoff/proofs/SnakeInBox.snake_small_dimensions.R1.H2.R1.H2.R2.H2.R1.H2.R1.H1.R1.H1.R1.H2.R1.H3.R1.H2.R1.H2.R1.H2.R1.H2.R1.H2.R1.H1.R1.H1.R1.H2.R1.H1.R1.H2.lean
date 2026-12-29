import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x93ae4de93264ae3cd250593aa4c892b507441ad0750bad06d41b24e993724c73cbc1a23ce81a1067cf313cc09f117e45f8267899d1758cb326f09bb261e4db931a4ab93164aa29a02db0b64a690b624a9216c194213c192212c191093c25211fc47011a43850dd02b00abc26f096816a else (if page < 2 then 0x59d012359aa53594b652394624ee93864cc92c4d2837b529b373cdd44a10dd74a1d4f6332ccc2333ccc34dc0cc84798cd447e0cc44e30cca47a5491333936f948a4ed2915055948650793b24df932881a20c4694407c680449867f3ff0ffb1a191da401d006443067a442cfe89456506 else 0x4e96583950e531949e50d93cd20f5f717de48397e0489113a45211395d6575840ed03a41116f2410192795b254294c252694724f293924cf92d4bb62f08bb52f058812864a262860a221ac06a85b756dc5d0d74294964f1119046211816fb0bdc2f60bcd6fd5bf01aa5a60128049d679)) else (if page < 4 then 0x842e0bb773602576ba06176e6019818a05f73e1b956e4dcfa73d9c877209b9e58096036389604638d6135815610639161463a19855861986964e592961a570951a53c94d252a94824f693a24d392e6585951652993d54b052ed4bf6225945961254494ca52893d24d14e6139a4e8d3a2 else (if page < 5 then 0x7881e1f7865e1c5fa97eb5fb17fa7285ca08d2e34a6ee5bb88d19bb78d123436eda33c82415da57b95e1576d6455901650590564b594964282e564c594d643593564f59462e381f21f681ae07187be2ad81d21f3519546a8475e0e8595de377da14b7806155743a0e9863e0e68389bad else 0x559d5114fd92cd48b914b42150453d24efa3828cfe2f1077e1af44a30e5c2838ca632a8cba32b8cbe3318cb23308cca3338c0e30590c64208b362cc91824518f7e206881620d876e1d98ef21d88eee45b85e6178860217785fe17e82260888f2a03f8ec63847885e1b786a37d78763aa))) else (if page < 9 then (if page < 7 then 0x3a98ea43a84e95396cc7b3148c493078c0f2ff8b472cfcb332c88b142ba4ada2b3096a2594962250493924288f823a88c322405b216c05ad16a85a31664586152053913a04cf57ce33959799ed67819d967199c3669d9a26625961654594664e992e645d8ed62b989861e58175d6d6f4 else (if page < 8 then 0x6104bb044c0ba553f0bae44bd4832eb112a5204a1240b0a014f94a114db4a091fbd50f1fd0ef44fc87f34b84ef24b70ee904187e40b7c2ae05b811903d80eb97459ac66518ce63258c6630573b5c956d15b056b04cc132b4c6d30a4c051c446f91ac462115a43fd0ea43610ce42a5098 else 0x7d1a31a5b6e475868a1a1917245a8486120913e11f913244a83c23568d5244d910643d7c1df037c09f0169b62e580de1c48aa629685b625283ce2ea83be29a83ba293839e0e57bbde927a15e847001b136a6599f4b819415a859283bd567d59ed9292a00a7e620d8591fd567a59e1677)) else (if page < 11 then (if page < 10 then 0x970a5c197025bf96fa5bd96ea5b796b25ab96a25a796925a3967d9e25764640343dce110a22718e74a49775e1ab56bdef673899cf37d227a5169f047bf1f057a79623678e3ba67a63897b4dad158916285888fd7201df007ae1cc17afdf086e80cae72fe0f98de51d436a55d73690da6 else 0x18c58fa71f229e3f84b5925d1b9d7ddccb873a5a0b8ef832d7171a128bf610e538d8fb5f58cd37a75930450d7d765895c780520558fdc6d200947c8534d4d249e9864619d8a04d751c7441199c63818236158972642190761f973f64f993d00c56d466315f28a9e250971e5c697165c3) else (if page < 12 then 0x7195a0d86a1ea875da32790749f06740142323cb6966adeab18b5f0a559824867091e10cb84ec45165d261b13a120545042718e0558e9ecd63d9f0664892a365fd9b87ab5e9f289de9674a4ec64ed6098448054d44ca2d353393da67c621937b8dc67a91ed767a837b73f617a43b9755 else 0x11101da0c041f507c432507022cb88a1b7e8b3a27e8b11ccb6b4a04c82b5c418b79b6e6de5b7584161898a4988b909a2fb8b7df827df9f7d619a00e803e39e732a22988860560d8a0a96e1db4770a9b4182ae222889a2248a219ef74ba2f58bda2f8731dcc86dae0c78dc613275021a9)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x33454a085d617082b1de78add4b477f1b747399da540dd5e5579987b0d79d688c8224e8935aec6f51bd56f69aed89324128a8a2a1349cd6a0c9cd7826349e61e806881e0c18172d1cc98b594e55388437369c2253b203510d4022708913d04f6552c54b83e90fbc40610c042f49b926f else (if page < 15 then 0x974137747cd4880c897da0eac1003c3c0f9974c5cd54892d406fc80c82a82e0646a3e5457974144198df61fd35f47256d626d20d2539c32c4fa51eb676d1a16370c3e31b4c8e31753c302196d24cf55dc0e74fdf5951d2634442003c302020a7815d3c8cf2241790660a710611890d9c else 0xbe8d692d795203b0548e2e483fd35c13892e5440d0cc47b33264d7a35dc3ed576209f3b40ece2838feb2e0c6413354b5402c811e58449fe33593e876d17e21e29b804d385f481a227f7889f7936d42d27618440868d9212780db616d8fe23d0cf4241f85b83d35f095ac96b33d9802a)) else (if page < 18 then (if page < 17 then 0xc142c810b42fd0a64d7207081d326107d10fc8d9e0d3ccbc185147b35c5ecc414161728c42c4066861e527c2c649b49a620c82d352f07b00ffdb7677505dd2ef098e08c1ddc25e59ca65d84eb140c4d222c49572a70896470d973464981c83d99cd65f931f3ab40660c2482f3b1c455 else 0x4cfccda613440c0d74ba857d442c6f2163f58d1338236908475f5bc98245eaf48450867a81dc37acdb4f285444604be2757744d4d13b4cac3638d1676f213935394443605cb65210d510f35250494555a3d2811b76cd5467708341552c9b00eb208f5f4de10307e15058a841463f83b6) else (if page < 19 then 0x25c221772c1d784ac51022d4a0cf74a92a416d12bd4a65bc583192b24a852907b89b7c23f613d65e12a054048fe4ab1ed24a880c037a54ff513d4594ce57b80eb95257b20e18749c5f3176d27e75f1d637ac1eae0c500ae7bb5ef87bb96016419ed957913404d0808710657b23381d24 else 0x13bc0b648e9900516cf1675fd49273adebd5879ee1587d9e558f844b730a09e480584f5f4144801e83da0c0d8b17af9ecf7bc93445f3dd745ed808b571114975dd9185edd45f102cb5372b83f751243bf9124cad4cf945c0f751d704b898b517513e55543d755654965549497408e1e7))) else (if page < 23 then (if page < 21 then 0x1e7d96e0e71f250d4c45b0ef01f93fa55d6406c82e0fe81df0f912b73419dcf05583b81e945d91701b3f57049ff08b03b74ae87af8855da73af46b2499445626909a35ecc9950c353027374de7211945701f49a2326959e7ae4c387ae92aa30452ab7a1d5052c7d5f80c209668359495 else (if page < 22 then 0x15c1e99141c9f258b962f7605e934939c8a7599e947a5524d4a79ec74aa12a958da31e11524470ec03260accd33337c3d5482c4382728d3448fd54e55361d773a05b921d8c6b25d48fa836096e6350c952d6a21d858e2098820e3038c63d1880a20f90ea0926dcda3423f205d85b0651 else 0x5725cc51a103fc0fed5797a603f0511defb8fe01441a805e07b59d734305ee84fd15a77b399e47488ce97aa5ea60248dac1acc6b95f2cd980f816067b783df0f643d8730c4711a48d486d503c91aa4b4175a9d6b524c5d32c294637571995540136450d092c274cb930ef609730fcb09)) else (if page < 25 then (if page < 24 then 0x4a5b7f74bdb7883d145558ac3366549a17699d1e42e69bd93fe43f414188b275f80571e41d7002cd44026300002661d7b51795495130ca135595445521de64a7e16258c9d807495d284ab4b652901ef402edebb5f297b05ebd8722a786a62a603cf571528f367c9a77b6c41a32bd494 else 0x7b6917c33a805e7bb23e854ddea34dd144b51fa18a2f0d49e4e7d5385104d2670fcd4b8c3cdba7830efb77bc7aa34ba1274ae4d4a8c9202e34c8def7731df876288b66915e1237a9d90109c44918353812ec8e09381e0d48609de94f1209367d643c0ada32d1e25f4c4e222d4660a223) else (if page < 26 then 0x322c48556b19df2e04d732a7cb66120936e3234cbe7311c404bb92eb7b98b613451e885158b6326289c42decb7f7a24c907b9c09126687b116fcdbe5729edd579d5bb7bc0db3277953252b550453cd16d492cba74a695025885e9a335cca80fd8c9d153043f37d4db162b4488019e2d7 else 0x976161c26b5d7a51509b1322040148410134f6ded86909e9163b16273471d727b70ade3554d757b915f635fe16f7b4144d7b45815476557128f19777bc55902c0cca2526a2477319bbd2d822461120ca4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x94f253c94f253c94f1e3f94f140094f253c84160cf3535e1494f1b0b7804d73122cca8070478f94f14b8105c45234145c72e2a0ec50c545c55a653c000609c4995e3435e13c74fcd5cf2dc5e2f46c805a3b6435b279a0d6483042f33fcc7967d15ce370944a792cf0578a5e360001cf4 else (if page < 2 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c0fca53c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f076f94f253c94f045994f253c0f6653c25de53c94f253c94f253c)) else (if page < 4 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c760253c31f253c94f253c94f253c94f253c94f253c94f253c94f096394f253c94f099994f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c792653c94f217494f253c94f253c else (if page < 5 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f220394f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c))) else (if page < 9 then (if page < 7 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else (if page < 8 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c)) else (if page < 11 then (if page < 10 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c) else (if page < 12 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else (if page < 15 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c)) else (if page < 18 then (if page < 17 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c) else (if page < 19 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c))) else (if page < 23 then (if page < 21 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else (if page < 22 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c)) else (if page < 25 then (if page < 24 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c) else (if page < 26 then 0x94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c else 0x253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c94f253c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x12f08fcbc23b2f08ccbc223880bc0560279684a65a11f9684665a111fc07602f015e202f01680af580ec05e02bec05e02b005eb01780b4057d80bc05a02b94847e5211d948467101780a404f9c05e027003e701b80bc04fb80bc04e007dc052027003e701780a404fb80bc052027c20410108067080840320118202100c80470808403a0198202100e8066100e80640238408202100fe1010807c0330404201f00cc201f00e80663e11d8f84663e1118e84663a1118403e01d00df601f00d802fb00e806c017d807c03a01bf807403600b8c8446b80dc03e017dc03e017003d701b806402fb806402e007dc03e01900bfc032017003e201100680271008803c0133c05e01f007cf017804401f3c03e011007cd016807401b6807402200d9a01d006802ed00e803401724052019004c900c804401348064012007,0x9cd09b709a1098b097509480932091c090608f008c308960868083b080d07e007ca07b4079e07710743071506e806bb068d06600632060405d605a8057a054d051f04f104c304960480046a0454043e042803fb03ce03a1037403480332030402d702a9027c024f022301f601c9019b016d013f011100e400b60089005b002d0000) else (if page < 2 then (0x62815409a045c5024811400b8a05502481168213ba084de8212fa084b68211fa0847682119a084468008002080f8078038018008304102041010e08204082031c102080c40438204101e80870408203d018e0810407e021c102080fc0638204101f80f7f80fc06e01ffc06e02f00fff01f80ec03ff80ec05e01ffe03f01d80dff01d80dc03ff80ec06e02ffe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80de7612f9d847e740ba01f00f0076032015006a740ba03d00f807803b01900aa6e12f9b84a66e11f9b84766e1199b02d807c03801b80c804c0169b02d80ec03e01c00dc064016e2041018804788104062029e203101680478810406202d820310168047880c405a0298203101680a7880c405e011e204101880bf880c405e0298203101780a7880c405e02dc405e02d008c101880bc05b880bc05a0299784b65e129,0xafb0acc0a9d0a6e0a580a420a2c0a160a0009ea09d409be095a092b08fc08cd089e086f0840081107e207b407870759072c06fe06d106a406760648061a05ec05be059005620534050604f004da0476041203fc03e603d003ba03a4034002dc02ae02800252022401f601c8019a016c013e011000e200b400870059002c00160000) else (0x1fc0f207701bdc42c3710a0dc426f71097dc42537108fff037813c05ffc0de067027ff03781ac09fc40de04f017ff03881bc09fc40de06b017f1036813405bf40e206d016ed035813405bf40da06b026f103681ac09be40d2049014f10348124053e40e2069014f903881a4093c40d2067014f903881a40cf610a7d842836109bd8425f61096d8423f6108ed8423361088fd02e813403bf40c205d00ee102e813403bf40ba05b00efd03081740b7e40b204900cf90308164033840b204900cf902c815c033c40a204f008d10278124023c40a204f024e1028813c093c40a204f026e1028813c09b4f097d3c23f4e06701b80bc050027812801d4e06701b80bc050027811801d4e06701b80bc04f025011801d4409e04d025eb027812c0176c09e04b005cf026812c017ac09e04d025db02781340979c09e047003e702b813c08f8a0650228017140aa045002e281940aa045,0xa8d0a5f0a490a330a1d0a0709f109db09ad097f0951092308f508c70899086b083d080f07e107b307850757072906fb06cd06b706a1068b0675065f06490633061d060705d905ab057d054f052104f304c504970469043b040d03df03b103830355033f032902c5026101fd01cf01a101730145011700e900bb008d005e002f0000))) else (if page < 4 then (0x1ce0af054829e020e10608287841820a1048f0830414209dc10508274123c20c1050827f0414209f048e0828413e09de106f828413f820bf050827f44142091047e8824411e089a1048823c1139e0af048823f3c13e091047e682b412208dcd04e824411b920a90488226040e2061020c081e40c20418103c81c40c30207d0308106040fa071030c081f40f20418103f81840830207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa071bf85f6fe179bf8586fe14fbf8506fe13bbf84defe12fbf84b6fe11fbf8476fe119bf8446fa161be8506fa12fbe847ff81ec0b603bfe07b03580eff81f40f603bfe07d03d816ff81f40f606bbc8586f2141bc84def212fbc847ef2119ee06702b80dff81dc0ae037fe07703380dfc81dc0ce037,0x979094a091a08eb08bc088d085e082f080007d107a207730744071506e606b706880659062a05fb05cc059d056e053f051004e104b204830454042503f603c703980382036c03560340032a031402fe02e802d202bc02a60290027a0264024e0238022201f401c60198016a013c0126011000fa00e400ce00b8008a005c002e0000) else (if page < 5 then (0x78834419e091e1068833c123a20cf06482474419e0cd048e7831c11e04fcf065823c09fa20cf047813f7c1a20cf027f6833418a08ddd066831411bda0d10668317741a20cd062f4832418a089d90648314113d20d90648317441920c5044f483441920c5d9068832418b920c70628227641920c7062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e01400408003041780b80580280081010608284083820b10508106020c105c8107041720a1020e082e416204180830417a041c105e82840830106082f4143820bd0588106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05e8106020c105f82f7fc1820bf04fff830417e0afc105f82bc13f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bef81780bb05902a813403afa05f02f01760b204d00ebdc17e0b7053f88304162091f106082c4153820b10548247041620ad048e082c415a0a9c105882bc123820b105782a7bc15e0a7047f682b41560a5eb05782b4157d20b10548297a41520a7052d4829c14a089,0xcdb0cac0c7d0c4e0c1f0bf00bc10b920b630b340b050ad60aa70a780a490a1a09eb09bc098d095e092f08d80882082b07d4077d074d071e06ee06bf069006600631060105d205a205730544051504e604b604870458042903fa03cb039c036d033e02e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x5f80fef407b72039b1018d780beb405b5602ba9014d3809e9404b420219f00fce80764c027220118f007c68036240130107883841830107c83841830107c83c41830107e83841830107e83c41830107e83e41830107f83841830107f83c41830107f83e41830107f83f4183fe0fb07782fffc1f60f705fc041fe0fb06ffe83d41da0ddff07d83ac177fa0fb07582effc1fa0fb075ff83e41ee0e7f107683a41a3fe0ef06782bfc41de0cf057ff83c41de0affd07883b415bfa0ed07582b7f41da0eb066f883b41d60adf107683ac19bfa0f107683afe41d20c9054f883a41920a9f907883a4153d20e706482a7e41d20e7054f883a41ce0a9ff06f833c13fc20df067827ffc1c20df067fe837419a09dfd070837419bf20e106c8327c41c20d1048f88344192091e10688324123e20e10688327841a20cd048f883841a20cd,0x9f709e209cd09b809a3098e09790964094f093a0925091008fb08e608d108bc08a70892087d084d081d07ed07bd078d075d072d06fd06cd069d066e063f060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x7f024c0fc023fc04981f0047f009303c008f80126060011d7024c05c023f804f024c0f001ecc04f024c09801ec804f024c09001eb604f024c06c01eae04f024c05c01eac04f024c05801ef804e024c0f001cf004e024c0e001ce004e024c0c001ccc04e024c09801cc804e024c09001cb604e024c06c01cae04e024c05c01cac04e024c05801cfc04c024c0f8018f804c024c0f00189804981cc0319809804981300319009804981200316c09804980d80315c09804980b80315809804980b00313009301180627013009300e0063f812609003f0043f012609003e0043e012609003c00424c12007300878024c12007000870024c12006000866024c12004c00857024c12002e00856024c12002c0084e024c12001c0084c024c12001800867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05dd902ce881473409b92049,0xb270af80ac90a9a0a6b0a3c0a0009c40988094c091008d40898085c082007e407a8076c073006f406b8067c064d061105d50599055d052104f204b6047a043e040203d30397035b031f02e302a7026b022f01e601d001ba01a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x5b02afd01e8077e80f405be80b403bf408203d8203d00ec101e80b7e80f4077e80ec03be80ec05b0407a03bf203900cf901c80a790148067c810407304072019f203901bf203700cca015ea03df402be8097a80e7900af5019e6025ec06e033b4052025c805400bd00c80565806c017b006802e3802400f1404a0058a00d002c500480178b1c0ff01f009303e01e3f812607e039fe038012607c0307c038012607803070024c0e6060f0070024c0e0060fe066024c0fc04ce0066024c0c004cfe064024c0fc048e0064024c0c0048cc064024c098048fe05b024c0fc036f805b024c0f0036e005b024c0c0036cc05b024c098036c805b024c090036fe057024c0fc02ef8057024c0f002ee0057024c0c002ec8057024c09002eb6057024c06c02efe056024c0fc02ce0056024c0c002ccc056024c09802cc8056024c09002cb6056024c06c02cae056024c05c02c,0xa6f0a5b0a3a0a1909f909d809b70996097509550935091408f308d208b208910870084f082f081c080807f507e207ce07bb07a70794077407540735071606f506d606b5069406730652063a05fe05cf05930557052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x6f02f814009f04d025b841bc0dc06c0340183c50268127f41f20f5fb07582afbc1d60abfb07683afbc1da0ebf7073829fbc1ce0a7f7077839fa41ce0a7f7074839fbc1d20e7e50628297d41ca0c5e90728317ac1cfd60e5e7072f9824f6c127ae093d5049f203501980c80628213f41820bdc105e82770417a0adc105e82efe41820b9c105c82a7041720b7f5052fa82f6f414bea0b9b9052de82e7941520a5ad0548296cc1273609397049ca824e4c1172608793042fd03c81d7980cfd81b40d7dc0ce047ee069033e50228097a819408ba40ca045d6067f605b00ddd02d806fd81740b7dc0b2057aa04500af502a8116e815408b640aa045,0x7c7077e0735071206f006ce06ac068a066806460624060205e005be059c057a055805360521050c04f704e204cd04b804a3045a0438041603f403d203b0038e036c03570342032d0318030302ee02cc02aa02950280026b02560241022c021701f601e201c101a0017f015e013d011c010800e700c600a500840063004200210000))) else (if page < 11 then (if page < 10 then (0xcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57f9804998603f585c3f3fd079bf90f2fa01bcf3c377dd869f3ac20008080030415a0a9050010280080038810407c03c01c008002340038818408203e01e00a4041dc0bb05802bc14c08e9701b807c02f011803a000f9072836018a0b88003f01c20de06d03601a80d00664e80f403e01e00ec05401aee06782f815e0a90530247f01da0e706602b3f01e209303e01039418a0bc05c024fb817c0b0057829811dc507e039412607c9e04e0260126041010c001f20f407383841920b8fe07e02f81780bb04980ebfc1e20ef072024e000f807083781b80d0064024ff01f00f5072024f701780a004e824ff81f00e00498204083ca0bb054024c103c50728337f81f00f0070024c103c50728327a815c0ac055824f3813c090047822810dfc0fc070024c102041fe07e03e0126081020fe03e01c00930408106a01260288f013c07c02000f806802de20ef072033c127fe0e1060827c127bc0a004f824c11d8a0ac0540294127550127900a804c024c1136004001840b804f026808003f7c0a004f824c11dea0e805802a414dc50668326e008003881a00c204f01800bec008003081780b80500104001c20c105f02f017009f0205800c205e02e01600a0020b001e40e206102f01600a0020,0xef40edc0ec40eac0e940e7c0e640e4c0e340e1c0e040ded0dd60dbf0da80d910d6c0d220cb10c4d0c040bba0b700aff0aa80a520a1609da099e0955091808cf0878082207e607820746070a06c106850662061905f605ba0571052804df04960474041d03e103a50369032d031502d90275023901fd01da0176011f00bb00640000) else (0x5000f207102080ec03e011e806ed03501980c9980ac049824011bfe0f6077039c1bc0da05f02ea5c06e01f00dc06002f01500a6d30270039698130018e406a033018a0a90488226000f807083701a80d00640280131c009c04c024c04201fee05f02c015e0aa04766027012008d0450213f81c00df06d035819d7807603700f807403200cbc05802b41540a40466803201600a8050026012208c0427101820bff2075039016e0a9053df010007d03a01b00b803ceac70303501980c9d58e06071037819009f7e04001fc0fa06e02f00ec03f9a0bc0500274127d58e060e403c81c40d4069eac70307201c40da066016f5638183900fe06f032013fa084041e40c103f01c80e10006082f81780b80488103f01c00dd06d0350139c00df06d035819c09efe07c03dc1cc0d6e406a03301900b405602a00880257b01100480140060024dc0e803c01c00c8048014f307420be05e00f8079e50e7c17c0bc01f00f3781a782c006116885e0dc06c01700b11688620d802c49822d83780bd8d8bf20b601b6362fc82b805d7e8ba20ac0164ea26083d00e9c08dda0e00306da35783581a805602a6d836183580ad6a0afe09800c72c38183900c9c58dda0e403270236c83680b5ac0d0e0cc02675639683a80d5d00e2e0ea03557e045021810800a0030013441974190048eae0f203971419c040e202eb880b6d60689d5c687d1065fd0c65d,0x100f0fb80f790f3d0eda0e760e510e2c0dd60d650d1c0cd30c8a0c410bec0ba30b330b100ac70a700a3109e50981094508ec0893083a07e1078a074106f806bc064d060305ac0561051604e5049904670435040303d1039f036d033b02ef02bd028b0259022701f501c30191015f010600d400af008c007600600048003000180000)) else (if page < 12 then (0x7602f01600ad05502333015809c0468228109e00ed07503901980acfd070830413a093e1067827c126091fd07d03e41b80c18003f41f40ec06e71012602000cf4107e024c0f95f812601d008803400d69c13c09300f4001f40f405501d808003e01de82101060824c0f8078e20274127c0098049808403e011d62093e202b813c09301fd7e049806402200a004f10126079ac04982400e2031017c7007601f00e80640197401820a10498070021d58e0607d036819805bd00e07abc1c009303c81680b37804001e40e807103380df4e052028012602000b5d0060828412601e0087f03c81840a003700f8066781300930480184043c40498107f41ca0bc05c02a4127abc12606a0330193e41e20ea074824f8183e012607d03a819b1a02b812609002080c7a083c0126070e820f804981e3f81c00be057828013e093fc07002f014009d049f0032012607902c8067801ba0cc04e024ff81c00ce05f02b813e0930484b009a03c01800b4054024e282dc06ffa0e106f03701a00c10505c00e206b034014009e030016db024006c010eac7030b803901000710370140092041016c001fa0fa07a033418a0bce282ec0777804001f40f207603400e32015009804482181090007883b81ca0c50584e02601260900208086b01380980498104058021fd070833015809d049ff83ac17c0bb056824ff81f80f0070024c103fa0e005e024c0c002d00880373815c09e049823e000f107703b01a00a9e282b01260650167140ca04d,0x112710de1095104c10100fd40f980f5b0f2b0ef90ead0e7b0e180dcc0da90d600d480d0b0cbf0c9c0c530c090bbd0b710b590b0d0ab60a6b0a1f09ca0981095e091508d6089a084e080207d0079e074806ff06b6067a061705c0059d054704e304b4042703d003ad0356030d02c3027a022401db0192014900e600aa006000230000) else (0x25c06e01f00c005e02a0074400a0030010004401c00888014006002000880380191802c00e004001900a002230038010006402c0140044700b803c010007402800c88014006002000880300110007e83d01e20eb05dc001ee0f1076039c161e20c905c02b41520888003f41f40f407602ee000f907b03d01920b88003f41e80ec06e02ef8417c09f04d025811d9c0ae048023c114086fe05f82e816c0ae04f4001c20de06e0340141780a004e826812808c8003f41e80ec06e02f3a01700a90530290111d00b805802a414c088e805c02c01520a40447b03b81d00e7063029be81dc0ec07583281550007c83d81e80e805c5f010007d03d01b00b90007f83e81ec0ee06f4001fe0fa07b03b817d0007e83e81e80dc05e7c03801b20d606a0263e01b20d606a0320131c00d906b0350190098bc02000f20760340163801ba0da06a0330139f80dd06d035019809cfc07003741b40d40666f02f813e09a04b023a000f107703b01d00b0f107703b01d00d00587f037c1b40d6067027a5806c01800b405400c8003841b80d80680283a01b00d00648318111a00b0050024411c088d0058028012208e0466802c01400910460222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8c804c024011208604270028413c09c04c0242000ff07b03b81bc0be8003fc1f40ee06f02fa000ff07d03d81bc0bebe050027c1340960476f028013e09a04b023ae01600a90530290111d00b805802a414c0a4f807803a41cc0e40647c03a41cc0e406402a3801a20ce0660320121f80ed07503901980ac,0x12ba1263120c11b5115e110710b01059100f0fc50f7c0f320ee80e9e0e550e0c0dc30d790d300ce60c9d0c540c0b0bc20b790b2f0ae50a9b0a510a0709be0975092c08e208990850080707be0774072b06e20698064e060505bc0573052a04e00496044c040203b8036f032602dc0292024801ff01b6016d012400db009200490000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x17e03f81f40e204f01d807efc07f03e81d80bc04101dc001f20f406c0324153f20f107703b01820a9f907083781b80d00504001e20ee06482a4123fa0f4078838419a0bbbe01fc0fa07902e00ee000f1077033415a091e705c02c01520a40447702f815e0aa054823b7019a0c104e82681237803e81e40c2049014f083041760af0548102000c105d82bc152040bd01f80f807b035016a5803b01780b405200cc10568274126091fd07c83a01b00c1fe07c03dc1ac0b6fe07b83981ac0b6e605b02a014e086ba05702b015608aea05702b015608aea05d02b815608ae605b02b814e086f807b83981ac0b6fe07e03ec1d40dafe07d83a81b40bafc07d83a81b40ba8003f81e80dc05e02080f80780380180082000f207603a01840bc05802800e00410007d03081780a002000e8050019f40f4071030817809a03c0105d01e809e03b01b807c03a019b002000c205e02781240400198c01a409204501c0080032014a001fc0c204101e00dc0600118c012407002000c80580291801b8080032014008801f401920c1054828012208eff06782f813e09a04b023a000fd07a03c41b80cd05e5f010007d03d01d00b803cbe01f40f407403601700792e03700f806002f013003ac008003081780b00500104a00d003801480980480089601b007803001680a80492c03600f005a02a01200325803c01800b40540240064a00d003801800a40480089400e006002901300900117804001e40e806802c00e2f008003c81d80e806801c5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d2e03700c005e02a013003ae008003881b80d00500185c010007103701b00a0030,0x144513ee1397134d130412bb1271122811de1194114b110210b9106f10260fdc0f920f480f0c0ed00e940e580e1c0de00da40d680d2c0cf00cb40c780c3c0bb20b350ac50a630a00099c093808d4087d082607d0077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 15 then (0xe7c6edbf02000fe06e0358178076037bf02000fe07d037017807602feac7030bf03f810007f03e81900bc04f01f00ee3806102680f004001d00a0033a01bb40fe06f032013e2004f02480c0040019008803a2004f02280c005a02000880165c04f01f00ec06002f016809a20050018008002200e002f6a381c780bc04f01f008003e016008df810007f039813c07d3a05d01fc0ba05b01f00f007603288013c06002000880300111e02f00f807602000f807402dfa0e106f03601a00a0ac037013c07c03c01d80c005e02d0100074017ab838a065dd80da06b03531b02d815c0360176ae0660132fc02b0059b6c1c0060db60da02d63405b00db1a02b805da181900488c01600aa037010007c033f80f007503901780b005682a81497c04001f40f407902e00f23803c01000740340190065b026012604101cdf810007f03b017809e037017f4107f024c0fdc5057024c0aa02ed5e0e00498183f813c093020807b8a09e049819403dc5072827812601ee2827812605500f5e010007903b015408a03893048013c03e00f0025a7064024c0917c0b705782a412603680030417c0b005001023c03e01b807c034019008803a5804d01e00bc05a02a014f10182041ff06f82b814009f04982428007d038810407c0290104600f2061020807403200897013c07c03001780a804d1802c00dc04001f00c80225e04a015006801c00c005cdc08c02600b00380100079b81d80dc068033811804d2f03b01b80d0067023009a5e07a03701b00d604a0155f40f406e03601ac09402a8f812805401a00700300174103d01b80d806b02500aac007f03e818409e01d008d800fe071030816009e020,0x131c130412a0123c11a2113e10f2108e102a0fc60f6f0f570ef30ea90e380de10d7d0d340c9d0c780c460c070be20bbd0b980b730b4e0b290b040aad0a3d09e6098f095308ef08bd0880084e081207d50798075b070406bb0689064005f60592053b051804c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xa003c018008003a01a00a004401c00c8003c81d00d006102f01600a00380107f03e813c07602f016808003e01dbf02000fe07d035817809e03e8003e81e40ce03701800a40497e04001fc0ec06e03580f80776003e81c40c2058028008003b1e02b813c07c02000f806401dfc0fa071030817809a03b0105f80fe07903881b80bc03e01bd8010007d03081780b002000ec780bc03e01d808003e01d0074001f40c205e028007403200c8003e81d00b603b01000740294004001c4082037016808003ffc0ec071030816009e03e0107d03a01c40c205e02680f00411e02f00ec04001f00b003be41c20c105f02f013e0408003841bc0d806683141412c03e81ac07603001680925807103580ec06002d0125e010007d03c815c06e019dc06c01d80dc05e02d014ff03e81d80c203b00f80768007d038810407c0380100047f815a09302080fc03f5fc13809300e6af08f035013c093048015009e03e01d808003e0190024b00d804501e00c005a005e7e0fe07e03c8102071020ca00e204901c00c005a02900cff02b812604101f807ef815e09804981040730006082f81700b004e82478a0c8057024c0e206f027cc016009e04101b808003e01a00c8052000f907b03a01700b005482231a03d817c0b8059025806d10027812406002f01000640230007083041780b805802bc13ffe0fd07c83d81920b8e203e41230007c83d81e80e006f8350170098e203f013009303e00823803b016808003a019005ee02f013a09a04a02465c07103700f806e02f014803a000fe07e03c41d00d006703301600ae05675638181f40e206d0334001f40d806102a814007802000cf100fe07d0107101f009304800425c07103700f806e02f01500a71a02b8150037013e362e882b8150037013e3405702b007602bafc09000863406682ec05c02c014702357824f58197438a04c0246ae0e281300919701f20be04b00e806c02e01474003901680ac054009002800c004,0x166015e4156714f81494143113cd1369130512a3123f11db1177111410b1104d0feb0f890f320edc0e850e2e0dd70d800d2b0cd60c720c290bf70b430aec0a930a2f09e6099d094608ef0872080e07b5075106ed06a40681061005c6056f052604c2043703eb037b034b030e02aa026b021f01e001bb016f014a010b00d900730000))) else (if page < 18 then (if page < 17 then (0xbc05c01f00f004001f00e806801c00cae037014007c03001780b4040011005d701a007c03b01c00bc05a029013003a480f006002d01500900400110070033d01780b805b02500a803400e006002e000fa07403081780b605001d8083e81c40d003801800b405200c0047102780f805e02a010004401c008bc04901f00ec06e02000f80740337407d03700ec06e02f01680a40297007c03c01b807c03a01a00c803b800fe07a03b01c40c205c02780820008203b01c00bc05a02401000332e03e417c09602080fc05001ffe07d038813c07601f00e8046f808003f81f40ca04501e00eff81f40c205e02a8140076020e204001fa0f905e02c41520939701c40ce03e01b80c005e02afd06683041780ad04e81f00836104001f40f405c01000740351c01e007c03a014008802e5003701800a4048019003cb00d8030016809003a011bf01fc0fa06e02f01040771c01d808003a019008802ee007d03881b80d005001847013806102d80ec03a019e284d80ec04101d80dc02d1c02680ec04001d00c802ef808003f81f40e806c01dc700fa04d016808003a0148f017808203700f806401df20f105802a4148088f106682ec15a0a4048c700fa04d00e80640237c04001f40f405500ec600b003700f80740332801b80bc05a0290046682f015a0aa05482463805c0208074034019e7e0fe07e01f80f9cfc1fc0f003f01c2e9027012001c0085d204f024003c010ba4098048006002174813c09800f0062aa838013006000c5d204f027003c01cba409c04c00700315541f80ae03e00bb9f83f01e007c03855506602b809802ed5e09302d01580a9d00c105682a414d01078830412607cd5e0f004981c2d812606501b703011cb815c072037019007c03701800bc05a0120070012e815c07a03700f807603001780b405400e0065b02000fe076037017807c03801b80c802dc40dc06c034014007803001680a80490007f038819c0bc05001f00c005e00e,0x164c15d0155314d6145a13de136e12ff1290122111b1114210d210620ffc0f9a0f360ed40e700e0c0da90d450cee0c970c400be90b920b3b0ae40a8d0a3609df0988093108e8089f0855080b07c10777072e06e406a50666062705e805a9056a052b04ec04ad046e042f03f003b103750338030602d702bf021a018300f9007d0000) else (0x31a02f815e0a904980db1a07141820ae054024c07e01fd6065d0e281575795f838a11e049817807c037010007c03a00edc03e01e00dc05e02d01500a401940040018408203e01c00c003b900c104f824411e04c020eae0e282d815c0a8037013007c03001780a404800ecd06082e815c0ad05202441150007c83a01b00c105802b81520a0020c041f20ce060827c126091020e082dc15c0a804f824c06dc5060827c13009301780b4056018cb81c506082b815809f04980afe01c80cd06082b4152093048e683041740ae05682a412208aff07e830417c0b805802838a0e106082ec1700b0050027c127c5c1fc093037813c05f9701740ae05600af341820a004e824fe41e20c105f02f01700a0048f141820bb055027c127d00c10548290122088f207403401840bc05002080678819409e03e01d80bc05a00ed5c1c5002c001f20f4073831c171f20c906082a4148091fc07c83c01820410180082e803f01c00c10498070021abc2c009304001f40c2054028012404001fd5e16004982000fa06102f01500a00490104001c40dc050026810407c03801800b40410006082f81700ad04f8247b01820ad05502a7f81f80f9078030408203001065c07f03f018209f04980eb5785801900c104982000fa06102f01400900450106c832418a0b0050024411d0007f03e81d00dc05e02680f80777f04001c40dc06102f013408a0300107403041700ad05481b80a003e01800bc0400110075c0100071032814008a030b802000e206e03281140618d016c0ae02080ff1a02d815c0a8013ca008a03801800a404c00580030417c0b805782741238d816c0ae03f810407f0006082f81700ad0500246e810007a02080f8076030010007c03a00cfe05d02b813c04101fd0416c07602c00f8070037010007c03310038812406002000c804401d0006082f81700ad0548283f8126071037819009f0007083781b00c90608247fc1c20c105b024c06c01ed106683141820ad054f3f07f03f01e40f00408106000fe06e02f010407c03b01c00c005e02000f803bab1c0c1cc0e40330192400dc05001f00ec05e02d010007402200e,0x1852180617a0176e16d41665160115ab150414a1142313bf136912f81292122f11cc1176110510b9107a103e0fdb0f910f480ee60e840e5f0e150dcc0d760d1d0c900c030b790b220ae60a830a2a0983092d08bd083f079b074406ed06ae066f061805c10575051e0494044b03cd0369031202c90272021c01d3017a00d6008a0000)) else (if page < 19 then (0x38a0cc0640260126018f107703941a00c505876834019a0c806282c0150093048823b8a0f1068033c1920b605802bc1580a80498246fc17009302080c78a0cc06402b012602cbc03f01f00f006402701300930400073441920c505c02c01520a4ec06602c015a0aa052024c121e00e50498240082031bc03f81f80f806402d812609000863405702b0082031f8056024c12007802080c7b81d20e705802bc15808e0456483141700b00548298149820bf0498104063e00ac0498240082031f007002b012606002080c6000f106783141820bc05c02c0127d00b805802b4152088f004c024c1200410188062000f106483141820b805b02c015c0ad054f141a20cf04982440e15c0ac0498240082031ac04e024c08203dae05602601260410188063c015c0ac0498104063f20e90660314152093f0057024c120041018eaf2e8047813c09c04981780a804f01f00800097401f80e005d824c0c2041010dd007e038013e093048810407b0007e83e81e80ac04980eae812603ac680af054827c126036d5e093030817c0a804fbf05a6088038412605001800800320110076af0bf039012608003f81e40e406e03201780a803efd07c82b4152093ed67410bf03f81f20cd062830412608003f81b80c805e02a00f806e022fe07003381820a004f824c1210006102f013c092030017808003201180030817809a03c00e80640238d0182093048010406c031e406283041740b605702b4152093048f141c20c905802b01520a004e024c1239e0be050027c1279e0c1057828013e093afc110049814008a030010007c02200cd5e57e049815003e01d00d805c0090007c83c41dc0e40680314160093fd07c83c41c80d106283041270007e83c41dc0e40680314160093be02000fa0790360170083d58e0663407202a412607f03c81dc0c900078839019e0c506082b41270006082f815a0a902063406082bc15209301b7f03e017c0b805b824c06d5f812604f00f803c009abc2fe09304001fc0c205e02a014007c02000f803b58197438a061028813f57824c0be054027807f041780ac0500274126090,0x180e17c4177b16fe1666162a15e01562150c14a9146013ef13b0135a12f712a11265121c11c61155110c10b6102b0fe10f980f5c0f060ebd0e740e2b0d910d2b0cc50c6e0c4c0c000bb40b270a800a44095c08f9087c081907c0074306c50689064005c0054d04dc0479040803b1033102cd0283023701e1019500ee00a200560000) else (0x38a0b604c024c12005e01f00ec03e01d0087f03c016c09c04c024c12008002f010407802000f8070009f00f004f027013009304801e009a04101c00c3f81f00b604981dc0d4064fd07582f817809301d4d816c07601f00ec0700370137142000e1064830417c0a90498246d813c09302080fc077ee0e706082f815e0ad0477e03e018a0bc05c0290127f80f0060824c1020418003fc1e20e4070833018a0be05b02c0127f80f80660320126081020fe83c419e0c5058024c1030007c83601920c105802b81520a0020f5638184b80e206401f00ec06e030017803b841bc0c104f824c11d0007083781b80c906282824c0fe040017eae0e281572e871412607f02f813fe81820aa04980ea4c12004f017804001e004ba011005c027013009302800c00440110075d008802e0126050018004401c00ce4070024c0d40660320183f41f20c105c029012700078833c18a0c1054824f8a0fe07c030417c0b7049e3407b030417c09301b71419e09304881fc0be04fcf06082f813e093048f141c0093038814409f5f812604f017803c0090006082f01520a004881035783f01e009303680b7141820b1052824c123ac0cba1c5032eb032e87140e2051027ff03f01820be04980ea000fe07d037017807c03b017808003e01d0075d007c838018a0c1054024c12201ce2833c19a0b005682a012609104763408f030417e09302f00f804001f00e806401dfa0fa055024c075974afc1c5088024c0a0030010007402200ed5c1c5072eaf0b0038012608003c81780a004f026808003f7e417c0af054824c06df40be05e024c075c0c1c808003f81c80e206e03201780a004f01f00bc02200eeac703358197438a17007202000f2071037014006002fd6065d0e2801758197438a05e01f00ec06e01f00e8067f81f80be05e024c075abc1e009303681980c802ddf05b02b808203fbc050027413409404001840bc050018008002200ec6c5f905b02b808203fba05b02b808203f01de5e05d02d815c04101fe3605b02b808203f01dd702b012604101880a7c41d80e8068033c1600af,0x17c21737167915e2158c154314df146e142513cf1379133012a5124f11f9117b10ee10a5104e101f0ffa0fae0f720f1c0e8f0e1c0dc60d7d0d260ccf0c830c2c0be30b990b4d0af60aaa0a610a2f09e3099a09030890081f0785074906bc069705fd05b1057504b4040003ce034e030502ac027001cc0180013700eb009f00560000)))) else (if page < 23 then (if page < 21 then (0x8003e81e40ae0370100064029cfc1f00f207801e00e1400780300168074034019008803bd01820b805902b41520948003881b80a004d01e00c005a02400665c09702e815c0ac03700f806000e88013c09a030010007402200e8c01e40c202000c8058011b809a04501f00ec06e02f01680a7fc1fa0c105c028013e040b802000f20710370140060029b603f81e40e206e02f00f8070037019005b7017807c03701800bc05202000f806401d7807c038010007c03201600a0038011780b803e01d808003e01d00a003afc02b0150041018c001840bc04d022810407c03001680a4041c80d406603141820a905302901235c07c037017808003e01900b003801000788014008202d010007402200e8003081780b805001e008003a01a00a4001f40c205e02780b403a019008c001840bc04901c0064028011d0060824411c08c0444001820a904e8244081e008003e81c40dc04901680a4033f40e206e03401400600290130023e813c09a030016808003a01100763405702a00820318003e81e409a041016808003a0148003c41dc0ec0648314161c508003f01f20e106a032418209c048eae0e284a016c04c01800bc052024d5c1c5028813c023ab838a17004001c40dc06c02780c2000f607103701ac0a003e01800bc01dab838a17c08e02000fa07902080f806001d00cc001f40f2049022810407c03000e80675707140c2051027c600c2049014808003a0199e04901e00c004001d00d006402200ce283f81f00c806082f812604801b7883b817c0af054829811d74813009003081040438d016c0ae05402000fe07902f013c02dfe0eb05f02bc12603aafc093027804401e0048003081780a004d0168074033c00cc0570270126090040014009e030017008003ffc0f0057024c0e00408003e41e80e006402e01620a90528280127fc0ae04f024c08001e8003e41ec0f407003201700a905282801270006703041780b8050024c082031f00560278126041018807bc01580a80498104063c508003f81f20f407803801900c10578260127c20c1058024c08203de1066030412607c0260073841820930268107700f807603001780b405200e0066082e412607800c7e83ac1780b005782b4149fc0b6049810407e03b,0x1990192d18e11872181c179f172c16c81671160215ac154814be143513b9134a130b128112111188112410a710370fd40f8b0f410ed10e620df30db40d440ced0c6f0bfc0bbd0b4a0acd0a3309b60977092008a4083307dd0791071106c8067c06190575052c04a1045803cd035c030602bd022501dc0186014a00db009f00490000) else (if page < 22 then (0x1980c104982400c00410084001e20c505e02e01600af056828013a093fe07c03c01980b604c024c12006100f8043f413c0930488104042019e106703341900c105802b81260910440107e41e20e106683141820b0057024c112041f1072034418a093048c001fa0fb07a03c01c80e006602f01620a504e024e020f907803041260410184001fa0f907203801980c506082fc1600a704c024c11bf20e406603141820b0053029413a093048c001fa0fa07c838018a0c105e0270127c508003f41f20e907203801920c105e0270127f80f9078030413c09c0498104061f20f007203041560a90498240082031f907803a81c80bc05802b41540a9049fc83c01d60e4062830417c0bc05682a81480a104e024c082031fc07a83c018a0c104f0274126041018fd03041780bb057824c083fe0f9074039c1b00c1eac703358197438a17e0b801fc0e205e027810407c030017803b58197438a0e588018409203000c804401d1c02e010404001d00a0032740ba01f00f0076032006802fc81840bc058028010407c03c0180082fc08003f81e80dc04f020807e000e206e02e814009a045018008002200eeac703037819009e02feac7030a703380dc06402f014009e02b013803b2e87142c00e004982000fe04f00f806680079030810407c03c01800832e02e815c0ac04f027012007a02080ec0618d016c09e02080ff1a02b813c04101ffe83c81da0e6056c001fe0f207203781820be05782a411d740120010ba40c10508078038018aaa0e004f018003d740130018aaa0ae04c00b8031e40e607203341760b00568292aa83f813007e00c55507f03800fc060ba009e00f5d004e0072000f907903c41dc0e406803341610007903c41dc0e406803341600a9ff07903bc1c80aff207883bc1c80afba05a70115d22d4808bfc1e40ef072033fc81de0e406782be000f907883a01b00d005c02c3c81d40e60727c83841820be05e02c0141f00f007203201700b00548290111d00c805c02c015a0a904c02401097e81b00c1056028012807102080c40310006082ec1700b0050027e000f907a03c41b00b8054dd004e0260042011,0x18591803177816ee1698160e1584153b1496143f138d1303128511ed117d110010830fb80f3b0ee50e9c0dce0d9c0d450cee0c8a0c0e0baa0b200ad40a3a09ba095608c9088a084b080f0791076c072006e106bc067d061a05db059c0577055204e10470043403f803d303ae0372033602d202a3024d01dd016d00ed0096003f0000) else (0x174013a0930204001e20e4067832018a0b0057824c11d0006082f817809302000c405e011ba01c508f032012605e02780ec05e02000f806401d1e02f00dc05e02000f806401dfc0cc057024c0980408083041700ad054828013a0938f03f81f80c1049817804001f00b003af81780aa04980eba41a20cc062824ff81f00f7074835ae8071423c09302b015009e03e01d808003e01b007001bc015c0ac04980c4023fa0f007403301820b605702b012606102f01700a004f01d80c004001f00c8046000f107703901a00c505782b4127fe0cf050027c126091fe05702b01260400167e83c41dc0e406803141820b0049dd004e824c073fc0f8057024c0f0040f9078839019e0c506082a4127fc0fc072038019e0c506082a4126081fd07c82a414009d04982438a0e0049817c09e01fff07e83e419a09d049fe833415a09d049e342bf04441fe0fd07703901bc0c105f024c04001d00c8044009c50b00338126080030817c0a0020ba01c50b0033815209304001c00c205e0280046e807142c00ce04982000f206102f01740b2011e046c304981840be04fba01c50b0030412608003e81840ba05002780832e871419c093030804401ddace820f107203141820a804982040c2041fd07c83c41c80c506082bc12774438a0f80670270126061008803ae887142200f8070030414009c0498140082020008803b2e871422009c04c024c0a0030010004401d0007f83e01c80c105f02bc1560a9053824c11dc508803f419c0a90498184060011007f142200fc06702a412606102800c0023f80f906603141820a904982200820300107e033018a0c105682a41260888803341900c5060824c0a004f02400c005a020008803b8a0f00700338126071030013c092011bc03f81f00c805b027013009303880738019a0c104e824c123f80e00608274126091c685d0054824c08203f01dd80280124082030016808003a019008fe03e01c00c805602701260710208073fc1fa0c104980ea000f8070834019a0c806282c01500a004c024c123abc126073bf00a0049824408203dd5e101078830417c09303c81c80e006102c015008203e01c00df5783fc17c0bc04981f0075980c104c024c0c004100c5402000f204901c00c005202000ceaf0b0024c10007903881840bc0500100076000c205e02e013406002000e804401dfe0e106c034019e0c10506082fc15e093020807b3018209c049818008201c,0x1ba11b6f1af11a8019d91975192c18c8184a180e17d2179616e21699159a152914e01497142713f513ac134912cc1276122c11e311a710d910680fce0f340ee80e4e0df50d680d050c920bde0b510ab90a3b09bd093308d0081e07a0072206d90690063705bb053e0502045d043803ec031e02c5026f01ff017200f5009f00560000))) else (if page < 25 then (if page < 24 then (0xe2813400be20e505c02c0152088e203041700b004f0270130090c105c02b41520a60446483141700b005682a414d0007903c41da0ea072034418a0be05e02e01600af04980ebb583f81f8081020dd00f807803b01800b405402000e8068019ab819c0ba05702b013809003772035019e0cc06282c01520a004882381090007903c41dc0e906a034018a0b005482126c0b603f819c07c03801b80c805f748130090030808403bda0b105702ac1157003e81e40e204f01800b4053780b803e01d808003e01d00c803b8a0b604e026012609002f00f807601f0087f03f01e009c04c024c12004f01d807c031c5070833415e0a90498246d813809303b017809e03e01d80dc04001f00c80300091802480dc04001f00c80530415e0a004f824c123abcba00ba04e024c0a804f024810407602000f8064009c20c105c02c015e09304880ea7812408203b01b807c03a019e2824c09d1c030813407802d0100074033c80cf066032418a0b005782b0152093048ff03ac1820be04980eb1a03f81f80c1054824c08203fc105f02b815809301d6af06402d813809804981fc0fa07902f010407c03b010007f3016c09804981fc0fa07a03c81840bc03c01b0083f81f80c104981fc08203fc680fd07582f015209302080fff41e20e70668304152091fd07803ac1780b0054824c120041018fe83c41dc0ec06483041600a9ff07e83e01cc0e006603141820b0054824c1200418003e01c20dc06683201820a90498247e01c20c506082a413a09304867030416e0ae04f824c1218d038a0e406082e816e0ae0498104063c08d5c5d00e284701820b7049815c09e03b010007c03b3a05d00f807803b011806bfc16e093d5e5d008f027012605402780f804001f0024001fe0e4070837019e0c5050024f8a09e04981840be04fe283c0126061028813f8a09304801840a204fc804c024c0f206102cc001f00cc06082f816009303c81840bc05002080f807803001000732e87141f00e406082f813e093040018409e041008ff83f41c20c10498078039c507c02e013809804981e00c205001d80e0060020008803bfc1c20c105f02bc122040ff07803041700af054024c0c0041018e5d0e2858012608003c818409e020d6065d0e282000fa07903081780a003c00e8066000f107703b41a00c5056824f57847812605e02e81640a803e010007c01dc50b003e01980c804982000c2050027808003ffc0ae049810407e03b,0x1bc81ba51b5c1af81aaf1a59199a195b18d1186b17e1175616e51699165d15f9158a14ff1475141e136d131612cd121911b61154113110cd10430ffa0f940f4b0e8a0de60d900d2a0cd40c570bf40b500ad20a6f0a19099908e5088e086c07df076e072406da06900647056e04c7047103b2035c02df026c01d2016e00e100490000) else (0x10007883a01c80cf06282b4127f80e0057024c1020410176c307f024c0be04f00feaf2bf044412606e02a014009e03e010007c02200e0027e83c41dc0e4070834018a0b0049ec20e283532e87142fc0e404982000fe07d01f7f03f01f00cc06402d815809d049eaf06602d812607f03e81e40c204101d80dff01da0bc05702b012603ae285041fc0fc07c03c016c09304001c007803bfa07703b01d60cf06682ab5783f01c009302e8076e8047013c09c04c017008203bd5e1c504981fc0ee06a02d00df57997438a17e072024c10007f03e80fbc419e0be05b02bc12609101d7563819ac0cba1c503c81c409e04902080f80780380180083f41b809d0498233fc1fa0f907203701b00c102080c00410007e83e41e80f007383901b00c8060f101fc09804981f8041c406082c01237e8ba20ac0540097fc19e0be05802bc1540918e013407602000f8074029f40c205e02c014008203e01c00c0041dc0ed075839817c0b605802bc1518d8ba20ae0540104063c507e03e41820be05d82d815e0410180082000fd07c83ac1b80c18003641ac0d4064030417c0b805802771a02e816c0ae05602000f404101d80c004174813c0980480104043b20d606a03201820a1048c001b20d606a03201820be05c02b4123fe0f907a030416c0b00520274128091ba409e04e026008202100c7f83e41c80cc06082c015a0a90488213fc1f20f106683041237481380980308104043c506e83341900b005402801300919700f806002f011803b1a04b81820bb04d025807c03a01b00c005e00e8f01fc09e03e01d808003e01d008df810007f03d01e409e03e01bd800fa06102f016008201dba409e04e0260120021ba409e04e02600c2021ec06082c015a0aa0527283141780b005682abc81cc0cd05e02c015a0aa048de010007903b019408a038e203041600a0fd07c839c1c20c105802a414c0980480218109f60f707903bc1c9400760300100074032011007002ff41f20f607403067812407c037010007c03401900a7141ec0b805b82c814c0968003f81e40e806e034017807c0378003f41ca0dc06282f38183c00e1fa0f107703a01a00b0,0x187d181917c3177716c31653162e15bb154b14be146813d0137a132e12c8126211e2117f10be108210050f870f3d0f0d0ece0e780e210da50d350ce90c5e0c140b960b090abd0a6709e9096c09130896084d08010790074606ac063b05d70580053404e8049f045603f3039c036c02d50299022a01ee017f012800b8006e00490000)) else (if page < 26 then (0xfe057027812601eae049824009e01f007fe024c10207f03c8103a083f01f009304081ff8a0fc070024c120080030817807c03b00f8076c20f805b02b012609004001fc0f404f02080f8078020e283f81f00e005b027012603e0100072000fa07a03081780a003b010007c03b900c5049824009e04500f803efc0fc04982000fe07c03701900bc03e01d80df8a0fe057827812601efe07e03c015809c049824009e03b016007fb817c0ba05b02c015e0ac054024c11db80d006403141740ac055824c1196c0ae04981fc07e036e283f81820b804981f8074036fd07c83c41c80c506082e8160093e285f82c013a09b03f81f00e006082e817009304801fc0a803e01b808003e01dcba1c507c038012608003d01b80d80660320120054020e283f81e00cf06082bc130093e283f81820b7057824c07574038a17f049817807c03b010007c03bc504981fc0bc03e01d80dc03e01d00cf141fc09804981f808003e01d80dc03e019e284781820bf05b0260126036017007c03bc509d04781fc09804980f807603700f8077f81fa0f907b03141820ba05b02601279e0af049807be41e20cf0628304160093afc16104980ec06e02000e8064022004d5e09304001840bc05402800ec06e02000e8066000c205e02d814007602000e80538a0fe07e03c018209304001f00c205e0260080032014008f102020fe07803801820980498083f41f20e406082f815e0a804981038a0f806082dc15e09380030417c0bc05782a40810006082e015e0a004e824c1200408003f81fa0f9072038418a0bc05d02e016c093cba1c50b003e012608003080838a17e0bc05801fc0f807002d812608001f00e0040019e285f81fc0f807002d812608003000fb5784001fe0f8077037812607b032016c0777e017c0af049810407b7e05f02bc15209304001e408203e01eeaf2fc85841f00a904982000f206102a010407e03c01765d0b803f012607102080c32e824c0e206e03081780a004101f00e006001df907802b812607c02080c7f013809302080f7f81e00e00498204083900c505e02e014009d049ff02d812604101f807f2e974038a11e04e024c07c02000ff0236184781b40d602f013c07c02000f807403200ecba11e04e026012604101f00ec06e02000ff1425c0ff057027c12609003880f806001097019c09e03e01800bc05200ee004e0260126041010eaf32e87142c009304001fc0fa06102f00838a0fe070024c0bf97438a0b605602a012606e01f00ec06002f011003fab1c0cd605f90e284b816c0ae039013c07c03001780b402400e0024001fa0f9075838419a0bc,0x1dac1d701d271cde1c921bfa1b481aca1a4d19ea19521908187e18011791174816e41674157414c0145c140513851307127c11f1116610e910ba10640fe40f4a0eda0e1b0daa0d3a0cf00c990c280b900b2a0a7809fa096d092108a307ef079606fc06a6066a062105cb0582050f046803db035002ec02a3021601d9013200570000) else (0x1ab838a0c506082a0126091020807ff81c00c1052024c102041e2e0c105702b012605e02780f806e03001780b404c02000f80675707141820ad054024c123820af056824c075ab838a09c02f013c08203b01b808003e019ba00c1057824c12201ee284781c009302080dc03e01900771707f839018a0c1056824c12206f02780bf8b98d01f20e4070033818a0c105702b414009f049824409e04101800a71a07141f00f0072034019e0c105782b412609101c7883901c20cf062830415a093e2838419a0b005682a0140098048821304132093d5e0fc078024c102061d5e0f8078024c102041e006602b813c09c04982400bc04f01f00ec05c020e283f81900c105f028013e093048f101fc0f806082b8127e00ae04e024c12003100e7141f80f8070033015c09e04e024c12008003c00c00410007d03d01e40c205e028013408a03c0104001fe0f107203401920bc05c02c0127fe0c8060828013e0930488130083f80f9078030415c0930480104041fe0f907903c41c80cd06082a7fc1e20e407083341820a9049ff830415c0ac04980ebfc1e20e40678304152093e28380126090028ff024c12007102000c405ffc0c8057024c090040fc05d02b812607f038813c08003b016807c035c507f03c019c0ba05702b013809304801c38a0c105d82e016e093fe07002b81260600207f02b813809302000738a11e07c038019c0ae04e024c12005e01f00ec04001fb6057027812603f01dc001fe0fd07c03b81d60d605f02da000ff07e83e01dc0de068033c1980c605b024c11d780ba05802b815a0a4046022b8a0f0070032015c09304802000d805e02800f8076030010007c03b0007f83e81f00de06b02f816dc506702b812609003080b801dc507f03801920ae04e024c10007f02000f804001f,0x1475140213ac12de1285124911bc117010ff10720f8a0ee30e800e020de00d940d480ca40c330be90b930ae10a5709d9096908f90896083307ea07940757070106b806210596054c050304ba040803bf034e02a90246016d010900a50000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1710 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9688 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002200000100000a000000000000000000020000000080000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9689 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9689 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9689 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9689 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9689 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9689 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9689 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9689 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9689 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9689 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9689 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9689 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9689 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9689 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9689 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9689 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9689 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9689 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9689 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9689 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9689 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9689 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9689 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9689 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9689 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9689 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 46, refAt (1664+i.val)<9689 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1710) : refAt i<9689 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9689, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1710) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9689, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1710
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x451003ac0c0c00eb0571003ac108c00eb044f003ac085400eb0443003ac31d400eb0bcd003ac350400eb0505003ac140400eb04fd003ac13e400eb04f5003ac2abc00eb0457003ac243400eb0d4f003ac31ec00eb0061003ac2a3c00eb0071003ac01d4029700cd00a5c2dfc02970cd100a5c334c15450075802e801d60a0a00758280801d609fa00758486801d608ae007584d1801d608860075810a801d6084600758228801d6065a00758181801d6089e007582b8801d600c200758547801d600e2007581e5801d60b360075818a801d608a6007582d3801d60dae0075863a801d6179a0075827c801d609ea007586a7801d618f6007586a0801d6155e0075800d801d607ba007583ad801d614120075801e801d60182007586a8801d6164200758665801d6096a007584fc801d60146007580d9801d60296007580c7832ba00e3093d0038c0884178d0061814e8018603fe0656802ec115400bb0451002ec114c00bb0759002ec268c00bb075b002ec147400bb08cb002ec0cb400bb0505002ec140400bb04fd002ec13e400bb04f5002ec350400bb0423002ec355400bb0753002ec1c8400bb050d002ec2dfc00bb0aa3002ec017400c300610038c0c0c00e3000d0038c113c00e3027b0038c01c400eb020f003ac336400eb0cc7003ac32e412f10071827c801c609ea007185bf801c6154600718286801c60942007185e6801c60e96007184ed801c6010a0071846d801c60e76007181bf801c60ba20071854c801c609e6007184de801c600e200758552801d613820075817f801d6044600758503824f200e304a10038c1d2c00e300850038c114400e30c750038c2f3400e30d410038c13e400e304f50038c2abc00e304550038c114c00e3042b0038c10b400e3003b0038c31ec00e308fd0038c299c00e30c930038c281c00e3007f0038c30a412790061802e801860a0a006182808018609fa0061827c801861aaa006183a98018609ea006183908018616fe006185518018607f2006186a080186155e006181e2801860a1a00618250801860792006181f28018608aa006182288018608a6006183ac801861346006183ad801860a3a006184658018618ea006185e6801860656006183aa801860f0a006182458018604f20061800280186092600618038801860e96006184ed80186010a0061839d8018606fe006182e88018615320061827980186137a006180ad8018600ea006180f180186154a0061801d8018618f60061847e8018619260061801b8018600c20175835b81a6200eb073b003ac13f400eb04f9003ac1d4c00eb074b003ac021400eb0d41003ac13d400eb0aaf003ac001400eb03c9003ac0f9400eb0455003ac114400eb0453003ac1d6400eb077f003ac294400eb02df003ac18a400eb0219003ac20ac00eb0127003ac1f0400eb0159003ac05d400eb0075015ec21cc057b05a3015ec1a6c057b06df015ec20b4057b0515015ec0bcc057b08d9015ec0af4134d015b83a58056e13b6015b839d8056e0ba2015b827c8056e09ea015b85bf8056e1546015b82508056e08a2015b863a8056e179a015b86a08056e155e015b81718056e08aa015b82298056e05d6015b80fd8056e0b92015b85a88056e1a2a015b847e8056e1462015b801b8324a00e302790038c122c00e3032d0038c350400e304570038c109c00e3020f0038c2a4c00e301e50038c336400e3097b0038c331c00e309810038c25940c09005d8282801760a02005d827e8017609f2005d86aa801760ea6005d827a801760e42005d85bf801761546005d81fc801761a82005d855780176078a005d8286801760942005d81e48017607ca005d84d180176065a005d822a8017608a2005d8229801760eb2005d83bf8017608ae005d821280176174a005d854a801760e9a005d845180176154a005d801d801761082005d83aa801760f0a005d82458017604f2005d80028017617ae005d82498017600ba007180388056e1066015b83a58056e041e015b80f28056e045a015b82b58056e098e015b84bd8056e0c52015b85288056e05e6015b81778056e0daa015b82348056e0c66015b861d8056e05be015b834d8056e0d42015b856c8056e012e015b80ad829f210830ba50420c1d3410830d410420c13e4108304f50420c2abc1083050d0420c228c10830aa50420c006c10830b7f0420c2a8c1083003b0420c115c10830a950420c1d4c108303f90420c0f14108304a10420c0f941083032d0420c109c108304230420c1144108303030420c00341083044f0420c17f41083027b0420c23c41083020f0420c07941083022d0420c339c10830a510420c2e3c1083059b0420c0b7410830b190420c19dc108300330420c2f2c1083084101d8423c61a8208f1827c823c609ea08f18557823c6007608f183a9823c607f208f18250823c60e9608f1847e823c61a4a08f18042823c60b3608f183c7823c600520bf08451c07cc16c10721825081c860a0a0721828081c8609fa0721827c81c861aaa072183a981c860792072185e681c8609ea0721853081c8607e6072186ad81c86154a072186a781c8611ca072183a581c860e4208a385d28228e1a4a08a38451823c6114a08f183b7823c6010208f18041823c60b520a3e8390c14140e4305010390c13f40e4304f90390c13d40e430d5b0390c353c0e43074b0390c35540e430aa50390c23940e4302e30390c17240e4307530390c0fcc0e430a610390c0cb40e430bcd0390c0cac0e43032f0390c12840e4303c90390c11540e4304510390c114c0e4307590390c268c0e43075b0390c14740e43042b0390c10b40e4308db0390c35740e4305670390c12640e43047f0390c0b840e4302ff0390c08a40e43067f0390c23c40e4300830390435760a0a0d5d82808357609fa0d5d827c8357609ea0d5d86ad835761a9e0d5d8171835760b920d5d855283576065a0d5d85e68357606560d5d8197835761a820d5d8504835760eaa0d5d82458357609260d5d869c83576046e0af686adc356c0659) (ReplayFast.packedGroup 3 0x17580ba8063e16fe018f86898063e078a018f801d8063e0fd2018f801c8313202eb04fd00bac1d2c02eb00d100bac166c02eb0bcd00bac004c02eb045100bac31d402eb0c7b00bac350402eb04f900bac13d402eb0aaf00bac0f8402eb0a0900bac00f402eb03eb00bac2eac02eb015b00bac03c402eb007f00bac03a402eb0a7500bac12d402eb093302534056e179a015b83ee8056e0fe2015b83448056e00320b6880a5c13f40297074b00a5c03440297059b00a5c2f340297001300a5c0cb402970d4100a5c13e4029704f500a5c2abc029705a700a5c249c0297075300a5c052c02b7008700adc282402b70d4d00adc01fc14e9014b80688052e13b60cd0803ac268c00eb005d003ac0cb400eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42300bac114402eb032d00bac268c02eb030300bac113c02eb0bcd00bac350402eb0aaf00bac345402eb0a3300bac04e402eb048700bac04c402eb032900bac2d5402eb0b5900bac11e40df5014b85e68052e09fa014b83a58052e0026014b82288052e18ea014b863d8052e1a82014b827c8052e09ea014b85578052e01a2014b80a5805d60e9a) (ReplayFast.packedGroup 1 0xbac0c1c02eb050500bac140402eb04fd00bac13e402eb04f500bac2dfc02eb0d1300bac143402eb))))
def a0 : List (Nat × Nat) := [(46,0xd5c1c506082a0126091), (48,0x39c1920b805802bc152088), (56,0x1fc0eb06082bc12603a), (58,0x35707141fc0c1057824c12204d), (165,0xcb81c507f03901820ae054824c12206e02a013407601f), (173,0x2e8071423c09302f015007c03b010007c03200e), (186,0xd5c1c50b003f81c00c105702a412605e02c8134080020), (1105,0x1fe0cf060827c126091)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff008bc133c022f04d9008bc1434022f02e106a64042e0076010b8066821ba01db0d410076c13e401db04f50076c2abc01db003b0076c2e9401db074d0076c1d2c01db00d50076c2f3401db00130076c110c01db010f0076c302c01db0b510076c00a401db01fb0076c0b3c01db093d0076c349401db0225044840346091600d181818034605c600d18552803460b9200d18451803461a5a050c803ac017400eb0455003ac114400eb0453003ac1d6400eb09a3003ac1d6c00eb051d003ac2f3400eb0d41003ac141400eb0501003ac13f400eb04f9003ac13d400eb0aaf003ac01d401a307550068c1e1401a300d10076c03b40217074b0085c236c021701190085c0f14021700450085c042c022d0119817180466085201198216804661546011982ea804660896011980ef81972022f032d008bc2f34022f032b008bc0cbc022f048b008bc0854022f0443008bc0b8c022f0455008bc114c022f042b008bc10b4022f0aa5008bc1724022f0d39008bc23cc022f023b008bc25dc022f0233008bc088c022f0229008bc1834022f0567008bc0a0c022f0af7008bc189c022f026d008bc2ec4022f0cb3008bc2bd41189010b827e8042e0e96010b82458042e0886010b82288042e18ea010b85e68042e1a82010b827c8042e09ea010b85578042e084e010b863d8042e0026010b83df8042e021e010b83a68042e1a2e010b85d58042e127a010b84708042e14ea010b803f82de201db0d410076c141401db05010076c13f401db04f90076c13d401db0aaf0076c034401db03e10076c01d401db07850076c1d5401db005d0076c268c01db04510076c31d401db0bcd0076c115c01db090d0076c353c01db0bdb0076c006c01db0c7b0076c00f401db00c10076c2c8c01db0d510076c2a8c01db093d0076c354c01db00710076c0f1401db03f50076c088401db0a8f0076c1acc01db09b10076c03b4021701410085c2ee402170c9b0085c03a4021706b904ae4034600ea00d183c2803460eaa00d1802e80346134600d182288034618ea00d185e680346065a00d186a0803460a0a00d182808034609fa00d1827c8034609ea00d1855780346092a00d182868034616fe00d1855180346078a00d180688042e121a010b86a78042e17b6010b866c8042e0b4e010b81ee8042e0036010b863d8042e0076010b84e48042e16ae010b83598042e0652010b80a08042e0312010b80d48042e0d72010b86578042e01ae0aa68068c350401a305050068c140401a304fd0068c13e401a304f50068c2abc01a30b7f0068c2a8c01a303c50068c01d401a307550068c122c01a307850068c017401a302150068c110c01a304550068c114401a304530068c1d6401a309a30068c1d6c01a3051d0068c232c01a30c750068c2f3401a304270068c1d2c01a308db0068c276c01a3073b0068c0dfc01a305d10068c2a6401a304f30068c26f401a3010b0068c2a9401a30c7b0068c00ec01a3010f0068c1d3401a30ce10068c345c01a30b790068c0344022f0be1008bc0fbc022f0029008bc2384022f08d9008bc00e4022f00b5008bc1344022f0ba9008bc148c022f040b028d4043e17ae010f801b82dda02170bcd0085c1d2c021704f90085c13d4021709db0085c0dfc02170a990085c13cc021709bd0085c350402170aaf0085c2dfc02170aa30085c0f140217050d0085c09e40217048b0085c109c021704250085c108c021701f30085c34e4021705f70085c078c021706270085c0bfc021702230085c08a402170d150085c18a4021701e10085c24f40217074d0085c011c0217012f0085c0b74021707530085c1e3c021703dd0085c19e4021700330085c01ec021707a50085c1a1c021700550289401d600ba0075810a801d608aa00758228801d608a6007583ac801d61346007583ad801d60a3a007585e6801d6065a00758195801d60a0a00758280801d609fa0075827c801d609ea00758171801d6084600758181801d600ea010b83a58042e11b6010b80858043e154a010f82e48043e021e011782868045e03c60bec8087c1144021f03030087c15c4021f02150087c110c021f04fd0087c13e4021f04550087c114c021f042b0087c1094021f042d0087c0cbc021f0a090087c2c4c021f05670087c1264021f047f0087c0b84021f02ff0087c25dc021f02230087c08a4021f093d0087c249c021f07530087c1e3c021f0a750087c020c021f05a90087c0bb4021f0a5d0087c1bb40d99010b822a8042e08a2010b82298042e0eb2010b84d18042e0eb6010b828e8042e179a010b82828042e0a02010b827e8042e00ea010b83a58042e11b6010b802e8042e065a010b81818042e0ae2010b82118042e089e010b82218042e1196010b84ec8042e18ea010b81958042e1a82010b827c8042e09ea010b85578042e084e010b82128042e05ca010b81748042e18f6010b80098042e0296010b849e8042e1a2e010b83a68042e07ba010b800d8042e01aa010b80ba8042e065e010b85048042e007a010b86a68042e0b0e010b803f8042e0156010b808e8042e09ae010b854c8042e09e6010b808a8042e022e010b808d8042e0216010f808780466021a011982898046600aa011981df8046614b60119808480466014a0119820f81502022f0303008bc0854022f0443008bc2f34022f0427008bc108c022f0305008bc0484022f09bf008bc2944022f0629008bc0eac022f01f7008bc19b40bf90115808c80456022a011680bac141402eb050100bac13f402eb005d00bac110c02eb09a300bac276402eb007500bac115402eb045100bac114c02eb075900bac1d6c02eb051d00bac2f3402eb074b00bac236c02eb014b00bac24f402eb0d1700bac1d3402eb044700bac004c02eb0c7500bac31ec02eb032d00bac0c0c02eb057100bac108c02eb044f00bac085402eb0d4100bac13e402eb04f500bac2abc02eb0b7f00bac344c02eb003b00bac2ddc02eb003700bac051402eb083500bac05d4031f01fb00c7c2494031f09bb00c7c0b541655) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14b83a98052e16a2014b81648052e11be014b850a8052e045a014b83a58052e0b0e014b86ab8052e0d5e014b81778052e16da0656808ec00ec023b0029008ec3134023b0039024f4045e0846011782288045e065a011782278045e08860117822b8045e0b36011782238045e044a0117858c8045e133a011785958045e057e011786928045e00c20a8e8076c141401db05010076c13f401db00750076c2e9401db074d0076c017401db02150076c268c01db0bcd0076c350401db04f90076c13d401db0aaf0076c115c01db03030076c046401db07850076c034401db003b0076c2f5c01db00370076c03b4022f022d008bc2a74022f0bdb008bc2d44022f010b008bc24f4022f0a25008bc2a3c022f) (ReplayFast.packedGroup 2 0x14b85d28052e0e9a014b810a8052e0886014b85e68052e065a014b81958052e1a82014b827c8052e09ea014b85578052e05c6014b822a8052e0852014b82288052e085a014b81748052e0036014b80668052e023a014b85518052e0baa014b85bf8052e0896014b83d18052e0dba014b81978052e1412014b801e8052e0c72))))
def a1 : List (Nat × Nat) := [(58,0xd5c1c507f0304126091), (104,0x2e807141fe0cd060824c12201e), (118,0x1ab838a0cd060824c122014), (133,0x17809203b01b807c03a019), (135,0x5e02480dc05e02000f806402800e), (138,0xa703380dc05e027813408c00e), (139,0x38a0ff07203301820bb05802a4126088), (140,0xba00cd060824c12201c), (142,0x4f02680f807601f00e806402c014), (165,0x1c5cc681c507f83301920c1054824c12208802680ec03e014)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bf013fc33cc04ff03f5013fc2c2404ff014d013fc06ec04ff00e9013fc136c04ff07ed013fc026c04ff04a1013fc06cc04ff08e301c14078e00e601e381908078e197201e3802e8078e029601e384078078e0f1201e382e88078e0e7601e380768078e0a1a01e380ba8078e0e6a01e380648078e08a201e3863a8078e179a01e3863d8078e08a601e3822a8078e0c6201e386a08078e03c6027f8245809fe11ae027f8321809fe0986027f8311809fe0e6e027f84df809fe19e6027f85cc809fe07ea027f8566809fe0fc2027f804d809fe013e027f80bf809fe0706027f84718128203c7007300f1c0c8403c70cb900f1c03b403c7050d00f1c0f8c03c70bcd00f1c017403c7078900f1c174403c7073b00f1c052c03c7080f00f1c05a403c701cd00f1c05d403c7073500f1c032403c7045100f1c31d403c70c7b00f1c114c03c7045500f1c18c403c7032b00f1c06cc03c7017f00f1c1fb403c701b500f1c06ec03c701bd00f1c1cb403c7015100f1c077c03c7059900f1c18fc03c7069300f1c24f403c70d5300f1c01c403c705ef00f1c0c1c03c7031d00f1c111c03c70adb00f1c17ec03c7075f00f1c196c03c7032300f1c1cdc03c7030900f1c010410d101df80398077e179a01df80b48077e039a01df80648077e00ba01df86a08077e0b3601df81f58077e079601df84028077e003601df80118077e161a01df81a98077e102a01df80208077e0eca049080a8c108c02a3045100a8c01cc02a3032d00a8c113c02a3020f00a8c115c02a3005d00a8c2c5402a3050f00a8c1e2402a3032b00a8c104c02a3015700a8c054403bf04a100efc220c03bf044300efc15c400c101b38039806ce179a01b380b4806ce039a01b38064806ce00ba01b3858a806ce065a01b38195806ce1a8201b381a7806ce0e9a01b38406806ce073201b3827e806ce01fe01b38504806ce158601b380dd824d20297007300a5c03b40297050d00a5c05d40297073500a5c083c0297005d00a5c1e24029705d100a5c0cb40297045700a5c2a6c0297018f00a5c32e40297014b02da4063e05ae091a80bac07cc17a9014b80398052e00ba014b83c48052e0ba2014b81968052e041e014b822b8052e1536014b85ae8052e0bde014b82108052e02960175839d805d600ea0175849e805d6033201758076805d60a1a017581fb805d6177a017583b5805d617e601758228805d618ea017585e6805d61a820175822a805d608a601758174805d618f601758318805d602ea018f816d8063e1642018f82b68063e0e6e018f863782efa02eb0d4100bac1cfc02eb042300bac114402eb007300bac0cb402eb044f00bac017402eb078900bac174402eb020f00bac115c02eb0a9b00bac2d7402eb05ef00bac0fdc02eb045500bac2d8c02eb0a4300bac187402eb06f500bac0c5c02eb04cd00bac180402eb026300bac210c02eb0c4900bac134c02eb01a300bac08d402eb097700bac2c8402eb056d00744052e00e6014b81968052e041e014b822b8052e1536014b85ae8052e00ea014b849e8052e01da014b82868052e00ba014b83c48052e0ba2014b839d8052e177a014b82f78052e0916014b80ba8052e0312014b865c8052a031302d70550405d600e601758076805d60a1a0175839a805d61606017580f9834e20297045300a5c01cc0297048b00a5c35040297045100a5c190c0297005d00a5c1e24029705d100a5c16d40297050d00a5c1cec02970c7500a5c2f340297045500a5c0ba402970c7b00a5c18c40297014b00bac07ec02eb02db03114052e00e6014b82458052e00ba014b86a08052e1646014b82b682f0201db020f0076c01cc01db005d0076c1e2401db05d10076c1cec01db0bcd0076c0cb401db0d410076c079401db0cd90076c332401db09c30076c331c01db027f0076c0acc01db0cb90076c16d401db097d0076c2d7401db05ef0076c33e401db00750076c24f401db00d30076c066401db00ed00a5c122c02970b7d00a5c0b6c02970b2300a5c15b40297073700a5c33cc02970b9900a5c04ec0297002900a5c215c0fd500ed8039803b61a8200ed866c803b604fe00ed8196803b6041e00ed8159803b612fa00ed85ae803b600ea00ed849e803b600ba00ed83c4803b60ba200ed82f7803b6198e00ed865c803b6199200ed8211803b608a200ed8227803b601da014b85e4825e201db00730076c017401db07890076c174401db073b0076c066401db03f10076c034c01db05b50076c2f3401db09c30076c0cb401db0d410076c1b7401db0d450076c15b401db07370076c33cc01db0bbf0076c05fc0f9d007582cd801d6088e00758110812fa00e705090039c176c00e7071f0039c1eac00e70c530039c2e9400e7020f05ac401761a82005d8282801760a02005d827e8017609f2005d827a80176155e005d81718017608aa005d82148017608a2005d8216801760656005d819680176179a005d84d18017600ba00738221801ce042a0073803a801ce174a007383a6801ce01da007381eb801ce07b6007381e2801ce1546007382ea801ce0232007385bf801ce0896007383d1801ce0dba0073832e801ce0eaa007382b8801ce065e00738504801ce0c72007383a9801ce05be0073808b801ce05920073846f801ce142a00738117801ce045a00738552801ce0e960073846c801ce16a200738009801ce0d3600738039820fa01db0d410076c141401db05010076c13f401db04f90076c13d401db0aaf0076c01d401db0ba50076c1d3401db03dd0076c017401db02150076c110c01db04550076c114401db04530076c1d6401db09a30076c1d6c01db051d0076c0cb401db02e30076c109c01db04230076c03b40297044f00a5c1d540297057100a5c045c0297093d00a5c052c02eb0aa500bac172402eb0d4f00bac126c02eb022f00bac228c02eb074b00bac249c02eb08df00bac143402eb075300bac25a402eb0b2100bac230c02eb004500bac003402eb05fd00bac2cb402eb062500bac128c02eb097100bac0bb410cd) (ReplayFast.packedGroup 3 0xac3027e40ace02ea02b3803980ace01da02b3828680ace1a8202b3813f80ace11ae02b3826180ace091602b3819080ace197202b385e680ace00ba02b383c480ace0ba202b3839d80ace02d202b380e680ace0e6a02b3806480ace08a202b3863a80ace18f602b3858a80ace065a02b3819580ace0bc202b3828380ace0a0602b3827f80ace0e9a02b3829780ace101a02b3851680ace09fa02b3827a80ace01f602b3864a80ace035a0934813fc01cc04ff0321013fc32e404ff00ed013fc143404ff03e3013fc2f3404ff005d013fc1e2404ff05d1013fc1cec04ff0169013fc073404ff0175013fc1cd404ff00c9013fc114404ff0c75013fc31ec04ff02eb013fc07ec04ff01f7013fc1cdc04ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20f015ec0bdc057b0d41015ec1784057b0507015ec140c057b04ff015ec13ec057b0453015ec10a4057b048b015ec235c057b0643015ec130c057b02b3015ec1fb4057b01b7015ec06b4057b01b5015ec06ec057b01bd015ec1f8c057b0b25015ec0fd4057b0ccd015ec03a4057b093d015ec354c057b0bd1015ec027c057b078b015ec2a1c057b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xed015ec1434057b03e3015ec2f34057b005d015ec1e24057b05d1015ec1cec057b0169015ec0734057b0175015ec1cd4057b00c9015ec1144057b0c75015ec31ec057b) (ReplayFast.packedGroup 0 0x57b027f015ec01cc057b0321015ec32e4057b))))))
def a2 : List (Nat × Nat) := [(46,0x6ae0e28304126091), (57,0xe20304126091), (58,0x7141fc0fc06082ec15e093), (118,0x1fc0cf06082bc126091), (165,0x7f03c41c80d006082bc126091), (168,0xe4066030415e09304881e40e2069), (186,0xc1057827c126091), (196,0xf907903c41dc0e406803341820b0), (199,0xf907883b81c80d00628304160093), (217,0xe4066030416c09304881fc0f207102f010406c01f), (239,0x16009d03301820b604982440fe07603881780a804101d80e006e01f), (241,0x2000fe07203401820af050024c122079), (319,0xfe072030415e0a104982440f2071), (345,0x3f81c80cd06082f815e09304881e40e2036), (350,0x3f81c80cd06082f81700af04982440f2071)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73b00a5c03b4029705e100a5c2b54029704fd00a5c1d2c029709db00a5c0724029704f900a5c13d4029704b100a5c3504029704ad00a5c25fc029703e900a5c114402970c7500a5c2f340297032d00a5c31ec0297014b00d9c2a8c036701b300dec1324037b044900dec1134037b023300dec25d4037b0bc300dec1fec0bdd01b383a5806ce13b601b380e4806ce046a01b38221806ce088201b384e2806ce00360a2680a5c01cc02970bcd00a5c03b4029705e100a5c2b54029704fd00a5c1d2c0297001300a5c114402970c7500a5c31ec0297005d00a5c1e24029705d100a5c1cec029709db00a5c031c029703b700a5c236c0297045b00a5c0cb40297044b00a5c1b74029704c900a5c25a4029704ab00a5c08d40297088505b7403b600e600ed802e803b60f1200ed82e8803b60e7600ed8228803b618ea00ed85e6803b6065a00ed8171803b61a8200ed82f0803b601da014b82868052e02ea014b839a8052e18f6014b80648052e029601b38256806ce096201b3856a806ce12fe01b3813f806ce09fa01b381f0806ce09f201b3827a806ce036601bd865c806f60b6a01bd83a6806f6039201bd80bf806f6037a01df85518077e0baa01df82258077e0dba01df864c8077e162601df86388077e088601df82c78077e14c201df82d78077e112a00e880dec0724037b05e100dec2b54037b04fd00dec13e4037b04b100dec3504037b04ad00dec25fc037b03e100dec09fc037b00c900dec2f34037b032d00dec0fd4037b0cd300dec24f4037b0d5300dec111c037b0adb00dec1324037b032300dec110c037b0c2500dec2984037b01b70074406ce0bc201b38039806ce029601b3856a806ce09fa01b3827c806ce09ea01b38076806ce0a1a01b380ba806ce0e6a01b38258806ce04fe01b38196806ce08c601b38187806ce00ba01b383c4806ce0ba201b3839d806ce019201b38228806ce18ea01b385e6806ce18f601b3822b806ce162a01b38287806ce0ed601b38222806ce139601b38264806ce0bde01b385f9806ce00ea01b38225806ce127a01b38551806ce19aa077880a5c11440297007300a5c31d402970bcd00a5c03b40297050d00a5c05d40297073500a5c31ec0297005d00a5c1e24029705d100a5c1cec0297032d00a5c108c0297014b00d9c0c1403670af300d9c203c036701cd00d9c06f40367044f00d9c09fc03670b6d00d9c0a1c0367025d00d9c1cdc036701b300efc0c8403bf06db00efc077c056700750159c2c84056702bf049e406ce00e601b3802e806ce0e6e01b3813f806ce179a01b380b4806ce039a01b38064806ce0f1201b382e8806ce1a8201b3865c806ce0b6a01b380d980ace0fda02b382e380ace037602b384d080d4a037b007300dec0174037b032d00dec052c037b0af300dec203c037b078900dec1744037b073b00dec03b4037b050d00dec05d4037b073500dec0324037b02f700dec2f34037b0d4100dec122c037b028300dec2c8c037b073700dec130c037b03bf00dec0c84037b0b9900dec32e4037b0cf300dec1f84037b070100dec05fc037b014500dec333c0565014b80768052e08a6014b822a8052e02ea014b83188052e00e6014b82868052e00ba014b83c48052e0ba2014b86a08052e029601bd80de80c560b6a0315818a80f3e091603cf81e780f5e164603d7826180efe00e603bf802e80efe101e03bf85e680efe137e03bf839b80efe0f1203bf82e880efe0b6a03bf839d80efe02d203bf807680efe0a1a03bf80e680efe08a203bf863a80efe02ea03bf839a80efe18f603bf819580efe077e03d7816880f5e047603d782f380f5e136203d7842f80f5e0aaa03d780dd80f5e118208b281e7c01cc079f048b01e7c083c079f0d4101e7c07ec079f0bdb01e7c30b40ded03bf803980efe179a03bf802e80efe0f1203bf82e880efe0e7603bf840780efe02d203bf807680efe0a1a03bf80e680efe08a203bf863a80efe02ea03bf839a80efe18f603bf819580efe1a8203bf839b80efe137e03bf850780efe08f203bf82f780efe00ea03bf849e80efe10be03bf82aa80efe037603bf8460822ca062b0073018ac0174062b0789018ac1744062b01bd018ac16d4062b00ed018ac1434062b073b018ac052c062b080f018ac0734062b0453018ac1154062b0175018ac18c4062b0735018ac0cb4062b0423018ac1144062b044f018ac09fc062b01df018ac078c062b031501dfc18f4077f03bf01e7c24f4079f0d5301e7c01c4079f044701e7c0884079f04bf01e7c17ec079f0479032d40efe00e603bf85e680efe137e03bf802e80efe0e6e03bf822880efe18ea03bf863d80efe0f1203bf82e880efe0b3602be818ac1114062b020f018ac01cc062b032d018ac3504062b0429018ac10b4062b044b018ac07dc062b065d018ac2c84062b089f018ac2bb4062b0aeb04e540afe0e7602bf822a80afe08a202bf831e80afe057a02bf82f780afe0fde02bf80cc80afe19e20362815ec17d4057b0c430363409fe1a82027f801e809fe00820b0c80f1c0a34111901df80398077e00ba01df83c48077e0ba201df82da8077e01da01df82868077e0e7601df80e68077e08a201df863a8077e179a01df80ba8077e0e6a01df863d8077e05a201df811d8077e05b201df82f38077e136201df85908077e0e6e01df84df8077e0fde01df80cc8077e19e2036280dec01cc037b0bcd00dec0174037b078900dec1744037b073b00dec052c037b080f00dec05a4037b00ed00dec1434037b01cd00dec05d4037b073500dec0324037b045100dec31d4037b0c7b00dec0cac037b0d4100dec1784037b050700dec140c037b04ff00dec13ec037b042900dec0c84037b03e300dec32e4037b027f00dec078c037b024900dec08ec037b02bd00dec06cc037b015100dec05fc037b07ed00dec301c037b01b700dec06d4037b01bb00dec06f403bf03d900efc0f3c03bf040500efc18fc03bf0a6900efc077c057f0307015fc006c057f0d53015fc2c34057f0a87015fc01041581) (ReplayFast.packedGroup 3 0x1b38074806ce05f201b384b4806ce148e01b3846e8249a01ef00c7007bc07cc01ef04f9007bc2c4c01ef03e3007bc072401ef0457007bc01cc01ef005d007bc2c5401ef050f007bc1e2401ef032b007bc25dc01ef0223007bc08a401ef00e9007bc24f401ef074d007bc03dc0367019100d9c06dc036703cb00d9c05fc03670be900d9c305c036707f502ac4052e00e6014b802e8052e0f12014b82e88052e0b6a014b80768052e0e76014b81968052e05c6014b82f08052e08a6014b822c8052e095a014b856a8052e0a86014b827e8052e09f2014b83a58052e09ea014b84ed8052e029601b38398806ce0b9201b3869c806ce046a01b38119813220297007300a5c01740297078900a5c17440297))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf7802e803de0f1200f782e8803de0b6a00f781f1803de0e7600f780e4803de065a00f785e6803de065600f78197803de029600f78076803de076e00f7822a803de08a600f78215803de085a00f7827c803de0e9600f78589803de11b600f78063803de01ee01b384e3806ce08fe01b383a6806ce061601b382b3806ce02fe01b3839e806ce036e) (ReplayFast.packedGroup 0 0xf780f9803de00e6))))
def a3 : List (Nat × Nat) := [(118,0xfe06082bc126091), (123,0xc680fe07c030417009f0498244082020), (165,0x3f81f00e5060824c122020), (241,0x4001f20e106f0324182091), (319,0x1980c1049810404201f), (350,0x8003f81fa0f906e03681820ba)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45300cdc108c0337045100cdc0ca40337019b00e2c0714038f032f00e3c2fcc038f01cd00e3c073c038f063100e3c1134038f047900e3c203c038f073700e3c078c038f04c900e3c113c038f06f3066f4071600e601c5802e807160f1201c582e8807160e7601c580cd80716065201c582228071601da01c58196807160a1a01c5866380716101e01c580e580716038201c5868a807160bde01c580fd80716089a024e80cdc11140337007300cdc01740337078900cdc17440337032d00cdc0864033709b700cdc203c033709cb00cdc07040bdd014b807b8052e01da014b80398052e00ba014b83c48052e0ba2014b839d8052e065a014b80cd8052e038a014b80a58071e038e02358286808d60bee0235868a808d603960235850e808d604320cc680e3c0ca4038f01f300e3c1114038f007300e3c0174038f078900e3c1744038f073b00e3c1dac038f032d00e3c2fcc038f01cd00e3c1134038f09cb00e3c203c038f04c900e3c26dc038f0a85066f4071603e601c580398071600ba01c583c4807160ba201c5839d80716179a01c5818580716138601c5864380716093201c582868071611d601c585048071603c608f280cdc07cc033700ed00cdc01cc0337005d00cdc1e24033705d100cdc1cec033705e100cdc141c0337050300cdc13fc0337045500cdc114c0337042b00cdc10b4033702ff00cdc34e40337092300cdc11fc0337050d00cdc23ac0337056700cdc030c0337089d00cdc27cc11d1014b80398052e0bc2014b80cd8052e15aa014a80cdc07cc033700f700cdc1114033700ed00cdc01cc0337005d00cdc1e24033705d100cdc1cec033703b700cdc2f340337032d00cdc0cac03370d4100cdc13f4033704f900cdc1d2c033704f500cdc236c033709db00cdc2abc0337032f00cdc2c4c033703e100cdc23ac0337019b00e2c123c038b089b00e2c0b84038b096900e2c2394038b00e900e2c03d40cfd019b84ed8066e1a82019b827c8066e09ea019b85578066e07c2019b80f98066e1626019b80398066e00ba019b85e68066e12ee019b81118066e0452019b80748066e0d86019b849e8066e0e9a019b80db8066e033601c580ce8071618c6073c80a5c03dc0297044500a5c01cc0297005d00a5c1e24029705d100a5c1cec0297045700a5c2c540297050f00a5c2f340297032d00a5c3504029705e100a5c26d40297054d00a5c052c038b01b300e2c25dc038b022300e2c08a4038b093d00e2c1cfc038b03eb00e2c03a4038b06c300e2c06dc038b019900e2c1a44038b05ef00e2c0c7c1995014b82f08052e00e6014b847d8052e01da014b802e8052e0f12014b82e88052e0e76014b85e68052e1a82014b82838052e0a06014b827f8052e092a014b82868052e13b6014b82fb8052e1382014b85568052e0a5a014b868a8052e0446014b81148052e09ea014b84828052e127a014b81c68052e16fe014b866182a8a01ef00ed007bc01cc01ef005d007bc1e2401ef05d1007bc1cec01ef0457007bc2c5401ef050f007bc2f3401ef05e1007bc16d401ef014b007bc03dc038b050d00e2c276c038b09c300e2c1d2c038b073900e2c13f4038b09b500e2c1534038b01c500e3c071c046b0a19011ac17dc046b09c1011ac3454046b02ff011ac32c4046b01bb049a4071e029601c7807b8071e038a01c780768071e0bc201c782838071e0a0601c7827f8071e00e601c7802e8071e0f1201c782e88071e0e7601c784ed8071e0a5a01c7827a8071e16fe01c783a58071e09fa01c7839c8071e179a01c782868071e138601c782da8071e01ae01de80e2c01cc038b050d00e2c0174038b078900e2c1744038b05b500e2c03b4038b073b00e2c0cb4038b0cf900e2c0714038f01c7011ac2874046b0953011ac3454046b0219011ac127418ed00d7817f8035e01ae023584e38338a03bf045700efc2c5403bf050f00efc2f3403bf078900efc178403bf09b500efc153403bf093500efc06b4192900f780a5803de00e600f7802e803de0f1200f782e8803de0b6a00f7839d803de08ae00f7858a803de0a1e00f78228803de18ea00f785e6803de065a00f78195803de1a8200f782f0803de08aa00f78229803de065e00f780e4803de01ee01df839a8077e0c6201df863d8077e019201df80ef808d609fa02358280808d6136a0235847d808d60a9a0235849a808d60376023580df808d617160235839b808d603f602358504808d60a3202358245808d6050602358321808d608fa02358311808d60ebe02358184808d604860235811d808d60bde023583788264a03bf007300efc017403bf078900efc174403bf073b00efc03dc03bf073500efc032403bf045100efc31d403bf0bcd00efc31ec03bf05b500efc0f8c03bf01c900efc052c03bf00ed00efc0edc03bf0d4100efc13e403bf074b00efc13d403bf08db00efc004c03bf0aaf00efc06f403bf074d00efc110403bf0d1700efc2eac03bf0885049e406f6002601bd80bf806f616ee01bd80d681cf201ef0073007bc017401ef0789007bc174401ef05b5007bc0f8c01ef073b007bc072401ef032d007bc2f3401ef032b007bc0cbc01ef00ed007bc178401ef0507007bc140c01ef04ff007bc115401ef0453007bc10ac01ef042d007bc07cc01ef00f700dec08d4037b044300dec1104037b024500dec11fc037b01b300dec2274037b06d900dec0c2c037b056700dec13f4037b09c500dec2834037b074b00dec291c037b017f00dec03a4037b01b7039e403de00e600f7802e803de0f1200f782e8803de0b6a00f781f1803de0e7600f780e4803de029600f7822b803de162a00f78287803de179a00f782f0803de01ee01bd827e806f6136a01bd847d806f613ae01bd82a6806f6036601bd817f806f612ee01bd8111806f6126a01bd849e806f6036e01bd81f5803a2036701f300d9c01cc0367032d00d9c2f340367032b00d9c0cbc036705e100d9c11540367045300d9c10ac0367042d00d9c34e40367047f00d9c0c040367056700d9c28240f0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x197818481ba2032b007300cac0174032b078900cac1744032b05ef00cac0fdc032b073b00cac03b4032b014b00cac33fc032b00c900cac066c032b045100cac31d4032b0bcd00cac31ec032b00f700cac1114032b0d4100cac166c032b0d1700cac26c4032b073f00cac25dc032b00e900cac1b0c032b01b700cac0654032f019700e3c31cc038f069100e3c13f4038f0c6303a64071605ae01c582228071600e601c581968071608ae01c582268071608f201c582648071619be01c5857980716123601c5833880716151e01c582de8071608d60c0c80cdc052c033700f700cdc11140337007300cdc01740337078900cdc17440337073b00cdc1dac03370bcd00cdc0cb40337032b00cdc11540337) (ReplayFast.packedGroup 2 0x65e127a019784278065e037e019780db8065e0332019781fb8065e0192019786a08065e0bc2019782838065e0a060197827f8065e09f60197827b8065e085a0197811c8065e12ee019783138065e01d20197816f8065e07a6019781f08065e1132019784578065e0d520197840e8065e06a6))))
def a4 : List (Nat × Nat) := [(107,0x1c507f03e01820ae04981fc07e01f), (123,0x1fc0f8060824c122020), (165,0x1fc0c104f824c122020), (202,0x1fc0fc072030417609304881b8082020), (203,0xd006082fc1740b8058024c12208e04001fc0fa06e02f010404001f), (205,0x1fc0c10498244102020), (217,0x32e83f81820be04f824c122041), (222,0x10007f03c817809e037017808003e019), (226,0x3f41f20f106082c0126091), (239,0x1abccba5d00e2839013809304001fc0f205e02a00f804001f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd410070c01cc01c3005d0070c1e2401c305d10070c1cec01c300ed0070c031c01c300f70070c013401c307370070c282401c3003d0070c33fc01c300450070c037401c300e100a5c038c029700e700a5c0bac0297080b00a5c0edc02970bcd00a5c0cac029705e100a5c12540297042b00a5c10a40297042d00a5c2a6402970aa300a5c0464029704f300a5c112c029706dd00a5c19740297058f00a5c205c0297051900a5c282c0297038700a5c0b7c029708db00a5c1404029708e500a5c22d40297059b00a5c06640297080700a5c0b84029709bd00a5c1834029703bd00a5c0c2c0297069b00a5c06bc0ef500f782f0803de0a0e00f78281803de09fe00f7824a803de0a1a00f784ed803de155a00f78296803de09ea00f785bf803de154600f7801d803de008e00f7867f803de0bee0d148063c03b4018f00730063c0174018f07890063c1744018f073b0063c2f34018f032d0063c3504018f05e10063c141c018f05030063c13fc018f04950063c03dc018f04450063c066c018f00c700a5c0be40297021900a5c084c029709b700a5c08540297080f00a5c272c029704a100a5c05a4029705ef00a5c2314029709db00a5c2d7c02970aad00a5c1d2c0297052d00a5c0fec02970a4d00a5c0f24029704fd00a5c13d40297078700a5c26cc02970b7f00a5c2a8c0297000d053b4031e033600c782288031e00e600c7863a8031e179a00c780768031e029600c7867f8031e18f600c7807b8031e00ba00c783c48031e0ba200c7839d8031e101600c786a08031e0bc200c782838031e0a0600c7827f8031e092a00c780cb8031e101e00c780b98031e13b600c785568031e0e9600c782968031e0e7200c7827e8031e09ea00c784cb8031e136600c7854c8031e16fe00c785518031e09e600c781e28031e121200c780ca8031e0bde00c781fe8031e037e00c780638072e05b201cb868a8072e18ce01cb85618072e14ae01cb80a28072e123a0b7080dfc1784037f050700dfc140c037f04ff00dfc276c037f052d00dfc13d4037f0b7f00dfc2a8c037f044900dfc111c037f0b5f00dfc24f4037f0029068d4031e00e600c7802e8031e0f1200c782e88031e0e7600c7807b8031e01da00c780a58031e19fe00c780cd8031e02e600c786a08031e092a00c784ed8031e155a00c7839c8031e0e9600c7827e8031e0bc200c782838031e0a0600c7827f8031e0a5a00c7827a8031e032a00c782f78031e179a00c784cb8031e101600c7854c8031e09e600c784848031e032e00c784078031e136600c780b48031e018e01bf8228806fe18ea01bf863d806fe088a01bf8127806fe0a9201bf80fd806fe05fe01bf868a806fe120e0c7280cac2dfc032b05e100cac01cc032b099700cac1114032b005d00cac2f34032b044d00cac0b44032b024f00cac1524032b01fb00cac0bfc032b0ac300cac05141745017380cb805ce02960173807b805ce088a01738076805ce00e6017385e6805ce065a01738195805ce065e017382c3805ce037e017380b9806560dba019580fb806561932019584a58065611620195857780656116e019584f180656092e09ca80b9c01cc02e7005d00b9c1e2402e705d100b9c1cec02e700ed00b9c052c02e70cff00b9c032402e70bcd00b9c203c02e7016900b9c066c02e7045100b9c31d402e70c7b00b9c03dc02e7044500b9c115c02e70b1500b9c143c02e70d4100b9c065402e7032500b9c0b4402e709cb00b9c11e402e70c9f00b9c071c02e7059b00b9c345c02e7073f00b9c05cc039703f500e5c1b0c0397032300e5c24fc0397066b00e5c0824134d01738064805ce179a017382f0805ce0a0e01738281805ce09fe0173827d805ce09ee0173840e805ce1546017381ae805ce06be0173827a805ce00260173827c805ce16ee0173827e805ce02e601cb80d682b5a038f02d100e3c0324038f0d4100e3c1784038f050700e3c140c038f04ff00e3c13ec038f04f700e3c1154038f093d00e3c0af4038f030900e3c071c0397081d00e5c0d74039703e100e5c004c110901c781f58071e019201c780148071e038a01c781a68071e002601c784428071e07a20a6280e2c0f84038b082f00e2c03bc01d1019580398065600ba019583c4806560ba20195839d8065601da019580a58065619fe0195806480656179a019584078065602d2019580638065608a20195863a8065618f60195807b806560bc201958283806560a060195827f806560bde019580ca80716118a01c5849e80716012201c5837f807160a5a01c581ae8071609ea0cd480dfc1124037f044d00dfc252c118900c780cd8031e08a200c780398031e18ea00c785e68031e01da00c780a58031e19fe00c7863d8031e01ee00c782228031e00ba00c783c48031e0ba200c7839d8031e065a00c782f08031e15aa00c782318031e099200c7827e8031e139600c782238031e089600c7827c8031e0e9600c782f78031e127a00c7827a8031e13b600c78063806fe002601bf84d782a8a032f014b00cbc03dc032f044500cbc03b4032f007300cbc0cb4032f0d4100cbc114c032f045100cbc331c032f02d700cbc1434032f058700cbc065c037f043d00dfc1124037f044b00dfc0904037f01bf00e2c2bcc038b028900e2c0a2c038b0641026a406fe00e601bf8196806fe198e01bf8286806fe05ae01bf8222806fe1a8201bf8229806fe084e01bf8212806fe084601bf8228806fe0c4e01bf8314806fe0bfa01bf8245806fe15ea01bf8320806fe1506059680cbc01cc032f005d00cbc1e24032f05d100cbc03dc032f01c500cbc17bc032f073b00cbc03b4032f014b00cbc33fc032f032d00cbc331c032f050d00cbc0324032f058700cbc0b5c032f019b00cbc1144032f0c7500cbc2f34032f0c7b00cbc1114032f04c900cbc2bcc032f091b00cbc0c64032f019500cbc24f4032f084f00cbc06ec032f019700dfc2354037f07bb00dfc07ec037f073700dfc3224037f04fd00dfc13e4037f074b00dfc13d4037f001300dfc26bc1545) (ReplayFast.packedGroup 3 0x4586a08011600e60045802e801160f12004582e8801160e76004580768011601ee0045806e8011601c6004580738011605d60045822b80116162a00458287801160ed60045840580116076e004585e680116065a004582f0801160a0e004582818011609fe004581728011608a20045801e80116008a00e180268038619fe00e1839b80386141200e180708052e09ea014b827c8052e0a5a014b827e8052e11b6014b82808052e132e014b84da8052e11f6014b84eb8052e0366014b83c38052e0a32014b811d8052e046e014b81148052e0602014b81418052e11ae014b81af8052e11e6014b83138052e0f92014b80f08052e04da014b84de8052e0b22014b82b78052e1906014b80d8824c201c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9970070c26f401c305d10070c1cec01c309d70070c0edc01c308db0070c031c01c300f70070c037401c300e30070c039c01c302eb0070c112c01c306dd0070c154c01c3052b0070c09fc01c30cff0070c239c01c301b30070c19fc01c302230070c08a401c301b10070c24f401c3052f0070c1a3c01c306910070c1df401c3019d063140116018e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4ff0070c13ec01c304f70070c017401c307890070c202c01c30a970070c350401c300450070c148401c300ed0070c0d3401c30aaf0070c13d401c304f90070c13f401c3) (ReplayFast.packedGroup 0 0x70c01cc01c30bcd0070c178401c305070070c140c01c3))))))
def a5 : List (Nat × Nat) := [(34,0xfe060824c122019), (99,0xfe060824c122020), (112,0xfe0608274126091), (123,0x1c507f02b813009304881fc080021), (226,0x10005c02080f80780300100074034019), (227,0xfe07e83e41820ba057027012608003f81b80bc04f02080c004001f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21802280086174a0021822b80086162a0021828780086179a00218196800860a0e002182818008609fe0021827d8008609ee0021822a8008608a6002182288008605d60021861a800860ada0021828680086059e002181498008604fa002185d080086152a00218582800860042002381798008e0046002f8321800be0916002f812c800be0c76002f8685800be1632002f813a800be00c6002f8034800be0696002f828b800be0576002f815681942004700450011c0b3c004705e10011c01cc00470d410011c2abc004704f50011c13e4004704fd0011c2b540047034d0011c2e940047032d0011c108c004704510011c1114004701e30011c039c0047044f0011c166c004700630011c0d2c004702130011c249c1a8500218175800861a82002182b9800860122002182f5800860ada002180228008600e6002182f0800860a0e002182818008609fe0021827d8008609ee0021861a800860a1a0021813e80086160a0021822b80086155e0021827a8008609f20021827e8008615aa0021854a80086065a002181678008617420021814980086068e002180178008600ba0021847d80086179a0021848180086069a002185d280086069e0021806a80086162a00218287800860f12002184da80086158e0021840580086152e0021829080086132e002184de80086084e00218212800860846002180768008601c2002184dd800860f22002183438008600fe00218346800860042002380118038e0a2600e3840a8038e022200e383898038e01c600f7816f803de000e00f780f1803de0ac200f7810980d2a01db02eb0076c350401db05730076c024401db05eb0076c15b401db00450076c01cc01db05e10076c141c01db05030076c13fc01db04fb0076c13dc01db0c350076c143401db027d0076c2c1401db04570076c2abc01db04f50076c13e401db04fd0076c2b5401db0a950076c0cb401db02cf0076c2e8401db02930076c0d1c01db002f0076c017401db08fb0076c2f3401db09030076c0d3401db0ba50076c0d3c01db00d50076c2c5401db050f0076c1e2401db09b50076c2b1c01db080b0076c2a5c01db05210076c265c01db09bd0076c109c01db04250076c108c01db00b50076c02dc01db068d0076c1a1c01db00210076c008c01db02ef0076c1e4401db00570076c144c01db08150076c110c01db09bb0076c220c01db00e30076c10f401db08c90076c0ae401db029b03294039e008a00e7849e8039e1a4a00e781128226a01c700730071c2f3401c701110071c0c2401c705e10071c26d401c700450071c017401c70d410071c115401c704530071c114401c706430071c0c0401c7048b0071c1e1c01c7063b0071c002401c70b190071c019c01c70cab043b403861a8200e181a680386174a00e181a78038601aa00e18557803860bc200e18283803860a0600e1827f8038609f600e1817e80386089200e18223803861a4a00e1829580386005200e181e58038600c600b2806ec01cc01bb050d006ec031c01bb02f9006ec350401bb034d006ec2f3401bb0457006ec017401bb0b15006ec143c01bb0789006ec178401bb0aaf006ec13d401bb04f9006ec13f401bb09b5006ec2b1c01bb0507006ec140c01bb04ff006ec13ec01bb04f7006ec202c01bb0a97006ec148401bb0997006ec26f401bb0ad5006ec011401bb0ba5006ec0d3c01bb032d006ec256c01bb0253006ec203c01bb0225006ec1e8401bb008b006ec128401bb092701a54031e1a8200c781a68031e00e600c785e68031e08ae00c7802e8031e162a00c782878031e0f1200c782f08031e155e00c7827a8031e09f200c7827e8031e136a00c785638031e0a0e00c782818031e09fe00c7827d8031e09ee00c784058031e152e00c782908031e132e00c784de8031e008a00c785d28031e069e00c781968031e05ca00c786418031e0cfe00c783528031e069600c781798031e05de00c783c88031e089200c781098031e106200c782218031e17ee097e8048c3504012303470048c011401230ba50048c01cc0123005d0048c1e24012305d10048c10ac0123042d0048c07cc0123049b0048c08bc012308a30048c1cdc0123047f0048c14340123098f0048c322c012300910063c0764018f01db0063c0754018f05b50063c2814018f080f0063c17bc018f044d046a4024607ea009186a080246069a0091803980246179a0091822b8024600ba0091858a802460a1e009183c4802460bc2009185578024609ea0091827c8024609fa009184da80246158e0091802280246174a00918193802460ba200918283802460a060091827f80246018e009181098024601ba0091804880386188e00e182a58038608860890806ec0fd401bb0d41006ec011401bb0ba5006ec1cfc01bb0073006ec2f3401bb05e1006ec241401bb08fb006ec017401bb0939006ec2b5401bb032d006ec328401bb00e9006ec203c01bb014d006ec12f401bb0af3006ec063c196100c7839f8031e179a00c782f08031e0a0e00c782818031e09fe00c7827d8031e09ee00c784058031e152e00c782908031e069a00c785578031e09ea00c7827c8031e09fa00c784cb8031e137a00c7822b8031e0a1e00c781728031e129a00c782958031e01d200c7807a8320a008b05e10022c141c008b05030022c13fc008b04fb0022c13dc008b00730022c0174008b07890022c202c008b0a970022c115c008b0b150022c143c008b076b0022c1744008b03b70022c2f34008b032d0022c3504008b02e50022c1144008b073b0022c03b4008b00c70022c0bac008b00f70022c039c008b00e30022c0374008b00450070c2abc01c305210070c0d3401c304f50070c236c01c304f90070c13f401c309970070c26d401c308fb0070c275c01c309bd0070c0384029704c300a5c322c02970c2f00a5c06cc02970a0900a5c2c340297023b00a5c08dc0297022900a5c122c0297028300a5c14bc029708f300a5c189c029701e100a5c09b40297059100a5c15bc02970c8300a5c06c41261) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7827a8001e09f20007827e8001e136a000785638001e0a0e000782818001e09fe0007827d8001e09ee000784058001e152e000782908001e132e000784de8001e11f60007856a8001e008a000785d28001e069e000782b98001e084e000782128001e0846000781a38001e0122000782f58001e01aa000784818001e00420007847c8001e00fe000780358001e0d0e000781778001e0f220007802a8001e00ae000782898001e1106000782ac8001e004e000780898001e0e0e00078003800260012007781a5801de06a600778409801de053608e28035c011400d70d410035c0d1c00d705730035c024400d705eb0035c178400d705070035c140c00d704ff0035c13ec00d704f70035c01cc00d7005d0035c1e2400d7080b0035c2a5c00d705210035c0d3400d70ba50035c0d3c00d700d50035c2abc00d704f50035c13e400d704fd0035c23ec00d70bcd0035c240c00d709970035c26f400d700210035c23e400d700b50035c038400d7007f0035c031c00d700ab0035c26d400d70ad50035c174400d7032d0035c0bcc00d700770035c01ac01bb034b006ec00bc01bb059b006ec008c01bb0927006ec16d401bb0a05006ec311c01bb02cb006e400be127a002f811282dba004703df0011c01a4004709f50011c06040b7d002186a0800860ae600218048800860bd600218039800860bc2002185578008609ea0021827c8008609fa002184da8008600ba002183c48008615aa0021828f80086069a) (ReplayFast.packedGroup 1 0x1e1a82000781a68001e00e6000785e68001e08ae0007802e8001e162a000782878001e0f12000782f08001e155e))))
def a6 : List (Nat × Nat) := [(3,0x1820ae04e024c122018), (17,0x35784d816c09303c819007c03b01b80bc056026), (23,0x1fe0c105e02a812603a), (34,0x7f0304126091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b002ac113c00ab0571002ac0a740cad002b8022800ae05ea002b8692800ae07da002b8071800ae00e6002b82cd800ae010e002b822b800ae00ba002b858a800ae0a1e002b83c4800ae004e002b82ac800ae00ca002b85e6800ae158e002b8003800ae065a002b8195800ae084e002b8212800ae0846002b8245800ae0116002b82a7800ae00ae002b81e5800ae00aa002b802c800ae00da002b8015802ce002600b3833f802ce010600b3805b802ce0f8a00b38317802ce016600e181e080386005200e183e48144a005705e10015c141c005705030015c13fc005704fb0015c13dc005703710015c207c005705eb0015c03f4005704f30015401b600e6006d8245801b60606006d8022801b603e6006d8451801b61a5a050c8015c0f2c005703ed0015c109c005704250015c0b94005704230015c26f4005705130015c20240057002b0036c02dc0165005982258016603ee0552802bc01cc00af048b002bc011400af0ba5002bc017400af0bcd002bc0cb400af032b002bc178400af0507002bc140c00af04ff002bc14bc00af0397002bc13d400af00fb002bc046400af00d1002bc240c00af003b002bc004c00af07e9002bc01fc0cfd002780398009e179a0027822b8009e00ba0027858a8009e0a1e002783c48009e158e002780038009e008a002785d28009e1016002781968009e0656002782f08009e0a0e002782818009e09fe002782138009e084a002782118009e0622002782088009e151e002780138015e0916005780368015e1a4a0057803b8015e07da005780438015e01c6005780708015e00ae0059802c8039e0a5e00e781cb8039e09ea00e7807e8039e153200e7808c8039e01a200e782798039e007600e783ae8144a01c700730071c166c01c700450071c2e9401c705e10071c141c01c705030071c261c01c70d0f0071c228c0a1900e1804580386010e00e180228038608ae00e180398038600ba00e1858a803860a1e00e183c4803860ba200e185e6803860ede00e180bb8038601c200e381948038e059600e381678038e0b6a00e3839b8038e0aa204888070c01cc01c30bcd0070c021c01c3076f0070c05dc01c3008b0070c0fb401c300630070c122c01c303030070c011401c30ba50070c017401c300e10071c038c01cf00dd0073c07cc1a5900e3818d8038e00e600e382458038e008a00e385d28038e08ae00e3802e8038e162a00e382878038e0f1200e385e68038e065a00e383a68038e072e00e3827e8038e024e00e382cf8038e194600e3869e8038e089a00e3823c8038e0576059c8070c01fc01c300450070c2e9401c300730070c017401c305e10070c141c01c305030070c13fc01c3050d0070c293c01c308a30070c037401c3036f0070c1d3401c3052f0070c0d7c01c304fd0070c13d401c3003b064a403760b3600dd85e680376079600dd800f80376018e072e8045c0854011700450045c0c9c011700730045c0174011707890045c174401170b150045c0cb4011704570045c203c0117054b0045c12f401170af3054f4021e008a008780398021e00ba008780458021e010e00dd8407803761a46050c800fc0f2c003f03dd000fc02bc003f00b7000fc0294003f00b3000fc02c4003f001f006ec103c102900c781ee8031e002600c7800d8031e0d0e00c7805780292012300450048c01cc0123005d0048c1e240123080b0048c2f3401230a990048c0464012300d10048c13cc012300130048c01ac0d0d00778039801de091600778022801de174a0077802e801de179a00778196801de0656007782f0801de0a0e00778281801de09fe0077827d801de070600778295801de070a0077808c801de01a20077807d801de1206010a8036c085400db00450036c2e9400db00730036c0cb400db04570036c249c00db04310555401ae0076006b85e6801ae0656006b803d801ae00fe006b841a801ae11f2006b82008240a004f00450013c2e94004f04250013c0c44004f06cd0013c0854004f04430013c001c004f00730013c0174004f07890013c1744004f032d0013c108c004f04510013c113c004f05710013c2974004f03010013c2fdc004f01170013c195c004f02ed0013c3494004f03130013c0a84004f02a30013c203c004f05b50013c0fa4004f00270035c13f400d708d90035c13e400d7074d0035c1d4c00d700570035c032c00d701810035c022c00d709f50035c02bc10b5002785e68009e08ae0027858a8009e0a1e002783c48009e158e002784058009e0bc2002782838009e0a060027827f8009e09f6002782138009e084a002782118009e132e002783c38009e136600278013801ae00da006b8033801ae00c6006b81c1801ae0a56006b802b801ae0302006b854c801ae0046006b8279801ae0e1e006b80848144a004f05e10013c141c004f05030013c13fc004f04fb0013c009c00d703830035c14ac00d700570035c032c00d701810035c2a6400d709f50035c13cc00d700af0035c26f40d0d002781f68009e0116002780b28200a000f00450003c2e94000f05e10003c141c000f05030003c13fc000f04fb0003c13dc000f00730003c0174000f07890003c202c000f0a970003c115c000f0b150003c143c000f0bcd0003c0cb4000f032b0003c3504000f04250003c10a4000f04510003c10b4000f0aaf0003c1484000f034d0003c0d3c000f04f50003c13e4000f04fd0003c1404000f0ad50003c265c000f09b50003c23ec000f09bd0003c2b1c000f00070013c112c004f06dd0013c07dc004f065d0013c154c004f0d250013c14ac004f02df0013c25fc004f05190013c166c004f00cb0013c0fb4004f03cb0013c018c004f0a6f0013c1284004f04430013c0854004f05710013c0024004f06870013c020c004f00b70013c02c4004f00b30013c103c004f08150013c0084004f03110013c041c004f01870013c1b34004f070d0013c0c4c0cad00218441800860ab2002183768008602c20021817681a72001302ef0004c015c001306570004c0a741105) (ReplayFast.packedGroup 4 0x27827f8009e09f6002782118009e08a2002782218009e042a00278013800ae1106002b82ac800ae00560057802a8015e089e005782b88015e053a0057808b8015e0dda005784ac8015e0cae0057849e8015e0876005781c18015e0a56005781c38015e05de005780718015e00d2005781e58015e1532005785ff8015e01fe005780638015e09e6005785528015e0b92005784de8015e0936005781178015e11be0057812a8015e0d0e005784a08007a00ab0443002ac011400ab0073002ac114c00ab0451002ac122c00ab0055002bc24f400af0d25002bc089400af08e3002bc0b2c00af029b002bc30e415b10055800380156008a005585d28015600e600558196801560b3600558493801da005704570015c01cc0057005d0015c2c540057050f0015c1e24005700270015c1564005708830015c2f3400570ac70015c001c005700450015c2e94005702f50015c0194005700870015c3494005700e30015c0fb40057002b002ac1dbc00ab0083002ac015400af00570045c01b401b9005581f680156042a005582218015600e60055802e801560f12005582e880156065a005582118015608a200558227801560ae20055814e801560dda0055832b8015605da00558236801560faa005583eb801560d3e00558407801560bde0055818b82ed2005700730015c0174005707890015c115c00570b150015c143c005700270015c220c005702150015c110c0057032d0015c108c005704510015c0bbc0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27822b8009e00ba0027858a8009e0a1e002783c48009e158e002780038009e008a002785d28009e1016002781968009e0656002781718009e0bc2002782838009e0a06) (ReplayFast.packedGroup 0 0x2780398009e179a))))
def a7 : List (Nat × Nat) := [(3,0xc1057024c122018), (4,0x3ab1c0c1c80c905c02c015208803200dc05e027), (15,0x6af09782e816c09302a00f807803b01b80a804c019), (16,0x1d58e0612c07202e01600a904401980c804d01e00b405400c), (19,0x72030415c0a904982440c802f), (42,0xe707203341820ae054824c12202c), (44,0xcd0608274126091), (53,0x1abcafc1c5097824c07c03700f807403200e), (54,0xcd060827c126091), (59,0x66830415809304880ec058019), (72,0x2e8033418209304881b807c03701780a804c019), (99,0x2d80dc04f01f00dc06402f015009803e019), (110,0x1abc38a12f05b027812606e01f00f007603701780a804c019), (113,0x1820ae049824407e03b)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6dd0000c000400330051000cc15640033005f000cc2ffc003300ff000cc04340033008b000cc01f400330087000cc14bc0033035f000cc0dbc003300190054c13d4015309030054c00ec0153003904a24021e008a008781938021e00e60087802e8021e0f12008782e88021e162a008781968021e08ae008782bb8021e0f2a008780468021e101e008782a58021e1222050c803ec01f4010f00870054c013c0031008b80228022e00e6008b802e8022e179a008b82158022e085a008b80f98022e0936008b81178022e1146008b823f8022e0e6e008b82478022e0a1a008b81858022e0242008b81708022e011a008b808d8022e023e067e802fc1b7400bf00e3002fc108c00bf0451002fc01cc00bf032d002fc113c00bf0301002fc001c00bf0045002fc2e9400bf005d002fc1e2400bf05d1002fc0edc00bf0bcd002fc178400bf0399002fc1e1c00bf0363002fc0f2c00bf004f002fc13f400bf03ef002fc031c00bf0373002fc07cc00bf049b002fc08bc00bf08a3002fc1cdc00bf048f002fc143400bf004d002fc0b8400bf008d002fc1a1c00bf0d49002fc03d400bf0ac102da401460dba00518071801460846005182288014600e60051819680146089e005181808014609420051800380146008a005185d28014600ba005183c4801460ba2005181db80146179a005182f08014600a2005f802f8022e0732008b83c38022e06c6008b81e58022e09fa008b81f78022e018e008b81b98022e03e6008b824d8022e045e008b84518022e0e6e008b82478022e0a1a008b80268022e05c2008b80468022e0d0e008b86a48022e01ea008b8560816d200bf04a1002fc014400bf00e3002fc01cc00bf059b002fc001c00bf0045002fc2e9400bf005d002fc1e2400bf080b002fc2f3400bf032d002fc0cac00bf05e1002fc141c00bf0503002fc13fc00bf00ff002fc017c011704f30045c1f2401170a990045c0fbc011704f50045c14bc011703cb0045c007c011700c70045c1c5c011705eb0045c311c011708a302864017e00e6005f85ff8017e00a2005f81f28017e008a005f85d28017e00ba005f85e68017e084e005f82128017e0846005f84de8017e0d0e005f803e8017e015e005f80438017e0936005f84518017e00be008b839b8022e0a1a008b820d8022e0212008b80268022e13ea008b82898022e108a035e8043c01f4010f0bcd0043c1784010f05070043c140c010f04ff0043c13ec010f04f70043c0064010f03cb0043c0374010f00c70043c0fbc103d001981af8006606de001981e28006600760c4c8000c1b74000300e30000c108c000304510000c01cc0003032d0000c113c000300270000c12840003005d0000c1e240003051f0000c2f34000304570000c2c540003050f0000c2b1c000300070000c011400030ba50000c202c000305e10000c141c000305030000c13fc000304270000c1094000300690000c019c000305bf0000c145c00030001000cc14bc00330399000cc0d7c003304f5000cc2ffc003303c5000cc2a64003304f3000cc26f400330513000cc04240033005f000cc2a9400330019008e4017e008a005f80398017e179a005f82158017e085a005f80f98017e045e005f84518017e08fe005f82868017e0616005f80468017e022a005f808f83232000304a10000c01cc0003005d0000c01a4000305bf0000c0144000300670000c0bcc000306dd0000c038c000303010000c001c000303e50000c2f34000304570000c2c540003050f0000c1e2400030ac70000c011400030ba50000c202c000305d10000c1784000303cb0000c017c000300010043c13cc010f07c90043c2a64010f04f50043c13e4010f04fd0043c1e1c010f00870045c008c011700a50045c16d40117001b0045c1114011702cb0045c17ac0117022f045d4021e078a008781098021e0dba008782248021e008a008780398021e00ba008785e68021e1a82008780548021e02f2008780438022e183a008b82ff8022e086e008b816f8022e0bae008b82f58022e03e6008b824d8022e045e008b812a8022e11be008b86338022e19160ad08043c0c44010f07890043c1744010f04570043c0aa4010f0ab90043c203c010f05ef0043c023c010f01530043c048c109500658003801960942006581f280196008a006581938019600e60065802e801960f12006582e880196162a00658196801960bc200658283801960a060065827f8019608ae0065834b801960d420065862380196011e00658189801960a1a00658407801960a960c7e802fc128400bf0073002fc017400bf0069002fc16fc00bf0051002fc038c00bf0007002fc0f9400bf0045002fc0cb400bf032b002fc178400bf0bff002fc265c00bf03b9002fc0ef400bf0103002fc0eec00bf0363002fc13f400bf04f9002fc13d400bf005f0032c02a400cb00ad0032c175c00cb08a10032c2a9400cb0a470032c228c0a19005f80398017e00ba005f80348017e0b7e005f80288017e07ca005f80228017e174a005f83c48017e0ba2005f82298017e08a2005f80118017e13ea005f82da8017e063e005f820c8017e030e005f82228017e0596005f83d68017e0d42005f840a8017e0a4a005f85208017e00be0065842481d42000300510000c0f94000304270000c1094000304230000c26f4000305130000c0074000300010032c042400cb071100524015e07ca005780398015e179a0057822b8015e00ba0057858a8015e0a1e005783c48015e158e005780228015e174a005784058015e065a005781958015e0bc2005782838015e0a060057827f8015e09f6005782138015e084a005782118015e0706005782958015e070e005781e58015e009e0057854c8015e17fe0057807f8015e09e6005784de8015e0056005780348015e00ce005782df8015e0a260057800e8015e0002005780848015e0e2200a48015c0f2c005700730015c166c005700450015c2e940057005d0015c2f34005700c70015c1a1c00570aa50015c007c005708a30015c0fac0a19) (ReplayFast.packedGroup 4 0xcc108c00330451000cc01cc0033032d000cc113c00330301000cc001c003303e5000cc011400330ba5000cc115c0033005d000cc2c540033050f000cc1e240033080b000cc174400330bcd000cc17840033093d000cc2c6400330d25000cc111c00330225000cc17bc003306dd000cc16340033002f000cc267400330a8f000cc145c003302f3000cc0c8c00330019002fc0e6400bf0787002fc0d8c00bf04fd002fc0ff400bf04f9002fc13d400bf0a99002fc13cc00bf0051002fc0dcc00bf0013002fc035400bf006b00434014600e60051802e801460f12005182e8801460bde0051802280146093600518451801460e6e00518286801461286005180ea80146017e005180468014601d20051807a8021a003306dd000cc011400330ba5000cc01cc00330bcd000cc178400330507000cc140c003304ff000cc13ec003304f7000cc04340033015f000cc1c240033070b000cc006400a3035f0028c021c00a300bf0028c035400a3050d0028c228c103d0019818880066008a001980398006600ba001983c48006607fa0019809e800660d4e0019832680066063a001982dd8006606520019822280066057206688000c009c000304a10000c01cc00030bcd0000c115c0003005d0000c2c540003050f0000c1e2400030ac70000c001c000300450000c2e940003032d0000c0cac000305e10000c141c000305030000c13fc000300e30000c015c0003))
def a8 : List (Nat × Nat) := [(0,0x1c80cc06082b812609103200ec05e02c), (12,0x1cb41c80cc06082b812609103700e805e029), (21,0xba00c104982440dc05401f00ec06e02f015009803200e), (40,0x2e803f01c80c105d82b413e09304881b807803801b80bc054029), (43,0x660304158093048819007c03b01780b0052019), (50,0x5d109403901820ae05682a01260910178098048008), (67,0x9703901820ad04982440dc03e01b80bc054029)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2783a98009e119a002784078009e0a960027825e8009e15e6001385f581872000b00010002c0c3c000b00070002c0114000b00730002c0cb4000b04570002c1144000b059b0002c0894000b0d250002c0bd4000b02130002c1634000b0a8f0002c0014002704a10009c015400270571008b4001600e60005802e800160b360005822380016008a0005811280016161e000582f080016136a0005827e8001609f20005827a800160dba000585518001607fa000580178001605e60005819680016179a00058187800160f12000581db800161a960005858c800160656000580828001610160005854c8001609e6000584de80016174a000584068001607ba00058028800160e660005806a8001600d600868000c001c000300450000c2e94000304570000c01cc0003005d0000c2c540003050f0000c1e24000305d10000c2f340003032d0000c1784000304250000c2b1c000300010002c1164000b04ad0002c2b54000b045f0002c1b34000b04fd0002c13e4000b074d0002c13d4000b00050009c009c0027093d0009c2c6400270d250009c111c002702250009c17bc002706dd0009c204c002704c90009c267400270aa30009c1284002704b30009c1114002703230009c16d4002700130027c013c00af0019002bc23f400af08a5002bc2a9400af08a302864013e07fa004f80c68013e0342004f83e98013e0e86004f841b8013e026e08148009c01cc00270bcd0009c0b8c002702e10009c004c009f005b0027c1724091d002780228009e174a002782f08009e00e6002780008009e15aa0027827e8009e0e9a0027827c8009e084a0027822c8009e0d9a002781968009e08be002782318009e08b6002785e68009e08ae0027802e8009e162a002782878009e0f12002785638009e000e002781938009e0656002782138009e0b36002780718009e0d9e002780138013e086a004f82248013e0ea6004f800f8013e0942004f810a81822004f00730013c166c004f00450013c2e94004f05e10013c2b54004f04fd0013c1d34004f04b10013c2f34004f04570013c0174004f0b150013c143c004f07890013c2b1c004f03270013c0cb4004f032b0013c1324004f04430013c1284004f001f0013c015c004f0213060d400160bc2000580398001615aa0005827e80016008a000581968001605e600058017800160f1e000582248001604260c1a8000c01cc00030bcd0000c115c0003005d0000c2c540003050f0000c1e2400030ac70000c001c000300450000c009c000300010002c0014009f02f30027c00bc009f00630027c01a4009f00770027c16fc009f04490027c084c009f0311060c400be127a002f8223800ba000b00590002c001c000b00450002c2e94000b00730002c1784000b05070002c140c000b04ff0002c017c000b007f0002c01ec000b007d0002c0014009f074d0027c14bc009f035f0027c13f4009f04f50027c00ec19290005803e8001600be0005803d800160102000581818001609420005800380016008a000585d28001600e6000585e6800160bc20005802780016018e0005804880016079a000581e58001609ea000586928001609f2000580328001609fa0005800281e1a00fb005f003ec01ec00fb0081003ec01b400fb0073003ec122c00fb04a1003ec001c00fb0045003ec2e9400fb005d003ec2f3400fb05e1003ec141c00fb0503003ec13fc00fb0427003ec034400fb0371003ec0dbc00fb04f5003ec1e4400fb0005003ec13e400fb0833003ec13f400fb036b003ec112400fb0065003ec0bb400fb03d5003ec23bc00fb083b003ec037400fb0225003ec203c00fb0b0f003ec023c00fb09b3003ec05641495007b8040801ee00f6007d86a0801f600e6007d8245801f60926007d8036801f60942007d8003801f6008a007d85d2801f600ba007d83c4801f60ba2007d85e6801f60bc2007d8283801f60a06007d827f801f61a1e007d849e801f61632007d8692801f60bde007d8109801f603c2007d803e8020e01a2008381b88020e06de0083827a8020e0f22008380028020e09f2008380328020e09fa008381768020e1076008384078020e011e008384d98020e02b20a4a803ec016400fb0073003ec122c00fb0045003ec2e9400fb005d003ec035400fb00c5003ec0e5c00fb035f003ec143400fb003b003ec09e400fb0a31003ec189400fb01fb039b4017e00e6005f82458017e00da005f802d8017e1a82005f82498017e00b2005f82508017e000e005f80228017e174a005f802e8017e179a005f81968017e0656005f800c8017e1a1e005f858c8017e1a4a005f81098017e03c2005f802f801f601aa007d8062801f6072e007d81af801f60a1a007d807d801f60076007d813c801f61206007d8312801f603f6007d839b801f618ce007d8092801f61462007d8097801f602820482802fc011400bf006d002fc2e9400bf04a1002fc01cc00bf048b002fc016c00bf0019002fc343c00bf0d25002fc0c9c00bf005d002fc1e2400bf05d1002fc2c5400bf05e1002fc141c00bf0503002fc13fc00bf0457002fc034400bf036f002fc1e4400bf00bf002fc1a1400bf050d002fc023c00bf0a95002fc203c00bf054b03774016e179a005b81968016e0656005b80098016e06e2005b82f58016e01fa005b8279826f200330687000cc016c0cfd00018013800060942000180398000600ba000183c4800060a3e000185e68000608ae0001858a800060a1e0001856380006000e0001802280006174a0001819380006101600018195800060032000182cd8000601c6000180008017e05ea005f80428017e0792005f80318017e07da005f800f8017e0e9a005f81cc8017e09fa005f82d48017e190a005f8041819fa003f03ed000fc018c003f03c9000fc0214003f0789000fc202c003f02e5000fc0f2c003f004f000fc1f44003f0577000fc23dc003f0081000fc02dc003f001f002fc0eec00bf0acf002fc214c00bf00b1002fc0ffc00bf0407002fc14fc00bf041d002fc21b40dc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b50002c105c000b080d0002c104c000b04150002c0404000b01050002c13f4000b03dd0002c13e4000b04f50002c2a64000b04f30002c26f4000b0005000ec24f4003b00e3000ec0f2c003b0027000ec1284003b0793000ec21ec003b0583000ec1b74003b0d4b000ec2a8c003b002b000ec0f14003b03ef000ec019c003b053d000ec144c003b001d00524009e000a0027849e8009e01c6002780398009e179a002781958009e065a002780008009e020a0027802e8009e0f12002784058009e0bc2002784da8009e09fa0027827c8009e09ea0027854c8009e09e6002784de8009e061e002780228009e174a002781938009e0ba20027858a8009e08ae002782118009e08a20027810a8009e124e) (ReplayFast.packedGroup 2 0x1600020005800380016008a000580398001600ba0005801d80016008e000581b680016093607368000c001c000300450000c2e94000300730000c0174000307890000c202c000303b70000c2f340003032d0000c0cac000305e10000c109c000304250000c108c000300010002c0c3c000b))))
def a9 : List (Nat × Nat) := [(0,0xc1057024c12202f), (2,0x1820ae049824404201d), (9,0x2000f207883b81a80d006282c0152084), (12,0x4b80dc03e01780a805200e), (15,0xd5e0ba05b024c0fc06e02280f807603701780b4052019), (23,0xff06082a812603a), (45,0x38a0c804f024c05e00f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x785d28001e13e2000782cd8001e1a82000780028001e09fa0007827c8001e09ea000785578001e1a9e0007801e8001e0e9a0007800d8001e1412000781678001e041e000785e68001e065a0007822b8001e000e001d800e800ee095a003b84f9800ee153a003b84f4800ee0942003b8407800ee0076003f81b1800fe0d76003f83b0800fe0646003f8055800fe0c92003f818f8211a00770045001dc00040077022d001dc01cc0077005d001dc1cdc00770b8f001dc027c00770d41001dc0014007704fd001dc13e4007704f5001dc2abc00770d4f001dc00f400770a09001dc07ec0077020f001dc1e24007705d1001dc2f34007702e7001dc112c007706dd001dc282c00770a8d001dc0e1c0077071b001dc16d40077017b05f14007600e6001d82cd800761a82001d80028007609fa001d827c8007609ea001d855780076008a001d800080076045a001d802e800760e6e001d85c7800761a9e001d801e800761412001d85d2800760e7e001d816780076041e001d83c4800760ba2001d85e680076065a001d8195800760852001d82118007608a2001d8227800760742001d82318007608c2001d807d8007601fa001d85e9800760dba001d844f800760b1e001d861b800760886001d82da8007613ce001d82508007614c20b0a8003c0004000f00050003c13f4000f04f90003c13d4000f0d4f0003c3504000f0aaf0003c0114000f0ba50003c1d34000f00730003c0174000f07370003c07ec000f020f0003c122c000f0bdb0003c0a0c000f01190003c124c000f06250003c0b7c0ac9000580398001600ba0005839b80016008a0005800080016045a000585c7800161412000581678001603f6000580ba80016041e00058196800161a82000582f080016084600058280800160f0e0005828c800160602000585ed8001600b2000586a18001605060005824b80016162e00058222800161862000584e580016171a0ae48000c011400030ba50000c01cc0003005d0000c1e240003080b0000c2f34000305e10000c141c000305030000c13fc000304950000c001c000300010002c1d2c000b052d0002c1ce4000b038d0002c13f4000b04f50002c2a64000b003b0002c3494000b00e30002c0014003b0737000ec126c003b036d000ec240c003b0995000ec0464003b0575000ec205c003b0a0905bf40016008a0005801d800161a4a00058000800160702000581f68001601c60005800e800160886000580398001600ba000583c4800161016000582f0800160a0e000582818001609fe000582968001609ea0005854c8001609e6000583a58001609fa000584cb8001615aa000585d280016071a0005839c80016000e000582e880016179a000581968001605c6000582118001608a20005818680016127200058002800fe045e003f81b6800fe1212003f800d800fe132a003f801f8011e0d160047808c8011e0aea004784618011e01e2004780558011e089e004785bf8011e108e004784bb8011e063e004785608011e0f5a05b48002c01cc000b0bcd0002c0004000b07390002c0174000b09390002c011c000b001d0002c0854000b04430002c0114000b08df00024011e008a0047801d8011e1a4a004780718011e0bc2004782838011e0a060047827f8011e0002004782968011e09ea004783a58011e09fa004785d28011e071a004780038011e00e6004781718011e0b92004784ca81752000b00730002c2f34000b00010002c1d2c000b04fd0002c1784000b09050002c1ce4000b005d0002c24e4000b030d0002c0114000b003b0002c3494000b00e30002c0074000b02150002c141c000b05030002c13fc000b052d0002c13d4000b0ba50002c0e34000b00070002c0b8c000b08c30002c0014008f09950023c330c008f05c90023c0ca4008f0c7d0392400ee003a003b810a800ee0886003b82f0800ee00e6003b8000800ee0e96003b827e800ee15aa003b8022800ee174a003b8196800ee08ae003b8211800ee05ea003b8224800ee124e003b8218800ee0b36003b8112800ee1632003b82c6800ee13da003b8547800ee00aa0c32800ec1784003b0073000ec0004003b074b000ec13f4003b0ad5000ec1ce4003b0045000ec115c003b005d000ec2c54003b050f000ec1e24003b05d1000ec2f34003b001d001dc24f400770b19001dc349400770447001dc0894007705ef001dc1b740077058d001dc26740077035d001dc2a3c00770323001dc001400770311001dc009c007709b3001dc1e740077003b0023c1cdc008f09390015400ee008a003b800e800ee1a4a003b8109800ee127a003b8112800ee0002003b8039800ee1a82003b824a800ee0846003b80fd800ee059e003b86a1800ee0e4a003b85048205a0057013b0015c074c005704870015c06940c99002781098009e008a002781938009e00e60027802e8009e0f12002782e88009e162a002781968009e08ae002784078009e0a960027825e8009e15e6002785c38187a003b04a1000ec01cc003b005d000ec1e24003b080b000ec1784003b0507000ec140c003b04ff000ec0004003b052d000ec13d4003b0a99000ec1ce4003b0007000ec1744003b0bcd000ec0cb4003b032b000ec1254003b00e3000ec0074004f01190013c15d4004f08170013c2dfc004f06dd0013c2824004f09830013c0e04004f07370013c26b4004f004d0013c24e4004f0a5f0013c07640b69001d8071800760002001d83a58007609fa001d802280076174a001d81c68007600e6001d839c80076000e001d802e80076179a001d82f080076003a002781b68009e12060994800ec0014003b05e1000ec01cc003b0001000ec1d2c003b04fd000ec2b54003b0045000ec2e94003b038d000ec1ce4003b0007000ec0174003b0789000ec1dac003b05d1000ec2f34003b032d000ec1254003b042b000ec10b4003b01f3000ec126c003b022f000ec228c003b047f000ec01b4003b0737000ec1434003b030b000ec205c003b0121000ec330c003b01db000ec2cf4101d) (ReplayFast.packedGroup 3 0x1d81e48007601d2001d83fb8007601e6001d82e981a7a000f0d410003c0014000f04fd0003c13e4000f04f50003c2abc000f00450003c0004000f022d0003c01cc000f005d0003c1cdc000f0b8f0003c353c000f003d0003c2e94000f074d0003c006c000f07890003c202c000f0a990003c13cc000f073f0003c0b3c000f01750003c2f34000f032d0003c0cac000f04270003c1094000f04230003c27c4000f03cb0003c001c003b0903000ec1004003b0407000ec100c003b0103000ec1d1c003b07b7000ec00cc003b00a7000ec00b4003b0c65000ec0294003b0513000ec227c003b0053000ec110c0941000780228001e0002000781168001e00e60007802e8001e0e6e000785c78001e02ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5858a800160a1e000583c4800160ba2000586a0800160e6e000585c7800160e7e0005850680016000a0007827e8001e09f2000783a68001e09ea000785578001e1a9e0007801e8001e000e001d855e800761632001d86a98007617a2001d8017800760bde001d83a980076088a001d82218007605e6001d82da800760942001d85308007603a2) (ReplayFast.packedGroup 1 0x160002000580ba80016008a0005811680016041e000585d28001608ae000580398001600ba))))
def a10 : List (Nat × Nat) := [(0,0x6082b8126091), (2,0x60824c122060), (19,0x1c80c1056824c122070), (21,0x7d03d01c40d806102f014004001d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb0013c07a4004f02570013c2244004f043b0013c111c004f09710013c2a2c004f093d0013c113c004f06410013c2b94004f009b0013c01dc150d001d8003800760002001d810780076008a001d803980076065a001d822b800760846001d8228800760562001d8166800760b2a001d85798004a000f00050003c0c34000f00010003c05d4000f00450003c08b4000f020f0003c2e94000f00730003c2f34000f032d0003c0cac000f04550003c114c000f0007000ec166c003b001d0013c0cbc004f05450013c009c005b002d0019c0ac4006702cd0019c1654006706130019c185400670af30019c063c006706c50019c11cc0067066f0365400b60bc2002d8283800b60a06002d827f800b609f6002d827b800b61a82002d8002800b60002002d80ba800b6061a002d8013800b61642002d860f800b6003a002d8039800b600ba002d83c4800b60ba2002d82f7800b603aa002d8003800b6008a002d85d2800b613e2002d81f5800b60e7e002d8250800b6179a002d85cf800b6101e002d85ce800b6013e002d826d800b6118a002d8625800b6029a002d82da800b6090e002d809a8173a004f001d0013c0014004f00010013c05d4004f00730013c0174004f0d410013c1784004f05070013c140c004f04ff0013c13ec004f04f70013c00b4004f080f0013c076c004f00270019c2be4006700410411400b6008a002d8164800b60002002d8107800b600e6002d8196800b60562002d82ca800b615e60b5c8013c0114004f02c90013c1134004f00070013c0004004f01750013c2e94004f001d0013c27c4004f03eb0013c1284004f00730013c2f34004f00050013c2e7c004f04570013c0174004f0b150013c143c004f07890013c1744004f032d0013c0cac004f080f0013c2e74004f009f0013c136c004f014d0013c05ec004f06a30013c121c004f08a90013c0c1c004f03090013c155c004f0c050013c29ac004f0c5902da4007600e6001d8003800760b36001d800280076061a001d80008007602ea001d802280076045a001d810780076174a001d822b8007600ba001d858a800760a1e001d83c4800760ba2001d85e680076065a001d86a0800760bc2001d8283800760a06001d827f8007609f6001d827b80076084a001d82118007608a2001d82868007603ca001d815a80076189e001d82638007619ce001d8179800760daa001d8224800760dba001d84d58007608b2001d81888007613de001d860f800760b5a001d822780076004e001d81808007604f6001d818d80076003a002d8164800b61976002d82a4800b60c92002d82da800b60872002d817d800b60646002d80eb800b60cb6002d86a3800b6062e002d827e800b6136a002d82ab8336a003b0005000ec0c34003b0073000ec2f34003b0001000ec083c003b0007000ec166c003b0045000ec2e94003b022d000ec0794003b02b5000ec339c003b0425000ec131c003b06d5000ec1164003b0027000ec26fc003b031b000ec1784003b0507000ec140c003b04ff000ec13ec003b04f7000ec3504003b0175000ec1b74003b0c1f000ec27bc003b0311000ec313c003b0207000ec1284003b0b9f000ec0174003b0789000ec1744003b0455000ec17bc003b06c5000ec34fc003b0649000ec0b2c003b05b5000ec16ec003b03e7000ec055c003b0875000ec173c0ff9000782508001e00e6000785e68001e0002000780ba8001e000a000785cf8001e061a000780228001e045a000781078001e174a0007822b8001e00ba0007858a8001e0a1e000783c48001e0ba2000786a08001e0bc2000782838001e0a060007827f8001e09f60007827b8001e085e000782128001e085a0007849e8001e1632000786a98001e005e000782238001e043a000782f78001e1642000781798001e06460007860f8001e000e001d82868007603ca001d815a8007618be001d826380076101e001d869f80076173a001d836a800760622001d83ce800760056001d840e800761546001d81ad8007609ea001d862880076012e001d81fd8007609f2001d834f800760d7a001d83cd8007609fa001d80a380076117e07868003c1784000f05070003c140c000f04ff0003c13ec000f04f70003c3504000f00050003c0004000f01750003c0c34000f00450003c2c64000f0b210003c307c000f042f0003c10b4000f022d0003c24f4000f04470003c0874000f03230003c01cc000f032d0003c354c000f04970003c0174000f07890003c1744000f05ef0003c1284000f0bcd0003c2e7c000f020f0003c2e94000f032b0003c1154000f04530003c1144000f032f0003c3274000f01d50003c1514000f001d0003c16d4000f06450003c27b4000f04210003c10e4000f02490003c091c000f04e10003c14a4000f04f10003c14c4000f00070016c2af4005b04fd0016c2414005b0b8b0016c34c4005b01930016c1b9c0f0d000783c48001e0ba2000782f78001e03aa0007864e8001e0e7e000782f08001e0a0e000782818001e09fe0007827d8001e09ee0007860f8001e061a00078003800b6068e002d81a5800b618ce002d804a800b60e86002d80d1823d2000f0c9d0003c0c34000f05e10003c141c000f05030003c13fc000f04fb0003c13dc000f01310003c00b4000f05cb0003c001c0067035f0019c006c103d000783c48001e0ba2000782f78001e061a000786338001a005b0c9d0016c14cc005b04ef0016c13ac005b053b0016c139c005b04550016c1144005b05470016c138c005b04e50016c14e4005b04e90016c13b4005b05350016c319c005b035b0016c02540a6d001d82f0800760a0e001d82818007609fe001d827d8007609ee001d86a080076000a001d80008007602ea001d818680076008a001d858c800761642001d860f80076127a001d8223800761aa6001d811680076041e001d85d28007600e6001d81968007608ae001d8222800760596001d8622800760992001d850880076153a001d85798246a000f01d50003c04c4000f07430003c06941845) (ReplayFast.packedGroup 3 0x2d83d4800b619ca002d818f800b605be002d8016800ce0a42003381a7800ce068e003381a8800ce019a00338014800ce18ce0033807e800ce1212087e8016c1f9c005b035f0016c0d84005b00cd0016c03f417b1002780038009e008a002780008009e045a002780398009e179a0027822b8009e004e002d8286800b603ca002d813882ada004f00050013c0c34004f0b210013c01cc004f005d0013c0074004f080f0013c001c004f04430013c0004004f01750013c0114004f022d0013c083c004f0bcd0013c0cb4004f032b0013c3504004f05e10013c141c004f05030013c13fc004f04fb0013c115c004f04550013c114c004f04290013c108c004f04510013c0cbc004f05450013c2adc004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8228800b60a8e002d83c4800b60ba2002d82f7800b6179a002d85ce800b6000e002d8221800b6173e002d8116800b6041e002d85d2800b61016002d854b800b6065a002d8195800b60a1a002d8487800b6196e002d8371800b603ca002d8664800b6189e002d8267800b60876002d821e800b605fa002d849e800b6156e002d8599800b6118e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d8039800b600ba002d800e800b61a7e002d82f0800b60a0e002d8281800b609fe002d827d800b609ee002d86a0800b602ea002d8186800b61642002d860f800b608aa) (ReplayFast.packedGroup 0 0x278013800b6008a002d8000800b608ae002d854e800b6000a))))))
def a11 : List (Nat × Nat) := [(3,0x6082a0126091), (14,0x788304126091), (19,0x4001f80e4060824c122040)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d83c4800b6162a002d8407800b60ba2002d8287800b618ba05b48013c0cb4004f044d0013c110c004f05c10013c0004004f06070013c122c1765001d822980076061a001d822a80076065a001d85e6800760656001d8197800760a8a001d8002800761632001d82cd80076174a001d85cf800760002001d86a0800760b8a001d8226800760886001d82e08007608ae001d800380076004e001d817c800760422001d812580076042e001d848080076005a001d801d800761396001d832c80076003a003d823381b2a0077024b001dc113400770001001dc084400770901001dc085c00770453001dc11540077032d001dc2f340077032b001dc0cbc00770545001dc350400770ba5001dc1cfc00770005001dc2c6400770443001dc17040077043f001dc00ec007b0a1b001ec2ba4007b048b0578400ee087e003b817c800ee07d6003b85d2800ee1a1e003b82cd800ee179a003b82f0800ee0a0e003b822b800ee08a6003b8682800ee0646003b8578800ee157e003b8245800ee0a02003b8288800ee0a0a003b83c4800ee162a003b8407800ee0ba2003b8287800ee18ba05b48016c114c005b04550016c0cb4005b0bcd0016c0cac005b032f0016c1514005b0b190016c2e94005b0d0f0016c166c005b00010016c3504005b05e10016c115c005b04250016c108c005b06190016c099c005b02650016c0c04005b048b0016c1b6c005b0d3b0016c3414005b03230016c0aec005b0abf0016c2a3c005b05010016c26d4005b07870016c0c44005b05050016c16fc005b080f0016c34f4005b01670016c01a4005b015d066d4009e1632002782cd8009e061a002780028009e08a60027822a8009e065a002785e68009e0656002781978009e0a8a002780038009e07d6002785d28009e1a1e002785cf8009e0002002785cd8009e1a82002782e28009e089a002782218009e0b82002782128009e08460027846f8009e0c2e002781738009e004e002d832b800b61026002d8246800b60c32002d8132800b612a2002d8245800b604c2002d837d800b60af6002d8697800b6172e002d862d800b60682002d81ab800b606ea002d818482d92004f0ba50013c115c004f04530013c0074004f04670013c1b2c004f0b4f04a4400760c2a001d83088007608ca001d815d82a3a000f0ba50003c1154000f04250003c1b34000f046d0003c11bc0af1000585e680016065a0005819580016089a00058221800160b82000580008001608ae0005822a8001608a60005821380016084a0005811680016196e00058197800160a8a0005825482ada000304570000c1154000304530000c01cc0003032b0000c0cb400030bcd0000c0114000300010002c083c000b022d0002c05d4000b00050003c0c34000f0007000ec110c003b001d0013c1134004f02c90013c1704004f08df0013c1524004f0a9d0013c0cbc004f05450013c2adc004f06130013c1854004f01e70013c0aec004f0a8f0013c07fc004f0467032b4007600e6001d85e680076000a001d800e8009e173a0027802e8009e101e002780038009e0886002780008009e02ea002785cf8009e061a002781078009e008a002785d28009e0f12002782e88009e065a002786a08009e0bc2002782838009e0a060027827f8009e09f60027827b8009e085e002782148009e0bde002785908009e183e00278013800b60596002d82da800b60842002d8016800ee0972003b853c800ee0066003b8245800ee1792003b80a8800ee0a1a003b8467800ee193a003b83ef80d4a006707890019c1744006705ef0019c16d4006704210019c34fc0067080f0019c0c34006704570019c2c540067050f0019c2e64006706a30019c064c006701a50019c25cc00670c670019c0ff40067055b0019c26e40067079d0019c17340705002d8039800b600ba002d83c4800b60ba2002d8022800b6004e002d8165800b60b6a002d8002800b6003a002d869f800b60bc2002d8283800b60a06002d827f800b609f6002d827b800b61a82002d8000800b602ea002d8186800b61642002d860f800b6179a002d85ce800b6000e002d8221800b6045a002d85d2800b6065a002d8229800b6085e002d8215800b608b2002d8256800b60962002d856a800b608c6002d822f800b60e62002d8365800b612fe002d85c1800b61732002d827e800b611a2002d83d9800b60282002d816e81c52004f00050013c01cc004f005d0013c0074004f0d3f0013c1784004f05070013c140c004f04ff0013c13ec004f04f70013c3504004f00010013c05d4004f030d0013c2c84004f0c1f0013c2f34004f0b9d0013c001c004f04430013c0114004f0ba50013c1e24004f05d10013c0cb4004f04530013c1144004f00270016c12b4005b04b10016c2b54005b04630016c117c005b04610016c1cc4005b097f0016c1904005b04fd0016c2344005b061b0016c1d34005b02dd0016c16d4005b0b830016c006c005b014105384009e000a002780398009e00ba0027800e8009e1a7e002782f08009e0a0e002782818009e09fe0027827d8009e09ee002786a08009e0002002780ba8009e061a002785908009e183e002783c48009e0ba2002782f78009e179a002785ce8009e000e002782218009e173e002780228009e045a002781078009e174a002781968009e06560027822b8009e08aa002782298009e153a00278013800b6065e002d839f800b60a8a002d8309800b60c2a002d818f800b6005a003382da800ce0d9600338210800ce03fe00338233800ce0d820033832b800ce03ba0b988016c0c8c005b00050016c01cc005b005d0016c0074005b0d3f0016c1784005b05070016c140c005b04ff0016c13ec005b04f70016c3504005b00010016c05d4005b030d0016c2c84005b0c1f0016c1e24005b05d10016c17bc005b0bcd0016c2e74005b080f0016c001c005b0b9f0016c0114005b022d0016c115c005b0ae50016c0ae4005b009b0016c2a3c005b0a250016c11dc005b04730016c22e4005b0a130016c33c406b5) (ReplayFast.packedGroup 3 0x44d0013c1704004f00010013c009c005b0b530016c272c005b04790016c2ba4005b0ae70016c0b14142d002780008009e089a002782218009e0b82002781968009e179a002781958009e065e0027801d8009e004e002d814e800b60dda002d864c800b60862002c801dc115c007704bd001dc245c007702a1001dc0a64007702b7001dc180c00770269001dc2a3c007702bb02f9400b608a6002d822a800b6065a002d85e6800b60656002d8197800b60a8a002d858c800b607d6002d86a0800b6174a002d839f800b6000a002d8687800b60b36002d8000800b60bc2002d8283800b608ae002d8013800b608ce002d814e800b608ca002d8325800b60646002d855f800b60a02002d8288800b60a0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2786878009e0b36002780008009e1a82002782e28009e089a002782128009e004e002d832b800b612b2002d8366800b608da002d8237800b61202002d8606800b60c96002d8191800b6157e002d8280800b60a0a002d83c4800b60ba2002d82da800b603b2002d8560800b6029a0b8a8013c110c004f09770013c08dc004f02390013c0cb4004f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27800e8009e12ee0027811b8009e0472002782298009e061a0027822a8009e065a002785e68009e0656002781978009e0a8a0027858c8009e07d6002785d28009e000a) (ReplayFast.packedGroup 0 0x9e0886))))))
def a12 : List (Nat × Nat) := [(0,0x304126091), (2,0x38a10007f83f41c00c105782a413c093), (3,0x3fc1bc0be05d02b814e093), (14,0x7142000ff07e830417c0a904f024c0c2041), (19,0x7142000ff07e830415209e04982200c2041), (25,0xd5e0fc07c03c01900b6056027013009303081780a0020), (29,0x10007f83f41e20e9072038019c0c505802a4126090)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8a8026c114c009b04510026c3504009b06410026c0004009b09470026c326c009b0bcd0026c1134009b04430026c1704009b09cb0026c11e4009b01c70026c285c009b0c570026c345c0dad004780008011e065a004785e68011e0656004781978011e19fa004786818011e128e004783df8011e061a0047864d8011e1736004782268011e1a82004782f08011e08aa0047802380136009a0051828280146101e0051840080146009e0051828c801460916005182a980146169a0051814880146007e0051811c801461786005182cd80af2009f08010027c2f34009f01710027c0cac009f05810027c22b4009f05bf0027c28e40d1d004d80b8801360002004d867e80136089a004d8221801360b82004d86a08013608ae004d821480136085a004d82808013609fa004d827c8013609ea004d855780136156a004d85ad80136131a004d849680136110a004d811c801360e92004d85e18013613ee004d845580136053a0a8e8023c0004008f032d0023c2f34008f032b0023c0cbc008f0d030023c251c008f030d0023c326c008f0b9b0023c1134008f04430023c3504008f04550023c1144008f04530023c1d64008f077f0023c1254008f04250023c10a4008f042d0023c2aa4008f073b0023c0d14008f082b0023c0f84008f05d10023c2634008f092d0023c05ac008f07890023c08e4008f024b0023c0e94008f07850023c22f4008f038b0023c24cc008f08ab0023c2fdc008f09c70023c0a740d99003d8002800f6065a003d86a0800f60bc2003d8283800f60a06003d827f800f60a1a003d84e4800f619b2003d801e8011e16fe0047827a8011e09f2004782968011e09fa004784ed8011e0a020047839d8011e0a0a004782e881e22007b0005001ec1434007b0d41001ec0cb4007b09c9001ec3364007b0cff001ec2874007b0bcd001ec2e7c007b0001001ec2e6c007b05c5001ec0c34007b044d001ec110c007b0495001ec344c007b0617001ec093c007b0251001ec137c007b02f9001ec0bfc007b0b5f001ec0074007b0b59001ec12bc007b002d001ec122c007b0d01001ec0ea4007b0a210554400b6179a002d868e800b60f72002d85cc800b602aa002d8240800b602fa0682800ec0cb4003b044d000ec110c003b05c1000ec272c003b0479000ec2ba4003b0a1b000ec122c15e10005819680016061a00058226800160886000582e0800160002000586a080016000a001d800e800b60a1a002d84e4800b6005a003d830b800f6049e003d826f800f605f2003d8023800f6007a02508023c109c008f0b190023c166c008f06d30023c115c008f0a950023c2e94008f0bcd0023c2e7c008f00010023c2e6c008f0d410023c1714008f00410023c0c0c008f048b0023c0114008f0a8f0023c0c44008f003f0023c1414008f07850023c1404008f04fd0023c13e4008f074d0023c13d4008f0aaf0023c2a94008f010b055140116057600458155831a200830d0f0020c2f3400830b9f0020c000400830b9b0020c0cb400830d410020c17140083030d0020c108c008304510020c113c00830d3b0020c0c040083000d0020c1e240083080f0020c17440083016b0020c16d4008300270020c13f4008304f90020c13d4008307530020c2a9400830aa30020c2ad40083000f0440400360a0a000d83c2800360a02000d827e8003609f2000d83a68003609ea000d83a980036155e000d8552800361546000d800681592007f0bcd001fc0cac007f0789001fc203c007f05d1001fc1ee4007f05b5001fc075c007f0b99001fc1a8c007f017d001fc1a0c007f08a9001fc1a04007f0155001fc26440709003d8226800f60886003d84e5800f615d2003d8102800f6058a0c0c8016c0cb4005b001d0016c1434005b09c90016c2c64005b0ba50016c0c34005b00050016c343c005b0bcd0016c2e7c005b00010016c2e6c005b0d410016c1714005b044d0016c110c005b05c10016c1784005b05070016c140c005b04ff0016c13ec005b04230016c1144005b0b7f0016c13d4005b04f90016c14b4005b04fd0016c1404005b05050016c1e24005b080f0016c1744005b00270016c16d4005b09330016c272c005b04790016c2d3c005b057b0016c14ac005b05d90016c0bb4005b044f0016c1464005b0c5b0016c018c005b03ed0016c1bec005b05a90016c0c24005b03070016c051c0905002785e68009e02d60027822b8009e0a02002782828009e162a002782878009e0f12002782f08009e11f6002784cb8009e0002002785cd8009e1a82002782e28009e0a0e002782818009e09fe0027827d8009e09ee002782288009e03ae002785c58009e028a002780be8009e1332002780498009e0662002783e38209a003b030d000ec0014003b0b19000ec166c003b032d000ec1134003b0443000ec0004003b0d41000ec10bc003b0427000ec1094003b0429000ec108c003b001d0013c08e4004f02370013c009c005b06190016c0994005b048b0016c278c005b0bb30016c1174005b06cf0016c00b4007b04b7001ec2404007b0431001ec3074007b02c1053c400b60002002d8186800b6003a002d811b800b60472002d8002800b6084a002d86a0800b60846002d8013800b60c32002d8196800b604ca002d84f1800b60916002d85d9800b608ba002d8221800b6089a002d82e0800b604c2002d8697800b61632002d82cd800b6084e002d82b4800b60b5a002d8016800f60c8e003d82f9800f6087e003d8684817ea005b0ba50016c343c005b0bcd0016c0004005b0d410016c1714005b030d0016c1094005b04230016c1864005b048b0016c2e7c005b0d3b0016c109c005b05690016c0c44005b03010016c0cb4005b025b0016c099c005b04430016c25dc005b02370016c0fac005b073f0016c166c005b05e10016c0c8c005b02c50016c0b1c005b06530016c0804005b0d090016c2afc005b05010016c26d4005b07870016c1414005b05bf0016c27ec005b010d0016c203c005b01670016c01a4005b0ac10016c05740e09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d855a8013607ea004d849580136125a0784801fc0004007f032d001fc2f34007f032b001fc0cbc007f0cfd001fc340c007f0171001fc011c007f0947001fc1efc007f030d001fc326c007f0b9b001fc1134007f0443001fc1704007f0d41001fc1e24007f0b15001fc203c007f004f001fc00fc009b048b0026c0d8c009b03530026c0ce4009b03f50026c0f84009b099b0026c1374009b017b0453400fe061a003f864d800fe0002003f8196800fe179a003f8195800fe065e003f867e800fe1a06003f85cd800fe0f7e003f84a3800fe101e003f8400800fe02e2003f8023800fe089a003f8221800fe0b82003f86a0800fe084a003f8211800fe0c32003f8026800fe007e00518218801460422) (ReplayFast.packedGroup 2 0x1fc0014007f003d001fc0c34007f0c9b001fc1cd4007f032d001fc2f34007f032b001fc0cbc007f0b9f001fc0004007f0d41001fc1714007f0cfd001fc251c007f0d03001fc011c007f0617001fc0134007f0789001fc00fc00a3073b02e8401360a0a004d82808013609fa004d827c8013609ea004d8557801361546))))
def a13 : List (Nat × Nat) := [(2,0x1c508003fc1fa0c10548278126061), (6,0xd5c1c505b02b013c09c04c017809003b), (14,0xe284001fa0f907803801820b10548280138093), (19,0x32e87141c80c104f024c0f207103080f807602f), (22,0x7141fc0c8057026012608003c81c40c205e0280100060020), (30,0x1c508003f41820a904f024c0c2040), (31,0x38a10007e83c01820ae0548278126061), (32,0x38a0f807803901980c105b02b815809e04e024c0c203b), (34,0x3fc1fa0ee075833c19a0aa), (38,0x6ae0e2827013009004001840bc04f02080c005e020), (39,0x1abc38a09304001fc0e206102f014009a03e01800bc04000e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32d0002c2f34000b0b9f0002c0014005b03290016c0b44005b02c90016c2044005b002d0023c33ac008f0cd90023c32e4008f050d0023c0934008f00470028c003c00a30cef0028c122c15f5004786a08011e19720047866c8011e0a1a0047839f8011e192e00478023801460002005182f0801460a0e005182818014609fe0051827d8014609ee0051834580146009a0051800d80146155e005184128014612ae0051802882ce2009b05a10026c1d34009b0b3f027e4011e028a004780c58011e035a00528016c0ca4005b0bcd0016c2e7c005b00010016c2e6c005b0d410016c1714005b030d0016c110c005b0cff0016c33f4005b003d0016c2d64005b0a1d0016c00fc005b04f50016c2abc005b0b7f0016c2ad4005b03e90016c344c005b06170016c00b4008f03c50023c0be4008f0d1f0023c294c008f02550023c0e54008f038f0023c0bfc1a01002d801f800b609ea002d85bf800b61a26002d85e6800b60656002d80168011e0916004785ba8011e0b02004784478011e15920b06801fc1784007f0507001fc140c007f04ff001fc13e4007f052d001fc13f4007f09db001fc1404007f073b001fc1414007f05d103c4400f60002003d85e6800f619fa003d8194800f6065a003d8195800f60886003d8197800f60476003d8126800f60f7e003d84a3800f61a06003d84e3800f6007a003f85b982402007b0d41001ec1cfc007b0001001ec2f34007b0b9b001ec015c0099000585e680016173e0005819680016065600058000800161a82000582e280016061a0005822680016088600058002800f6007a003f8197800fe0e6a003f801f8011e008e005d802e8017e12a2005f850a8017e00d60616802ec000400bb032d002ec2f3400bb032b002ec0cbc00bb0cfd002ec340c00bb07bf002ec0c3400bb044d002ec350400bb005d002fc017c00cb00650034c01a400db093d0036c0fac00db006b0036c240400db02390036c271c00db073f0036c03a400db014d0036c064400db01b70029401ae042e006b8226801ae0886006b82e0801ae064a006b8000801ae08ae006b8211801ae08a2006b842c801ae0862006b8157801ae089e006b84b1801ae12de006b8521801ae12aa006b823a8157200d302170034c0cb400d3044d0034c110c00d305c10034c0c9400d304230034c114400d3059b0034c345c00d300670034c216400d3095502274019e0002006784808019e04720bc28032c085c00cb032d0032c113400cb04430032c170400cb00010032c2d4c00cb09330032c337c00cb02390032c166c1785005f810b8017e065a005f82268017e0886005f82e08017e0002005f82178017e084e005f82168017e1ab2005f825a8017e087e005f82188017e16a6005f866f8017e0ce2005f811c8017e0b36005f83688087a00bb0217002ec0cb400bb030d002ec113400bb0443002ec170400bb0457002ec017400bf04b5002fc2ba400bf029f002fc246400bf0c0d002fc3044122d005d810b80176179a005d819680176089a005d8221801760b82005d8000801761a82005d8026801760f12005d82e88017600ba005f81f18017e0e7e005f82da8017e1a2e0cde802ec350400bb0001002ec2f3400bb004d002ec1e2400bb05d1002ec1cec00bb03b7002ec236c00bb0b9b002ec0cb400bb030d002ec113400bb0443002ec221400bb093d002ec345c00bb0057002ec24cc00bb0ae9002ec253c00bb032303614015e0f12005782e88015e0656005781868015e0b6a005786798015e07ea0057847a8015e159a005780788015e029a005782008015e170a04868023c00fc008f02170023c0004008f04270023c1094008f032d0023c2f34008f032b0023c00f4008f032f0023c12a4008f00050023c1cd4008f0b9f0023c3504008f05c50023c0c34008f044d0023c110c008f05c10023c0bdc008f00590023c2cec008f0cb90023c12d4008f073f0023c011c00af0057002ec185c00bb0cf3002ec095c00bb08f5002ec088400bb00f1002ec03e400bb093d002ec3334199d005781868015e089a005782218015e0b82005781968015e16760057825a8015e08ae0057854d8015e042e005782118015e08a2005780288015e0472005785158015e0ad6005780ff8015e151e0057823b8015e054a005782f98015e1486005781488113a008f044d0023c110c008f05c10023c115c008f0a9b0023c085c008f00010023c109c008f04250023c12a4008f0d410023c108c008f04510023c2584008f0a150023c28ac008f056b0023c185c008f01ff0023c2a3c008f04770023c0a94008f05f30023c290c008f02910227400fe000a003f801e800fe0e6a003f85e6800fe173e003f8000800fe1736003f8196800fe1a82003f82e2800fe061a003f8226800fe0886003f82e0800fe064a003f822b800fe0846003f8228800fe007e004781068011e008e0057802b8017612be005d85db8017610b2005d821880176151e005d82278017603fe0962802bc016400af030d002bc326c00af032d002bc2f3400af032b002bc0cbc00af0001002bc350400af0051002bc08e400af07bd002bc015c00bb03eb002ec0fcc00bb0ca9002ec354c00bb0335002ec13e400bb000f002ec2cfc09f90059864b8016601760cd6802bc0c3400af0c9b002bc000400af0bcd002bc2e6c00af0d41002bc03a400af014d002bc064400af01b7002bc1a8c00af0307002bc015400af0cb90029401561a820055823c801560df60a0e8029c0c3400a70cb10029c32bc00a704fd0029c2abc00a704f9027a401460002005185e680146173600518226801461a820051825b801461202005185a9801460612005186a9801460f960051865c80146090e005181f5801460e7e005180a6803a2008f0c9b0023c1cd4008f032d0023c2f34008f032b0023c0cbc008f00010023c3504008f06170023c2854008f02570023c0bfc008f02210023c089c008f093d0023c2f7c008f073f0023c0fac008f000f0023c03a4008f00eb0023c03c4008f076d0023c1fa413f9) (ReplayFast.packedGroup 3 0xb43002bc1e2400af0001002bc0d0400af030d002bc12d400af092f002bc07c400af0369002bc0fd400af03c5002bc24ac00af0a5303c240146179a0051819680146065600518192801460002005181648014610220051802580146065e00518126824ba00970d410025c143400970cd905ac4011e0002004786a08011e0bb6004780168011e0f2e004781ab8011e009605f08016c157c005b071f0016c1134005b04430016c0b44005b085d012940016061a0005822680016088600058000800161a82000582e280016000a002d8284800b60bb6002d82f2800b60be2002d85fd800b6174a002d81ab800b6042e002d865e82172000b00010002c3504000b05c50002c1134000b03250002c0cac000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d8000801760682005d81bd801760a0a005d82808017609fa005d827c8017609ea005d854c8017609e6005d85118017608a2005d863a801761686005d85cd801760886005d86a08017606d2005d85c880176198a005d80728017601420b46802bc0f8400af032d002bc2f3400af032b002bc0cbc00af0451002bc31d400af05b5002bc174400af) (ReplayFast.packedGroup 1 0x17607c2005d819680176179a005d819580176065e005d82da801760ba2005d83c4801761196))))
def a14 : List (Nat × Nat) := [(2,0x1fa0c10548278126061), (22,0x3880fd07c8304152093), (30,0x7142020fe07c03c01820bc05702a412606102f010404001f), (31,0x5f907f02b8126040), (35,0x3880fd06082a4126061), (37,0xe283f81f00f0060824c0f0040), (38,0xe2833816c093048018406c00e), (40,0x1c508083f41f00e0060827c126078), (41,0x38a17e0bc05801fc0f805b026012608003080f8070020), (42,0xe284001fc0fd07c83c01c00d806082bc152093), (43,0x38a0fe07c030413e09303c0184082019), (44,0xe283f81820af049810407e01f), (46,0x1c507c030415209c04981e00c204101d80dc040019), (51,0x6082f015c0ac04e824c08203a), (53,0x4001fa0f1062830415c0ad0548274126041)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17827a8005e152e001782878005e09f2001782908005e09fa001782808005e132e001784da8005e0a0a001785118005e0f120017859f8005e065e001786648005e069a0017801f8005e158e001785d28005e05920017858c8005e045e001785368005e0a5e001784878005e1566001780658005e1102034a800ac0004002b0047000ac2f34002b0b9b000ac0cb4002b032b000ac0014002b030d000ac1134002b0443000ac1704002b0d41000ac1784002b0423000ac0144002b0131000ac0fa4002b0017000ac0cbc002b01d9000ac0174002b0015002fc2ad400bf033f002fc13d400bf04f9002fc13f400bf0501002fc265c00bf09b5002fc23ec00bf0505002fc017c00d302f90034c036c00d309610034c01a400db0bad0036c251c00db09510036c16ac00db05a10036c0c6c00db0b110036c00ec00db09550544401a6002e00698002801a6008e006985e6801a60002006985cd801a600a2006981f4801a6065a00698195801a6065e00698098801a603b20069802e801a6002a006982f0801a6156a0069827a801a609f20069827e801a6132e006984da801a611f60069802f801a612c20069806f801a601b60069817c801a60a0200698282801a60f12006982e8801a61272006983c6801a6061a00698226801a608860069865c801a6133e00698032801a603e2006983e4801a619860069858c801a61aa6006984ce801a60e7600698191833d200cb08df02d94017e0002005f855a8017e09ea005f827c8017e09fa005f82808017e0a0a005f849c8017e029e005f80a48017e0376005f80a68017e03b2005f802f8019605ee006581158019600ca0069806c8329200cb0ca700744017e0002005f855a8017e09ea005f827c8017e09fa005f82808017e0a0a005f83c48017e08ae005f819f8017e0a1e005f82f08017e0a0e005f82818017e09fe005f85d68017e0a5a005f84c58017e13a6005f85638017e0cfe005f856281a92002b0047000ac0004002b0bcd000ac2e6c002b0131000ac0cb4002b032b000ac0cbc002b01d9000ac0174002b0193000ac04fc002b014d000ac0fa4002b0005000ac1134002b0443000ac10a4002b042d000ac005400bf0b3f002fc13f400bf04f9002fc13d400bf005f0032c273c00cb0ad30032c19f400cb02df0032c0b7400cb00650034c2eb400d308a50034c23d400d30aa30034c07c40cb90065827c80196000a00658226801960886006582e08019608ae006581068019604560065849d8019619520065835a8019601d20065805c8019617760065858c80196151e0065803080e9200bf04f9002fc113400bf0443002fc170400bf0001002fc115c00bf042f002fc10a400bf02f9002fc026400bf05b9002fc1d4c00bf0431002fc29e400bf0a03002fc0c7400bf0a8f002fc1a5400bf01ff002fc0c4c102500158023800560002001585e68005617360015809880056065a0015819580056065e001580ec8005600ba0015809f800560282001581f480056000a00158170800561662001584b080056002a005f82478017e0e32005f833c8017e03e2005f83e48017e078e0a22802ec2d240d45001780288005e07d2001780988005e0002001780238005e179a001785cd8005e000a001781748005e0bc2001782868005e19920017802e8005e007e0017827a8005e156a0017800b8017e00be00658008801960e96006581bb8019609fa0065854c80196132e006582798288a002f0005000bc0ba4002f0047000bc1434002f0cc9000bc0174002f003f000bc13d4002f0b7f000bc2a8c002f03c5000bc0c34002f0c87000bc0144002f03e9000bc04c4002f0001000bc2f34002f0b9b000bc0cb4002f02f9000bc005c00cb06790032c050400cb06a30032c2794095d0017817c8005e007e0017827a8005e16fe001785518005e078a001780008005e156a001781868005e190e001785e68005e1736001782218005e084a0017816e8005e00060017800b801961a3a006582458019616ea0065809c801960906006580a1801960eee006581fc8019607de006585af80196127a006582188019617f20065868b801960dda06cc802fc00fc00bf04f5002fc2dfc00bf0aa3002fc0f1400bf030d002fc321c00bf0bcd002fc015c00bf0003002fc347400bf048b002fc2dd400bf0139002fc29cc00bf013f024140176000a005d817480176008e005d8286801761992005d80288017607d2005d80988017608a2005d8229801761a82005d8186801760c8a005d800080176179a005d85cd80176089a005d8221801760b82005d822b801760856005d821680176174a005d8164801761632005d81178017614da005d835680176152a005d814b801761a46005d82cd80176121e005d81298017603e2005d81708017604ee005d8139801761a1a005d8682801760c2a005d817c80176151e005d81918017608ce005d802e8017e066e005f819e8017e0b42005f81998017e066a005f80658017e0796005f81f78017e00c6005f86478017e016e00b0802ec017400bf035f002fc1f2400bf035d002fc0d9c00bf035b002fc032c00bf016b002fc018c00bf087d002fc177410e1005d81e280176181e005d802b8017605ba005d8001801760bba005d8315801760e5204f2802bc19f400af0025033c4014600020051802380146179a005185cd80146065a005180028014605d20051818680146089a00518221801460b82005186a08014608aa005182288014608a6005183ac801460efe0051822b8014606f6005182da801460682005182e8801460f1200518282801461196005182808014609fa0051827c8014609ea0051854c8014609e6005185118014600a20057802b801760a1a005d85bf801761392005d86648017606d2005d853e801760096005d81c980176045e005d854a80176052e005d804980176169609d0802bc0c3400af0005002bc011c00af0051002bc113400af0443002bc000400af0057002ec2e9400bb0b19002ec08bc00bb039d002ec017400bf01f1002fc22441201) (ReplayFast.packedGroup 3 0x4530028c114400a30ae90028c014400bf01ed002fc094c00bf0205002fc2bc400bf06db002fc122c0c810051822180146000a0051802380146002e0051800a80146089a005182e080146065a005182868014616ae0051816880146061a0051800e8093a002f02e9000bc0004002f0d41000bc1784002f0507000bc140c002f04ff000bc13ec002f04f7000bc0bac002f0a29000bc2f9c002f0a6d000bc1434002f0cc9000bc00fc002f0d13000bc13d416fd0015800080056008e001585e680056173600158196800560656001580028005605d200158221800561a82001582f0800560a0e001582818005609fe0015827d8005609ee0015822b80056002a001785578005e0692001781aa8005e104a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x443000ec005c003b0015000ec24cc003b005f000ec0144003b032f000ec0b44003b030d000ec0004003b092f000ec08bc003b0257000ec085c0039005f80008017e03e209008028c110c00a300050028c011c00a300170028c005400a3044d0028c170400a3032d0028c143400a30b570028c0b4400a304790028c272c00a3030d0028c350400a3) (ReplayFast.packedGroup 0 0x3b0047000ec0cb4003b0bcd000ec0cac003b044d000ec0014003b))))
def a15 : List (Nat × Nat) := [(10,0x3f41f00c1054824c0c2020), (11,0xe283f41820b804f824c0c2021), (14,0x1fa0c10548280126061), (40,0x3f41820a904e024c0c2040), (43,0xb005001c00c004001900a004401c008), (46,0x1c50b0033812608003081600a0020), (47,0x1820bc056027c13a093), (50,0x1fa0e006082f81700b0057828013e093)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcd0024c0de4009305050024c1404009304fd0024c13e4009304f50024c2a64009304f30024c288c00930d210024c0d9400930d410024c1254009308210024c010c0093044d0024c115c0093050d0024c3324009303910024c3454009302c90024c08bc00930a950024c0a5c00930b7b0024c2d2c13a1004780028011e002a004781d78011e0bb60047800b8011e089a004782218011e0002004786a08011e092a0047830b8011e156200478023801260a1a00498024801461a2a005181068014619b2005181698093a009304950024c001400930ab10024c011c009300150024c0ebc009305db0024c2f3400930b510024c000400930d410024c005c009306170024c0d94009308210024c1cdc00930ba50024c0b2400930b190024c0e6c009304df0024c042c0019004780028011e002a004781d78011e0bb6004785e68011e16a20047800b8011e06ca004786a08011e092a004784108011e00020047819d8011e00860047839b8011e008e004985d2801261632004986a880e6a008f00170023c0014008f03650023c0fd4008f00150023c0ebc008f05db0023c2f34008f0b510023c1cdc008f08cb0023c0004008f033b0023c0de4008f05050023c1404008f04fd0023c13e4008f04f50023c2a64008f04f30023c288c008f075b0023c115c008f03ad0023c143c008f0d410023c1254008f08210023c010c008f03e90023c1154008f04510023c114c008f07590023c149c008f044d0023c110c008f05c10023c12d4008f0aa70023c1534008f00c90023c244c008f06910023c06dc008f01ad0023c03a4008f083f04944005e002a001780028005e089a001782218005e0002001786a08005e092a001782f28005e0bf2001781958005e065a001785e68005e0e6e001784108005e0676001781bc8005e0a0a001784658005e0a020017827e8005e09f20017827a8005e16fe0017854c8005e065e001782798005e1446001780168005e15620017800b8011e127a0047858c8011e1a2e0047825a8011e07360047855e8011e195a004780d683532005b04430016c0004005b005f0016c07c4005b0b730016c24bc005b022f04484005e000a001782fc8005e0e6e001782828005e0a020017827e8005e09f20017827a8005e16fe0017858f8005e0bca001784658005e00020017819d8005e179a001781bc8005e1532001782798005e1446001786a08005e092a001784108005e0092001784ec8005e1a420017800a8005e075e001781968005e0656001782268005e0886001782e08005e064a0017822b8005e0846001782288005e16a2001780ad8005e01e20017801a8005e0afe001781d58005e05a60017810b8005e002e002d83a9800b610b2002d8035800b6055e002d8227800b615360a42800bc0de4002f0737000bc1414002f0501000bc13f4002f04f9000bc13d4002f0a99000bc13cc002f0589000bc0264123d0015800280056089a00158178800560002001586a080056092a0015821580056085a0015849980056005a001585e680056002a001782fc8005e12020017802f8005e0e6e001784108005e07120017819d8005e1a42001781758005e1562001782828005e13b2001782c48005e001e001785a88005e0a020017827e8005e09f20017827a8005e16fe0017804c8005e0472001784328005e0cf60017801a8005e00f20017841f8005e02b6001783c18005e1852093c800ac00b4002b032d000ac0b44002b0479000ac1134002b0443000ac1704002b0423000ac1144002b0015000bc0074002f044f000bc0a3c002f059d000bc1aac002f0015000bc108c002f0451000bc00b4002f032d000bc1134002f0443000bc1704002f0479000bc0b44002f001d000bc113c002f028f000bc3204002f0001000bc3504002f05e1000bc141c002f0503000bc13fc002f04fb000bc13dc002f0457000bc1154002f0069000bc1b1c002f00170023c0bac008f05930023c3084008f0223012840076051a06fa800bc0054002f002d000bc2f34002f032d000bc0cac002f0443000bc272c002f02ed000bc0b44002f0479000bc24cc002f044d000bc1704002f0001000bc3504002f0457000bc1154002f0427000bc1094002f0423000bc310c002f02bd000bc199c002f0a8f000bc166c002f0317000bc0a6c002f04c1000bc3034002f046f000bc304c002f02f9000bc0834002f0be5000bc2f0c002f08d3000bc08dc002f0cff000bc2874002f0b5f000bc00fc002f0d13000bc3474002f0cef000bc13d4002f0aaf000bc2ad4002f0893000bc01bc10a10015801680056179a00158196800560886001584e58005605da001581688005608f20015849980056000a00158226800560b8200158000800561a820015824a8005608ae0015822a800560e6e001584108005606ca001581c4800560676001581bc800561a4200158574800560a0a0015846580056078a001581fc800560016001580218005600d2001582808005609fa0015827c8005609ea0015854c8005609e60015851180056002a001781d58005e013a001784e88005e0062001780378005e0cea001784288005e06120017818b8005e0cce02bc800ac00b4002b032d000ac1134002b0443000ac1704002b0457000ac085c002b029f000ac2464002b0c0d000ac3044180100058226800160886000582e08001600020005822b80016061a0005800280056008e0015819580056065a001585e680056002e0015800a800761266001d81688007600be001d85748007600a2001d819780076003a0055811c8015600d2005582d58015616760055800280156089a0055822180156008e0055800b80156002a005584998015600be0055802880156003a0055811c80156061a0055800080156065a005585e6801560656005581978015608ae005582e08015605a2005585748015600d2005582d58015604960055823c801561a82005585078015600aa006d8245801b604ca006d82d6801b600c2006d862182a3a00d302bb0034c2a3c00d302b90034c0a6c1819) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b8221800ee0b82003b8000800ee1a82003b822a800ee08a2003b8229800ee0eb2003b824a800ee08ae003b8213800ee084a003b8211800ee0e6e003b8410800ee075e003b81b2800ee0676003b81bc800ee0a4e003b81d6800ee0a0a003b81e2800ee0bb6003b8021800ee0a1e003b8280800ee0656003b8196800ee179a003b8690800ee1196003b83ad800ee09fa003b827c800ee09ea003b854c800ee09e6003b8511800ee008e003b8024800ee065e003b81fa800ee00760051864380146096a0051855380146125e005182a6801461226005180f6801460b560051847f80146018600518348801460356005180d480146037200518358801460236005182f6801460a26005181e181d0200770005001dc0054007703af001dc176c0077032d001dc2f340077032b001dc110c0077044d001dc170400770017001dc011c00770049001dc0cbc00770737001dc232c00770001001dc0cec00770379001dc141400770501001dc13f4007704f9001dc13d400770a99001dc13cc00770a23001dc348400770365001dc350400770495001dc208400770457001dc2e94007702c9001dc2c640077039b001dc0094007702f9001dc028400770099001dc16e4007703ab001dc1d4c00770a9d001dc00ec00a302af031a40096153200258279800960086002581e280096084e00258212800960846002584e880096181e00258012801460d6205128024c0ba4009307370024c232c009300010024c0cec0093) (ReplayFast.packedGroup 0 0x5800b80016002a00058002800ee089a))))
def a16 : List (Nat × Nat) := [(2,0xfd0700304152093), (10,0xfd07c8304152093), (11,0xfd06082a413a093), (14,0x2000f907a03841920a9), (18,0x174017009c04c024c0a003b01b80c004401d00c804401c004), (22,0x7003381820bc054827c13a093), (52,0x7f83f41f60f907903901820a9)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b82e0801ae08ae006b85d2801ae1632006b824d801ae0a12006b8196801ae0a1a006b84e4801ae152a006b8028801ae05fe006b865b8343a00a30ba50028c142400a3050d0028c0a4c00a30bcd0028c178400a305070028c140c00a304ff0028c13ec00a304f70028c000400a30d410028c126c00a30c210028c2c6400a302d50028c113400a304570028c010c00a304fd0028c140400a309970028c26d400a308fb0028c141400a307890028c2c5400a3080f0028c143c00a305570028c26cc00a300470028c2e4c00a307c90028c0ccc00a3000f0028c31e400a30b350028c0be400a30d350028c08b404a5004782808011e0a0a004782f08011e174a004782848011e11f6004785e68011e0936004780008011e1a82004782838011e0a060047827f8011e09f60047827b8011e008e00518198801460b420051841380146120609948023c2e94008f05090023c1784008f0bcd0023c26cc008f04570023c1404008f05050023c2c54008f050f0023c1e24008f09b50023c265c008f050d0023c141c008f05030023c13fc008f04fb0023c13dc008f00010023c3504008f049b0023c3084008f00470028c222c00a305eb0028c332400a304f30028c0db400a30a230028c024c00a309e10028c01e41349004785d28011e0a12004782f08011e179a004784d98011e0a02004782828011e11f6004786a08011e092a004780078011e0052004784818011e0d120047801a8011e166a0047817c8011e0126004781298011e045a004785568011e132a038c8021c14240087059b0021c13e40087074d0021c13d4008703cb0021c2abc00870ab50021c2a8c00870aa50021c0f740087000f0021c006c008700290021c1aec008707230021c0c8c008700ab0021c192c0087031f0051400ee000a003b800b800ee0002003b86a0800ee0b86003b82c9800ee1412003b8195800ee179a003b8035800ee0076004385d28010e16320043824d8010e0b36004384f88010e00860047827e8011e09f2004783a68011e09ea004785578011e156a004785518011e154a004781e28011e001e004785e78011e0036004780148011e0d76004783c28011e0e46004783db8011e10d6004782058011e0156004782008011e102a004782048211a0087003b0021c2c6400870ba50021c00140087049b0021c27c400870d410021c1cfc0087006b0021c170c00870bcd0021c2824008700170021c0004008705930021c00540087044d0021c110c008705c10021c1784008705070021c140c008704ff0021c13ec008704f70021c115c008705010021c1e1c008700430023c1414008f05190023c0c2c008f07890023c2c54008f0d270023c1744008f050f0023c300c008f05b50023c3174008f00a10023c20a4008f09ff0413400ee00d6003b82e1800ee000a003b800b800ee002a003b8221800ee0bc2003b8283800ee0a06003b827f800ee0076004780238014609fa00518280801460a0a005183c4801460ba20051839d8014600a2006d817f801b6138e089c8035c001400d700170035c283400d7021104a74015602660055835b81a5200a305c30028c178400a304430028c005400a300170028c001400a3003b0028c011c00a304fd0028c26d400a305010028c141400a304570028c2c5400a3050f0028c2f3400a3044d0028c170400a307890028c174400a3073b0028c153400a305b50028c072400a309d70028c23ec00a309350028c06dc00a303e30028c0cb400a3032b0028c0cbc00a30d410028c000400a305930028c0b5400a304550028c114c00a300430028c03a400a306310028c07bc1429004782128011e0002004782e18011e065a004785e68011e0656004781978011e084e004783318011e1412004786a08011e0b26004782158011e085a0047827c8011e0b72004783a58011e09ea004785578011e156a004785518011e07c2004780088011e07ea0047802380146175a005184ef801460cca00518452801460e9a005181858014604460051849e8014600a2005583c4801561196005583c280156147a00558012801560f620055803c830aa00a305c30028c2f3400a303b70028c174400a308db0028c16d400a3073b0028c072400a3017f0028c03a400a301b7034840126078a0049801c80126006e0049801a80126109a00498358801260bba004982f681d8a008f0d410023c13e4008f04f50023c2abc008f0aa30023c0f14008f03f50023c170c008f0bcd0023c1d2c008f00010023c2ad4008f00110023c16e4008f032d0023c0cac008f032f0023c1144008f0c750023c164c008f04550023c114c008f0cff0023c18c4008f0abb0023c31ec008f00470024c1d3400930d170024c242c0093093d0024c08e4009309a90024c00a400930a630024c00d4009300b50024c2e9c009303090024c27440093030502d24011e078a004781fa8011e0b86004785e68011e0022004781f08011e00360047841f8011e14ca0047801c8011e00fe0047842a8011e1856004782ee8011e153204f2801dc170c0077032d001dc2f340077032b001dc0cbc00770451001dc31d400770005001dc282400770017001dc350400770001001dc164c007702d5001dc00540077044d001dc110c00770455001dc114c0077020d001dc32e4007707af001dc28340077073f001dc1cd400770631001dc31ec00770059001dc010c007704fd001dc13e4007704f5001dc2ad400770aa3001dc003c0077003b05574010e0b86004385e68010e065a004380028010e14120043800b8010e1a82004380008010e0b260043816a8010e002a004382f08010e08ae004382808010e0f0e004382828010e0a32004381808010e0f120043858a8010e051e0043825d8010e0ba2004382878010e0502004384448010e0b6a004386018010e12be0c5c801dc0f14007705c3001dc0004007704f9001dc2434007704f5001dc20fc0077001b001dc2ad400770039001dc00dc00770677001dc1acc00770855001dc1e14007705dd001dc1e24007704f3001dc202c1531) (ReplayFast.packedGroup 3 0x6f8286801be1392006f8035801be1a82006f866c801be143a006f85e6801be0002006f801f801be09ea006f855a801be0256006f800b801be1502006f8557801be1a26006f8228801be18ea006f8036801be002a006f8226801be0886006f8213801be1a2e006f84e3801be127a006f8114801be19fe006f863d801be001e006f8014801be0fd2006f801c801be006a006f805a801be0bae006f85d3801be05be006f8005801be13a2006f83a9801be05f2006f82188342200db006b0036c00ec00db00050036c0b5400db00150036c113400db04430036c0bfc00db090f0036c32dc00db04850036c2f0c00db05df0036c271c1a1d006b801d801ae000a006b816a801ae002e006b8226801ae0886))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50d0039c350400e7032d0039c001400e702d50039c272400e70cd90039c00fc00e704f50039c2ad400e70bcd0039c33fc00e7000f0039c114400e70c750039c31ec00e700170039c2a0400e70aaf0039c344c00e7006d0039c166c00e707e90039c198400e700390039c243c00e705d70039c002c16bd006f8196801be000a006f816a801be0076) (ReplayFast.packedGroup 0 0x39c000400e7006b0039c00ec00e7))))
def a17 : List (Nat × Nat) := [(29,0xfd06082a4126041), (33,0x63408003fc1dc0de05b0278138098048013c07c03b), (35,0xcba10007f83841820bc05c027012607102000f807601d), (36,0x15f823e09302780ec06e0300100074032011), (40,0x3fc1fa0f007703841820b804e024c08003e), (42,0x5e023008003c81d009204501c0080032014), (53,0xff07e8304152093), (54,0xfd06082a412603f), (55,0x7141fa0c105b82a412603c), (57,0xe283f41820b6054827812603b)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4530039c345c00e70bad0039c24f400e708970039c1cd400e706310039c31ec00e70bdd0039c277400e703e10039c344400e700f10074401be000a006f8036801be094a006f8000801be065a006f86a0801be0076006f82c9801be00ce006f84a8801be179a006f8195801be065e006f8228801be18ea006f800a801be0886006f822a801be08a6006f8212801be0846006f8321801be0c32006f8037801ce00e6007d832a801f60cae007d821d801f60866007d812b801f6089e007d817f801f600ee007d868b801f6175a007d849e801f61a32007d839a801f60c62007d83dc801f618f6007d8674801f60fb2007d85f7801f61372007d8690801f61a0e0b1a803bc0bbc00ef04a5003bc000400ef0951003bc2f3400ef0d41003bc115400ef0427003bc109400ef073f003bc1b3400ef00e9003bc117400ef00f5003bc05ec00ef06d1003bc1b2400ef09d5003bc166c00ef0c6b003bc328c00ef04fd003bc236400ef071703a5401ce000a00738252801ce000200738196801ce1a820073801d801ce0b2600738033801ce12a2007385e6801ce065600738197801ce002a00738221801ce08aa00738229801ce085e00738215801ce084e00738189801ce16d60073822f801ce0c0e0073822e801ce08d200738368801ce0d9200738604801ce13aa0073839f801ce1402007382cd801ce01d20073868c801ce02f6007380c8801ce0f72007384b5801ce025606828037c109400df0d410037c108c00df00010037c186400df04530037c01b400df04510037c190c00df032d0037c110c00df04570037c2ff400df044f0037c01bc00e702990039c2a3c00e702a70039c01cc00ef0257003bc271c00ef043b003bc1b340c1500738229801ce16d600738002801ce094a00738000801ce065a007386a0801ce0076007382c9801ce00ce007384a8801ce179a00738195801ce065e0073800a801ce08860073822a801ce085e00738215801ce05fe00738119801ce13da00738101801ce18120073839f801ce01d2007380a6801ce0322007380db801ce00a600738656801ce0fb200738140801ce061600738318801ce0b0a00738111801ce06320073849e801ce17de007383c4801ce0ba20073839d801ce109e05ee8037c108c00df04510037c0cb400df04250037c350400df00010037c186400df04430037c2ff400df044f0037c114c00df006d0037c190c00df04570037c195400df06570037c10ec00df02570037c0bfc00df006f0039c1b3400e7046d0039c004c00e7026b031a401be000a006f8036801be094a006f8000801be065a006f86a0801be0076006f82c9801be00ce006f84a8801be179a006f8195801be065e006f8228801be18ea006f8221801be08ae006f822a801be08a6006f868b801be175a006f82ae801be127a006f839a801be0c62006f8153801be18f6006f867e801be0fb2006f831a801be1a22006f818c801be00fe006f80a2801be17de006f853a801be196207368036c0cb400db0d410036c000400db003b0036c164c00db00670036c2f3400db032b0036c0cbc00db00050036c110c00db04250036c108c00db0d2b0036c0a7c00db08ed0036c01ac00db06190036c20f400db07b50036c195c00db046f0036c1b3400db043b0036c086c04ad006b8196801ae0916006b812e81e7a00cf00050033c110c00cf00010033c350400cf04230033c112400cf04310033c084400cf09ed0033c005c00cf0d2b0033c0b5c00cf029f0033c20f400cf0a890033c099411d9003b8196800ee0886003b8000800ee0896003b801d8019e175e0067816c8019e03f2006784808019e1932006781088019e051a09e2801dc112c0077032d001dc2f340077032b001dc0cbc00770015001dc001400770001001dc16c4007704a7001dc00b4007702eb001dc09340077024b001dc08e400770735001dc1efc00770017001dc10fc00770431001dc25440077004b001dc00ec1a55004b86a08012e138e004b839f8012e01d2004b80a68012e0322004b80db8012e00a60cac801dc0cb400770005001dc110c00770453001dc114400770a83001dc0a7c00770c41001dc09740077048b03cf4005e0496001781268005e05d6001780028005e0886001780008005e1a82001782128005e0846001784f68005e1a560017841e8005e053e0017830c8005e04ca0017813082a42002b0005000ac0bf4002b0015000bc3274002f03eb000bc019c002f09b1000bc0844002f0239000bc28340b610015822a8005608a200158229800560eb2001583bf80056092a0015801f8005609ea001585bf800561546001581fe80056105a001584ed8206a000b04430002c3504000b00170002c0014002b02d5000ac00ec002b006b000ac00540097032d0025c14340097006d0025c272400970cd90025c344c009703ef0025c24f4009700770025c345c0097022300254005600d60015801d80056000a0015800a801be0a16006f8372834da00db006b0036c00ec00db00050036c0b5400db00170036c000400db0d410036c0cb400db0bcd0036c143400db09c90036c336400db0d130036c00fc00db0a1d0036c13d400db0aaf0036c2ad400db0a810036c0f1400db012b0036c01bc00db004b0036c07d400db02950036c137c00db09df0036c2d7c00db0b670036c0b8400db02730036c002c00db05a50036c19ec00db03090036c00c40ce9004b81968012e000a004b816a8012e0076004b82868012e1392004b80358012e1a82004b866c8012e143a004b85e68012e0002004b801f8012e09ea004b855a8012e0256004b800b8012e1a26004b800a8012e0096006d8228801b618ea006d8036801ce08860073867f801ce18f600738007801ce00e6007d803b801f600f2007d801a801f600fe007d80d6801f600f6007d81ca801f6071a007d80b481fb200f70093003dc30ac13a100798000801e6156a007985e6801e6001e007986a0801e6150200798557801e6192a0079827e826a200ef003b003bc001400ef02d5003bc243c1785) (ReplayFast.packedGroup 4 0xa700010029c0cb400a70d410029c00ec00a705930029c019c00a709510029c2f3400a7032b0029c0cbc00a700150029c001400a704430029c01b400a704a50029c01bc00a7048b0029c014c00e702a10039c1e7c00e703050039c0a1400e709710039c098400e70c870039c24bc00e70d330039c10ec00e706570039c1cd400e703e30039c0bbc00e707bf0039c33f400e70a1f0039c03a400e700f10039c03d400e70d110039c1a9400e70c6d0039c0c641485005380028014e08a20053822a8014e0076005380378014e09160053831d8014e00da005382528014e0002005381968014e1a82005382c98014e00ce005384a88014e002a005380398014e0e7e0053803e8014e01d20053803b8014e029a005380c88014e036e0053812f8014e04c600538029802060c5a0cac803ec178400fb0507003ec140c00fb04ff003ec0bfc00fb098504d8401de1a8200778036801de00de00778039801de0e7e00778002801de08a20077822a801de007600778245801de0c7600778252801de000200778196801de0b2600778033801de12a20077800a801de08860077803b801f601d2007d832b801f6029a007d80c8801f6036e007d8132801f604c2007d8029801f60c5a0cac8039c001400e704510039c115400e7003b0039c122c00e7063b0039c129400e700010039c0cb400e70d410039c164c00e700670039c254400e70bcd0039c0cac00e7032f0039c31d400e700150039c110c00e7))
def a18 : List (Nat × Nat) := [(2,0x7e8304152093), (10,0x1fc0c105702a412603d), (11,0xc506082f015c0a90520284126041), (29,0xe283f81820ae0548274126041), (37,0x1c507f03e01c00c105f024c10004101f00f0060020), (41,0x38a10007f03041600ae0548280126041), (51,0x62830415c0ad054824c082020), (53,0xe284001fc0fc07883a01b20ce06482c015c0ac), (60,0x174038a11e06082fc13809302f00f803e01d), (61,0x5d0097044017009c04c024c0e205001f00bc02200e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50d001dc2f34007705e1001dc141c00770503001dc13fc00770495001dc115400770453001dc114400770739001dc1d2c00770395001dc206c007704fd001dc33ec00770421001dc1f9400770501001dc275c00770a55001dc1d3c00770505001dc345400770525001dc07d400770a7f001dc248c0077022903ab4000e002e0003801f8000e09ea000385bf8000e1546000380008000e156a000382868000e179a000381968000e000a000382218000e092a000382138000e084600038001800ee05f2003b8663800ee143a003b85b3800ee1a3e003b8224800ee0862003b839c800ee0e96003b81ca800ee1036003b8264800ee09fa003b80e0800ee0062003b82cd800ee10c6003b8684800ee154a003b816f800ee0ad2003b801e800ee1112003b8136800ee05b2003b80fa800ee052a065e8018c1404006305050018c2f34006309d70018c1784006309970018c000400630ab50018c350400630a810018c24f4006309b10018c088c006302ff0018c3184006301ad04a24000e002e0003801f8000e09ea000385bf8000e1546000380008000e156a000382868000e08a20003863a8000e179a000381968000e000a000382218000e1a8200038001800c6127a003184d8800c6088e00318111800c605fe00318264800c619fe003185ab800c618f60031867e800c600f20031850e800c6006a0031803f800c602560031803d800c606ee09d08001c005c0007003f0001c13d400070b7f0001c2a8c000700010001c2ad4000704270001c166c000700030018c0b7c0063000b0018c1d4c006304490018c10c40063021106844000e1a820003800b8000e007e0003827a8000e155e000385bf8000e1546000381e28000e00020003855a8000e1502000382868000e179a000381968000e002a0003801d8000e00a6000385528000e03da000380398000e1a3a0003823d8000e025200038001800c616ea00318339800c6096200318018801be16ae006f833a801be007a006f8184801ba00e700170039c00fc00e704f50039c2dfc00e7050d0039c2f3400e7032d0039c001400e704550039c114400e704ad0039c122c00e70b570039c18ec00e7003d0037c0b6400df02950037c197c00df027304ef4014e05fe005385518014e1a82005385578014e08a20053863a8014e179a0053863d8014e0bae0053801c801e200770d41001dc005c0077003f001dc13d400770aaf001dc2dfc00770aa3001dc0f1400770001001dc2ad400770a81001dc2f3400770015001dc014c0077043d001dc01b400770cff001dc00a40077003b0037c28bc00df0d210037c347400df02d9000e401b61a82006d800b801b6007e006d827a801b6155e006d85bf801b61546006d81e2801b60002006d855a801b61502006d8286801b6065a006d800a801b6000a006d8491801b6047e006d80fa801b61392006d8643801b61a2a006d8690801b60b16006d835f801b612560cbe8029c350400a700170029c00fc00a704f50029c2abc00a70b7f0029c2a8c00a703c50029c000400a70ab50029c2a0400a7050d0029c2f3400a7032d0029c005400a704430029c132400a70b570029c287400a7012b0029c00ec00a70aa50029c1f6c007b0001001ec005c007b003f001ec13d4007b0ab5001ec2f34007b0a1d001ec04ac007b0d41001ec2abc007b0b7f001ec2a8c007b03c5001ec2a04007b050d001ec0cb4007b0015001ec0014007b0c87001ec3454007b0b55001ec1afc007b092b065f400ee19fa003b801481ffa002f0bcd000bc0cb4002f032b000bc0054002f0005000bc110c002f0001000bc3504002f0457000bc114c002f0425000bc108c002f0451000bc0cbc002f003b000bc164c002f0067000bc2544002f003d000bc0904002f024d000bc092c002f0239000bc005c00a704c90029c264c00a7043f0029c014c00db006d0037c2a0c00df029f0037c193c00df006b0037c186400df044f0037c190400df06570037c0a0400df046f0037c187400df06210037c11c4151d006d85c0801b61a82006d8000801b60b26006d8212801b6084e006d8196801b6179a006d8195801b6065e006d8331801b608a2006d863a801b60856006d8216801b6094a006d84e3801b60096006d839f801b60cca006d8074801b60e6a006d8078801b618f6006d867e801b60fd2006d81a3801b6107e035e8029c2e0400a70d410029c000400a705930029c109400a704270029c0cb400a70bcd0029c0cac00a7032f0029c198c00a704510029c31d400a704550029c114c00a707590029c1dfc00a704570029c10ac00a7042d0029c34ac00a708870029c271c00a7004b0029c1cfc00a706650029c03a400a707350029c03c400a70c7b0029c33f400a70bdd0029c1fa400a7083f01af400f60002003d8196800f61a82003d801d800f60b26003d8033800f612a2003d8212800f6084e003d85e6800f60656003d8197800f60cc6003d8228800f618ea003d800a800f6000a003d822a800f608a6003d83ac800f60efe003d822b800f60856003d8216800f6007a00538029801b6047a006d810b801b6046e006d84c9801b61a56006d8443801b60c1e006d82cd801b61702006d84e3801b60096006d839a801b61a32006d839f801b6061a006d863d801b619fa006d85ee801b619d2006d8074801b617be006d8037801b601d6006d8095801b60916006d83b982ca2007b0001001ec0cb4007b0d41001ec00ec007b0593001ec019c007b0951001ec1094007b0427001ec2f34007b032b001ec0cbc007b0663001ec1144007b0c75001ec0054007b0005001ec10ac007b042d001ec0ca4007b023b001ec090c007b09b1001ec183c007b059b001ec2e04007b0735001ec31ec007b0cfd001ec01b4007b0d2b001ec00f400e70d190039c2f7400e70ce90039c271c00e703e10039c01bc00e70bdf0039c03a400e7048b0039c04ac00e700eb0039c1dcc1651006f8000801be15fe006f8580801be0256006f8014829ea00db023b0036c0ca400db02d70036c0b6c0095) (ReplayFast.packedGroup 3 0x6f801c801be1a1e06888031c005c00c700030031c2d6400c700010031c00fc00c704f50031c2ad400c70b7f0031c350400c70a810031c2a8c00c70bcd0031c0cb400c700150031c001400c704430031c132400c709ed0031c0bb400c704310031c2d7c00c7003d0031c1ce400c7074b0031c0e5400c7003b0031c13f400c70cfb0031c33fc00c705010031c275c00c700d70031c077c0a09003d8005800f6179a003d822a800f608a2003d8229800f60eb2003d83bf800f613b6003d8008800f600c6003d8044800f60e76003d8416800f610f2003d8524800f60ba2003d83c481e1200770d41001dc00fc007704f5001dc2abc00770b7f001dc2a8c007703c5001dc000400770ab5001dc2a040077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb0008c00a40023006d0008c00ec002302290008c08c4002309db0008c0044007b0089001ec00f400a709c90029c0dfc00a7039f0029c0ef400a70a1d0029c04ac004900298000800a6156a002986a0800a6150200298551800a6155e00298228800a618ea002985e6800a619fe0029863d800a619fa002980148014e00a6006f82eb801be138e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xab50008c2dfc00230d410008c2a0400230aa30008c2abc0023050d0008c2f340023032d0008c0cac002300150008c0014002304430008c018c002304490008c2d7c0023) (ReplayFast.packedGroup 0 0x2300170008c000c00230b590008c00040023003f0008c13d40023))))))
def a19 : List (Nat × Nat) := [(1,0x7141fc0f906082b8152093), (8,0x7141fc0c105702a412603b), (11,0x7141fc0c105702a4126041), (24,0xcba5d00e283f81f80e4060827012608003f81f40a803a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcd000bc0cb4002f032b000bc110c002f0001000bc3504002f0457000bc1094002f0423000bc2824002f0017000dc10ec00370449000dc08cc00370243000dc1ef400370037000dc1cd400370c7b000dc006c0073095f001cc00d400730a9b001cc12b40073061905fe400de08ae00378215800de085a0037823f800de0cca00378185800de0036003784af800de006a0037854d800de04160037822f81822006b0457001ac108c006b0451001ac004c006b0595001ac0a04006b028502274006e0386001b805e8006e0332001b81f88006e08aa001b82288006e08a6001b83ac8006e08ae001b82118006e01d2001b83618006e0346001b818c8006e02d2001b80b78006e02da001b84308006e0afa001b82df8006e0b6e001b83aa8006e05020012800bc070c002f0005000bc000c002f020d000bc002c002f0075000bc24f4002f00bd000bc003c002f0199000bc0fc4002f0bcd000bc0cb4002f0443000bc0004002f0d41000bc10ac002f042d000bc005c00370735000dc2c0c003707af000dc11fc003707bd000dc2a34003702db000dc0c2c003709ed000dc32e400370431000dc257c003700e9000dc1b0c0037016906354005e0386001780028005e0006001781068005e00160017803a8005e127a0017805e8005e001e001780088005e0332001781f88005e08a20017863a8005e179a001781968005e0886001780008005e1a820017863d8005e002a0017811d8005e05b20017816d8005e0f7a001784f68005e1972001782188005e12be001780748005e0d86001780b4831aa002b00bd000ac0cb4002b0bcd000ac0cac002b032f000ac0004002b0d41000ac095c002b0a15000ac089c002b073f000ac2f7c002b00e9000ac03c4002b0c27000ac1da4002b0347000ac006c06bd0011800280046000600118106800460016001181968004608860011800080046085e00118214800460896001184808004616e6001182d88004614f20011857e80046196a001183d780046175e0011856e82312001f00050007c000c001f020d0007c002c001f00750007c24f4001f01990007c0fc4001f0bcd0007c0cb4001f032b0007c110c001f00010007c3504001f04550007c1144001f04530007c1d64001f04570007c0044001f032f0007c02f4001f01c30007c0904001f02390007c1324001f07bd0007c0054001f04f50007c2abc001f0ab50007c005c001f0aa30007c07c4001f01f90007c1cd4001f0c870007c3484001f000f001ac00a4006b083f001ac03c4006b0145001ac067c006b01ad001ac1f34006b0b47001ac2184006b0acb001ac1d9c006b0527001ac143c0a9900298393800a6009a039a800bc0054002f04f5000bc0044002f0239000bc0934002f0241000bc0014002f0003000bc0834002f000b000bc0cb4002f0bcd000bc0cac002f032f000bc110c002f0001000bc1154002f0453000bc10ac002f042d000bc005c00530aa50014c1ebc005305670014c18dc005302e10014c00a4006b0727001ac0134073500298215800a6085a0029800a800a609ea0029800b800a6154a00298008800a6047200298002800a6000600298106800a6001600298196800a6179a00298195800a6065e00298229800a608aa00298221800a6049a00298120800a60f5e002982b3800a60c6e00298170800a6000200298690800a61a8200298557800a6078a0029855a800a609920029803a800a6127a0029805e800a60332002981f8800a6079600298014800d60356003580d3800d6036a003580dd800d610720035852c800d6016200358381800d60ea600358179800d6074e00358218800d6183a003581378158a00530c870014c070c005300bd0014c114400530c750014c2f34005304570014c1154005304530014c1bf4005307670014c1fe4005301850014c060c0053050f0014c148c00530029001ac1d6c006b0779001ac2734006b0cc1028d400a60e6e002986608318a002f0d41000bc0054002f04f5000bc2abc002f0443000bc0014002f0003000bc0834002f000b000bc0cb4002f0011000bc0904002f04c9000bc070c002f0075000bc24f4002f00bd000bc0664002f0451000bc31d4002f0bcd000bc31ec002f06bb000bc3354002f090d000bc31cc09f90015822180056000a0015800180056041a0015800580056065a0015800880056048200158264800560472001580e18005600ea0015849e80056017a001585e6800561a820015827c80056133e0015827e800560a02001584eb8005618e60015828280056035a001580dd8005619120015839b8005603f2001580fa80056192207348008c0014002300030008c08340023000b0008c01d40023093d0008c114400230c750008c2f340023032d0008c110c002300010008c3504002305e10008c143400230cc90008c3364002302e90008c31ec002300d30008c2724002303290008c07f40023023f0008c3484002306170008c132400230b7f0008c13d4002304f90008c13f4002305010008c265c002308fb0008c31cc002305050008c1cac00230907039b4002e1a82000b860a8002e05d6000b83d38002e0f320c548001c000400070d410001c000c0017071f0005c17940017003f0005c13d400170aaf0005c2ad400170a8102f84000e002a000380028000e0886000380008000e1a820003824a8000e08a2000381958000e065a000385e68000e18ea0003800b8000e007e0003827a8000e155e0003855a8000e16fe000385518000e1502000381e28000e0006000b85ac8002e0022000b849e8002e1362000b82238002e0446000b817f8002e0992000b84f68002e19fe000b82188002e18f6000b85af8002e00f2000b8005800a600720029801b800a6006a002980d6800a610aa0029833a800a60e8200298201800a6081a00298014800ee0e96003b81ca800ee1036003b827e800ee19f60c728014c0f1400530bcd0014c0cac005302e50014c276c005300890014c33840053073b0014c0ecc005307710014c20d4005306b10014c04b40f01) (ReplayFast.packedGroup 3 0x378679800de17be00378613800de0bd20037867b800de01560037805a800de028a003780d6800de19ba039a800dc001400370003000dc08340037000b000dc005c00370c87000dc003c00370011000dc01d40037093d000dc066400370bcd000dc0cb400370443000dc000400370d41000dc332400370cd9000dc034c003709c9000dc331c00370329000dc32e400370cf3000dc2f7c00370c27000dc17a400370cf7000dc02ac003700b5000dc0514003701ad000dc33740735001780028005e0006001781068005e0016001781968005e1a820017800b8006e0a1a001b866c8006e05b609c8800bc003c002f0005000bc000c002f020d000bc002c002f0075000bc24f4002f0451000bc31d4002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23b001cc090c007304c9001cc0b5c007308c5001cc2b8c0073095f001cc1bac007308b9001cc11c415c100378002800de000600378106800de00160037800d800de0a1a0037800b800de001e00378000800de125e0037839a800de03860037803a800de127a0037805e800de190e00378008800de0332003785e6800de0886003786a0800de1972) (ReplayFast.packedGroup 0 0x1cc001400730003001cc08340073000b001cc0cb400730443001cc00040073))))
def a20 : List (Nat × Nat) := [(1,0xfe06082b8152093), (5,0x3880fe07e0304160093), (7,0x7f03041520a104981fc0fa020), (8,0x3f81820a90500274126020), (10,0x38a10006082f01700b0057828013809304001fc0bc04101e00ec04001f), (11,0x7f03841820a904981fc0fa020), (13,0x7f033c1820a904981fc0fa020), (20,0x38a0e006702f815e0a9049824006c00e), (26,0x8003c41dc0e106282c0152093), (27,0x7f03e01820a904981fc0fa020), (28,0x10107f03e41820a90498238082020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x443001cc2e9400730509001cc0cb4007304c9001cc2a740073020d001cc108c00730451001cc004c00730005001cc327400730001001cc34840073000f001cc2f3400730d41001cc178400730507001cc140c007304ff001cc13ec007304f7001cc0cc400730ab5001cc0d0c0073033b001cc20a4007305a1001cc13d4007301d5001cc13e4007304fd001cc1404007308fb001cc141400730939001cc330c00730b89001cc289400730bf5001cc1be4068100378001800de174a00378284800de065a003785e6800de065600378197800de005a00378000800de1a4200378007800de000a003786a0800de0bc200378283800de0a060037827f800de09f60037827b800de13d60037801d800de006e00398198800e606860039819d800e6068200398414800e6067a0039819a800e602620039809d800e602c6003983f9800e6034a0914801bc0004006f095f001bc0014006f000f001bc00ec006f09eb001bc000c006f0ba5001bc1424006f032d001bc2f34006f032b001bc0cbc006f002d001bc110c006f04c9001bc08bc006f0d21001bc3504006f001b001bc2e54006f0b2f001bc13f4006f013f001bc13e4006f0b49001bc121c006f06a3001bc13d4006f0b45001bc2d040769001b85e68006e092a001b81b28006e0762001b839b8006e1042001b81d58006e075e001b81c48006e078a001b85938006e148a0784800bc0014002f0003000bc2e94002f0509000bc0cb4002f0bcd000bc0cac002f032f000bc00b4002f0c9d000bc08bc002f0001000bc3484002f000f000bc3504002f073f000bc110c002f042b000bc10b4002f0329000bc0934002f02cd000bc0b2c002f047f000bc183c002f09ed000bc0c2c002f02c3000bc0b84002f0431000bc2674002f0029000bc257c002f00b9000bc03a4002f00eb000bc0044002f0b2f000bc2cdc002f037904e840046001e0011800280046193a001186a0800460006001185d2800460e7e00118074800460346001180a68004601de00118000800460a1200118690800460bc200118283800460a060011827f8004609f60011827b800460662001181a1800460676001181a08004610520011819e8004616120a368007c000c001f0ba50007c1424001f032d0007c2f34001f032b0007c0cbc001f00010007c3504001f05e10007c141c001f05030007c13fc001f04fb0007c13dc001f05930007c30f4001f044b0007c126c0059000380028000e0886000380008000e1a82000382f08000e0a0e000382818000e09fe0003827d8000e09ee000380018003e041a000f80058003e001e00118175800460022001782868005e0b260017861e8005e0896001784808005e005a001785b981eba0023000f0008c0bac002300050008c000c0023020d0008c002c0023032d0008c000400230d410008c332400230cd90008c2724002309210008c0b6c002305c50008c178c0675000f80028003e0006000f81068003e0016000f803a8003e127a000f86a08003e092a000f80078004615520011839d800460ba2001183c4800460a0a001182808004609fa001184868004600220017800b8006e0a1a001b86648006e019a0cd08008c0014002300030008c08340023000b0008c003c0023073b0008c1744002307890008c268c002304570008c004400370a9b000dc0cb4003702db001a4005e000a001780018005e041a001780058005e065a001785e68005e0656001781978005e00220017818d8005e001e0017839d8005e0ba2001783c48005e1196001780008005e068a001781bf8005e0a0a001782808005e09fa0017827c8005e09ea0017854c8005e09e6001785118005e121a0017851e8005e1a820017824a8005e15520017803a8005e127a0017822a8005e08a2001782298005e0eb2001786438005e0a4e001782538005e168e001780a28005e198a001786a68005e15460017839a8005e0896002c8008c0014002300030008c08340023000b0008c003c0023073b0008c1744002307890008c232c002300010008c0d1400230bcd0008c0dfc002305050008c1404002304fd0008c13e4002304f50008c2a64002304f30008c288c00230d410008c125400230aa90008c2434002303dd0008c169c00230a3d0008c01d40023093d0008c1154002304510008c114c002307590008c1dfc0023082d0008c0fc4002304570008c33640023082b0008c1434002307c30008c028400230bc50008c03a4002308b70008c03ac0023014d0008c0644002301b70008c24dc195d000f80028003e0006000f81068003e0016000f803a8003e127a000f85e68003e0002000f86a08003e08aa000f82288003e08a6000f83ac8003e0efe000f822b8003e001e001181be800460686001182f78004606b2001182e8800460f12001182828004611960011851e800460a020011827e8004609f2001184868004609ea001182d380046019e001181ee80046153200118279800461446001180088005e19b20017840c8005e0a1a001783e18005e0142001781f58005e01d20017845b8005e01d6001780a68005e0322001780db8005e126e0cae8008c0014002300030008c08340023000b0008c01d40023093d0008c17bc002305d10008c1e24002305050008c1404002304fd0008c2434002300cf0008c13e4002304f50008c2f34002304550008c1144002304530008c1d640023075b0008c1dd4002300010008c0d0c00230a3d0008c13140023032d0008c115c0023031b0008c2044002304cb0008c2a6c002309c90008c00d400230c870008c0ec4002304a70008c2d1c002301bb06764003e000a000f80018003e041a000f80058003e00ea000f849e8003e065a000f82218003e0002000f86a08003e084e000f82128003e0846000f81f88003e001e001180088005e002e001b86438006e003600378286800de125e003780e1800de0e6a00378254800de006e0039801c800f6002a003d821d800f6087a003d8224800f60076003d841e800f61506003d81328186200770001001dc257c1189) (ReplayFast.packedGroup 3 0x398016800e6045e00398000800e61a4200398007800e6000a003986a0800e6092a00398211800e608a20039801b800e6063600398009800e600720063801e8018e0946006380298018e06ca006381d88018e0e6e006384108018e075e006381c48018e078a006385228018e0132006383c28018e02660b1c8029c000c00a7022f0029c003c00a70ba50029c142400a7032d0029c2f3400a7032b0029c0cbc00a700050029c2e5400a704fd0029c13e400a704f50029c1d4c00a700990029c2cbc00a7013f0029c2d24168d003d8001800f6174a003d8284800f6065a003d8221800f608ae003d8211800f608a2003d8694800f6089e003d84b8800f604ba003d821f82a0a00730457001cc000c0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17854e8005e002e0039812b800e60072006382188018e13da0063801e8018e118a006385718018e15be0744801ec000c007b0ba5001ec1424007b032d001ec115c007b0423001ec1144007b003d0009400e6002e00398001800e60886003985d2800e60a1200398196800e609920039822b800e6153a00398106800e6179a00398195800e6065e) (ReplayFast.packedGroup 1 0x1780018005e174a001782848005e065a001785e68005e0656001781978005e005a001782218005e0992001781178005e001e001780028005e00020017822b8005e041a))))
def a21 : List (Nat × Nat) := [(1,0x7f0304152093), (7,0xc1054824c082021), (8,0xf807803801820a904e024c10005e02080f8060010), (11,0x7003041780af054827c126041), (13,0x7141f80f8078038019c0ac04e02601260800300104040011), (27,0xf007003041780ac054827c126041), (29,0x7e03e41e00c1056024c082020), (30,0x10007c83c41dc0e406082c0152093), (41,0xf807203041580a904f824c1000700308140082011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x73f000dc0cb400370bcd000dc0cac0037032f000dc00140037001b0016c005c165d00298001800a6174a00298284800a6065a00298002800a6088600298224800a6086209ec800dc000c00370ba5000dc142400370bcd000dc004400370b9f000dc000400370d21000dc003c00370005000dc3504003705e1000dc141c00370503000dc13fc003704fb000dc13dc00370331000dc0d0c003705a1000dc209c00370341000dc0fdc003700c1000dc04c41599001782848005e01d60017809f8005e19620017827e8005e09f20017855e8005e0ea6001781f9803a2002300010008c000c00230ba50008c142400230d210008c003c00230d410008c1cfc0023032d0008c2f340023032b0008c0cbc002300050008c10ac0023042d0008c08bc002300170008c0bf4002304490008c111c0023044b0008c09040023093d0008c11fc0023060f0008c0c2c0023071d0008c0b84002300290008c02e40023002d0008c27ac0023003b0008c257c00230011000dc006c006f00e9001bc03ac165d002d8000800b6002e002d8120800b60006002d8216800b6045e002d8215800b608fe002d838e800b60616002d811e800b60486002d8224800b60876002d85d2800b60a12002d8690800b6065a002d8002800b60886002d86a0800b608ae002d8212800b60846002d8228800b60636002d8158800b60b2a002d8009800b6007a002d84b8800b60946002d830c800b60caa002d8189800b6005a003784b3800de006e0053819d8014e01320388801bc003c006f0d41001bc000c006f0ba5001bc1cfc006f0005001bc0004006f0053001bc2e64006f0343001bc10840ff9002d8002800b6002e002d8121800b60006002d85d2800b60a12002d8196800b6047a002d8000800b60482002d8216800b6045e002d8215800b608fe002d838e800b60562002d82ca800b6007a002d8251800b60876002d8221800b608ae002d8211800b608a2002d8009800b612e2002d818d800b6088e002d849e800b6179a002d8195800b6065e002d8307800b605c2002d8014800b60172002d8185800b60896002d8224800b605fa002d8690800b6001e002d86a0800b60e7e002d82f0800b60a0e002d8281800b609fe002d827d800b609ee002d8074800b6029a002d8016800de00a600378243800de06860037809d820a2005b04a30016c1254005b03650016c0ec4005b08210016c0ebc005b0a3501d14005e0006001781178005e001e001786a08005e174a0017839f8005e0a12001781968005e179a001781958005e065e001780028005e0886001780008005e08ae001782298005e0846001782288005e0992001780168005e193a0017800b800de00ce003784a8800de1a4a0037801b8018e0b36006384c48018e042e0063825e8018e059a006380098018e007a006382518018e01d2006380a68018e0072006383658018e0c92006381918018e187e0063827e8018e0a02006386588018e0e6e0504801cc0a6400730635001cc09ac0999) (ReplayFast.packedGroup 3 0xba50016c1424005b032d0016c2f34005b032b0016c0cbc005b00110016c1514005b00010016c109c005b04250016c12a4005b000f0016c0014005b04570016c00b4006f0d2b001bc0b2c006f08c5001bc08b4006f096d055b400b60002002d8014800b612be002d8014800b6000a002d84f5800b60022002d8007800b60006002d85d2800b60a12002d85e6800b608aa002d8228800b608a6002d83ac800b6092a002d822b800b60036002d81d8800b60a4e002d839b800b6075a002d81cd800b60756002d81c4800b61562002d83ad800b60a1e002d80b1800b60fc6002d82ab800b602f60a3a800dc00a400370011000dc000400370003000dc2e9400370509000dc34840037000f000dc35040037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b810b800ee097a003c801bc00b4006f0453001bc1154006f0003001bc2e94006f0509001bc0cb4006f0bcd001bc0cac006f032f001bc0044006f0545001bc0004006f0427001bc1094006f04a9001bc003c006f0457001bc2584006f0037001dc019c12a100378166800de042e00378158800de0b2a0ab68016c114c005b04550016c000c005b) (ReplayFast.packedGroup 0 0xee059a))))
def a22 : List (Nat × Nat) := [(8,0x1c00c1054827c126041), (11,0x8883e016c0ac04f024c10006102080e0060020), (13,0xf807003041520930400184082030), (20,0xf806082b4152093), (22,0x1e00e006082a4126041), (27,0x1c00c1054824c082031), (28,0x2000fc07883b81ce0d106282c01580a9), (29,0x3fc1f20f10720304152093)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1711 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1711 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1711 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1711 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1711 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1711 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1711 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1711 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1711 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1711 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1711 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1711 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1711 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1711 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1711 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1711 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1711 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1711 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1711 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1711 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1711 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1711 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1711 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1711 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1711 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1711 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1711 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1711 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1711 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1711 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1711 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1711 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1711 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1711 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1711 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1711 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1711 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1711 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1711 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1711 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1711 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1711 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1711 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1711 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1711 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1711 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1711 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1711 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1711 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1711 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1711 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1711 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1711 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1711 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1711 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1711 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1711 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1711 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1711 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1711 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1711 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1711 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1711 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1711 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1711 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1711 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1711 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1711 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1711 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1711 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1711 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1711 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1711 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1711 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1711 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1711 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1711 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1711 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1711 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1711 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1711 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1711 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1711 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1711 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1711 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1711 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1711 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1711 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1711 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1711 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1711 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1711 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1711 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1711 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1711 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1711 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1711 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1711 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1711 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1711 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1711 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1711 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1711 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1711 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1711 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1711 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1711 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1711 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1711 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1711 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1711 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1711 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1711 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1711 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1711 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1711 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1711 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1711 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1711 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1711 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1711 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1711 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1711 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1711 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1711 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1711 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1711 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1711 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1711 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1711 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1711 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1711 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1711 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1711 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1711 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1711 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1711 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1711 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1711 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1711 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1711 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1711 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1711 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1711 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1711 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1711 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1711 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1711 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 60, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1711 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9532) : outRef i%2≠0 → outRef i/2<1711 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he111_130 : i<8320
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
        · by_cases he120_125 : i<8000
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
      · by_cases he130_139 : i<8896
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
        · by_cases he139_144 : i<9216
          · by_cases he139_141 : i<9024
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
          · by_cases he144_146 : i<9344
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9532 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9532 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9532 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9532 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9532 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9532 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9532 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9532 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9532 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9532 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9532 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9532 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9532 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9532 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9532 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9532 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9532 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9532 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9532 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9532 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9532 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9532 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9532 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9532 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9532 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9532 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 47, newAt (1664+i.val)<9532 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1711) : newAt i<9532 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
