import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x89004150d9150f095947e52ad4a25286222885e20887ba1e187321b1437cc5630a4cb332d0cb54494cba44a4be342992034b889b81eacde73bc460b3f98ed1422c61f3b70fcb88502c23cec2bf380c5e625705942b705b624509132f2492f0ac82af05e47dc05d44370a5415a0a0c248 else 0x4be93055a013095a097298a2e281896a243874566d4845219596921b59717118a02266890a22688315de3fed55e3fe90065570f073c18f1053f4f0d53e970b89a6265890621b882e1f287921cf86d4cdf8700af72c0caf65550b025540b01553c983264098253cc981262d65353c063f) else (if page < 3 then 0x72919d0673dc9f6735c9d72719cc716196a6ef1bf46389bf563818df6fb58de6375bea637195e69019556551a4368f1a4568fda3d66ad9a966a1960656d962657595c63058c062f98bd62f142f50d94398a4228f8a3628389b624588ee23388a621f87da1d34e8628e8a3228289121e7 else (if page < 4 then 0x7475d237ad92b54b092ba4ad9e626f711cd47091bc6fe9bff6d59b6a783db4f6dd1b5179e1b637749e59773de84796d9e16781e5c677d9de795d9dd79519dc65c99747751dc763e18f777558f663d5dcd63d1dc963cddc86c15b176be1b24711dafd731db0f6fc1bf26fbdca3726d9d3 else 0x854e1547a5de967a8a0af82b9e9f82b615a8555e3d78f207a78ede4381e60788471cee73e20a373b1c7f7226072721dc7d81bdc8683d606e6e51b8e6e45aa057e55f257d95f5697da5e697203480cd9e967a2083679607e81f597c65ee03165e602980a18fe63f604e63ea0458111d1c))) else (if page < 7 then (if page < 6 then 0x13304ca12a04a412844a0123848c122447811dc47511c202451c179f5e4978f5df17775d857345ca971e5c496da5a4168359c955f54654ff4e9535349ad15c4028f523c44e1d339cc042c109e91ffc78d19403680b3c25c063e13084c613585adf987e9610a842610d7cddf3f83edf09 else 0x496517045b516c36f07760ad900e3da8f583d54e5138fce3e389ce263888b4f2d08b412cc4b302cbcb1e2c74b1c2c68a4028c8a31288ca222884a14284ca1228449f227c49f027b49ec221487521d08662194852214485020c082f20b882d20ac80e203480c202c80a20184e9136c4cd) else (if page < 8 then 0x7a35f83737de8871c5e317c91c6978a9bcf6f15bc976b1f726f21dab7db1f136f1ddaa7c41f0e7c31da26ef99e267519d166c59af66b18f963858d363118c262fd8c55dd17255c349e854549e659f07fc59516554d1caef00052d2497897b3bd91e41e2cdcc4d44786371d2681e14dc6 else (if page < 9 then 0x3f10ead2a8d6ee58d9722014978a7fc95a15e8d79c8b0e2c18aea2b98ade2b600dda9062d1b60752db4679c1a9130fcc20317a066326c86049394e585d9e638229e667995ddc777e0557779ddd814e14b8531cb5821dcb472ce0858441c047002052700e0fa700a0f681420f483ddce6 else 0x5ea608e6891a206879d905f25e6f79b599984641fb6d25d9648adba36e604fc3fcd1398255fac4da93184950eeb5eb1e9b3c3e2c760e4aa523b08246585dc06a61a8f00c97ba79f6173683cc5567bdb1a4369dcc4cc971401fd5d501f5ef6789cc4e2ef9cc0667d99283c80174755079)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x7a29fa47e9df567e75e92647df9f6e99ea47401be575aa0cb076dacf6815ff47fd9ff57fddad0701593b770d9a17935de168d5f6b7d8df5f7d856847255fba7efdc1170419195985cba72eda756409a8e8331ef2652d90d6405d647bddf606475a7a69cda8262d992d7611df177bddf0 else 0x82959c5670d93663a81e204cc12e04d9e1073658a27c798ad62b9995664610e7dedc9866398a66f9d8a46028c6330e0ef92b5473142b474865318b70bec220493d6964cf4a710fc0c9957ec32108182030ca524b494c33f4dd53770ed03c857f911444543fd06f81d80751a6569bd914) else (if page < 13 then 0x68dde158b3d36430a11c0736de7c586c3d4680c1a30f252fd759d9036bc96242b4d5c2406c8eb3f14eae475907a4b254df5510fc63abd678587c82338d9f88423d3367ea82ff0b220936391e5146d91d04904dfd37f07d51f50dfe2730f34272cf312720c8e7a65d6963c99a57711f90 else (if page < 14 then 0x1364eca01950ec43743fb1f0007025f421a6e696340f012010c10f183bf43b2486850e5fc52c1701cc1725359107e3975b44e90ff7d51aea2c1d6e2771a2c835fc7125c1d337762d8d715556ce4d800907ae9dbf74a4e3b24411c524499c701a155b01d82f47bb4716023406a793037c else 0x5cc98f5dd59fb70500536e803aa15e0ad2086d4750cc1a6e4744f214e3138d76190f122816e70b7111659803890c9c94b0b781c432183936a042fc3229362321db14684d33b15c52ea48552401d099da74994295961931708c49c708083e20fca002094b2c70e9c5e3dd4e5d82a40b6))) else (if page < 18 then (if page < 16 then 0x2eddf352a9a151195ddc2784a0c43430d0d2c28b097b357b484e5b2a5db432468d9c1d6ea9aed4518c0b7371c961cdcc6b6420ed52621a6864a8741682031b6c0d249676c918440d88e44b61474ade0ed4e5cc844e6932032093934931d97661dd8364f8c544c9d42b43b4ee25bfd1d8 else (if page < 17 then 0x373877f334c8427048ccf4d69bb06a015fc30f964d6d1d458361135b6f754595d71ef453f0c9a0804a3f18e944472691ba78218134414bcc30b60f32515a0246f9b6c59240b201a464e01b16208160cd0579982d2fa88200f4123b6bb19677a79b6f6dc05567a00b0827fc8ed2205d95 else 0x80999aa68ad4795f5a05948c59a466d1c4e507d43d69c5e001430c3533344e8317cc4143d50ea51953291fc9dbe509535d48d935460695b844a008201e91183c012444d5535e754c4a28188c574cb98193b90b054afc4f862bcad760883f32be536543783f860e183448c1e4e5c0c97a)) else (if page < 19 then 0x7565e76746981b757d89a65398985f8182960517ee82dda66600189b67b97ec5f7c67f11658b15fc1d3783657ae7bc11fa51040a850dcf0111b9e0647e408313ed8c83fa8e213c9d9480458fdd43b92ab52252b031649115b34c4d313cc3b66d8c917170c4a3ba49513149467649590b else (if page < 20 then 0x48cc4f918f46233e011b9709544930c50d845ecc234e250e582617a43fc1c54129c4fa02385dc467463b17a9440477deee709d7b16c557cb5ffc0805eed8045f959f6836c4b8600d8074b1194f6cf989760097e66a752ad6061d585f398016059828609ce4e607a09f6e848643d99c88 else 0x22d45121ade4d5cf2251284a64d61ef1)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x5fda2b25e522b25fe91548aca2b28aca2b28ac97db8aca2b28ac8f498aca2b28ac97e76c31d3626022b230822b28aca2b28ac92858aca2b28ac89598ac92ae8ac98035e19c706fa579d8ac919250653f88ac97f58aca2b2639dd424dba2b28aca2b28aca2b20000bbe473cc5d5055432 else 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28ac97a76971f448ac9a4e8aca2b28aca2b28ac97d046797a65e2132b8ac87ee5e3d7898ac9a418aca2b28aca2b2623a2b26b6a2b28ac9b73767c83e5f997d65e699ed8ac977924217725f441dd8aca2b28ac8c648aca2b2) else (if page < 3 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else (if page < 4 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28ac9e718aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2))) else (if page < 7 then (if page < 6 then 0x8ac9d438aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2) else (if page < 8 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else (if page < 9 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2) else (if page < 13 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else (if page < 14 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2))) else (if page < 18 then (if page < 16 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else (if page < 17 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2)) else (if page < 19 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else (if page < 20 then 0x8aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b28aca2b2 else 0x8aca2b28aca2b28aca2b28aca2b28aca2b2)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x14f0a0d380dc05e028013c0940460076d026811401bac0b604f025e90248114013a40b2049022e702b813c08f9c09e049023d7027812408f41097d0425b41094d0423f4108ed0423341088d0018008002080f807803801850018008002080f807803801050018008002080f00700300104101c80c40430407a031010c101f80c40430407e039018c101f80f40430407e03d018ff02080fc03ffc08203f017ff02080fc06ffc08203f01dce817407a01f00f007603200d4d816c03e01c00dc06402600b4d816c07601f00e006e0320137102080c405304062029008f102080c405b0406202d014f102080c405f0406202f008c101880bc0530406202f016cbc25bd80bc05600bd602f01680aef01680ac017b80bc052027c20410108047081040420198202100c80470810404201d8202100e80470808403a0198202100e80670810404201f8202100f8067b00f806c017f00e806c0175c03e017003ee01f00c805fe01900b801e780bc03e00f9e01f007802e7804401e0079a011006802e480a4032009,0xc190c030b9f0b710b430b150ae70ab90a8b0a5d0a470a310a1b0a0509ef09d909c3095f08fb08970869083b080d07df07b107830755072706f906cb06670603059f05710543051504e704b9048b045d042f041903ec03be039103640336030802da02ac027e0250022201f401c60199016d013f011200e600b8008a005c002e0000) else (0xfe07b02d80eff81ec0d603bfe07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc8526f2141bc8467c81dc0d2059fe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815ff81e40ee067b88586e214db88506e212fb884a7f81c40de04fe206d02680b7e81c40da04dda06b02680b7881b40d602de206d0358137c81a4092029e206902480a7c81c40d2029f20710348127c81a40ce029e20690338127c81c40d2067b0853ec214db08506c212db084a6c211fb08476c2119b08447081740b2021ae845fe817409a01dfa06102e80770817409a01dfa06102e8137e81740b601dfa05d02d8137081740b601dc205d02d8137c8164092019f206102c806708164092019f206102c8126c815c092019c205902b8067c81840b2057c205902b81268813c092011,0x9a009720944091608e808ba088c08760860084a0834081e07f007c2079407660738070a06dc06c606b0069a0684066e0640061205e405b60588055a052c04fe04d004a2047404460418040203ec03d603c003aa0394037e036803520324030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000)) else (if page < 3 then (0x36c17609f04ded827c13608bbb04f826c117b60bb04e826eec13a09b045ed827c13a09bbb04f82741373e09d04d822f841b20a104cec826412e089d904c825c12b7e0b704f825f5c16e097043eb82dc13e097d704f825c10f6e09f04b821f5c16e09904beb826412e087b704c825c10fae09f04c825e7c132097043d88284122089b1050824411b6209104682268412208d044d882b412208da104e824411b9a0ad04882373413a091046d6827412208dcd04882341175a091046822e7412208d045d882a4122089a104c8244113920a9048822724132091044d48264122089c904c822410f52099044821f24122089043d4824411208799048822410f0207f0308106040fe071020c081fc0f2041bf85f6fe179bf85c6fe161bf853efe141bf84eefe137bf84befe12dbf847efe119fe07b03b80fefa179be85c6fa161be8506fa11d,0xa1609e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301a4018e01780162014c01360120010a00f400de00c800b2009c006e00580042002c00160000) else (if page < 4 then (0xbf05d82bc13f7e0bb05b827efc1760b7057df02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40bc05d82c815409a01d7d82fc1760abf605f02e016e0b2053025bd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f705b829c12fee0bf05b825fc41620a9048f882c415a091f105882b4153620ad0548247c41620af048d882bc152091f105882bc15b620af0568246fc1620af053df82c415e0abb105782ac14fe20ed05882b6fc1760af055f582ec15608beb05782ac117d60bb05782aeec15e0ab045f582b415608beb05d82b4157760ad055822fac15e0ad055d782b415608be90548294113d20a90538226fc16e0af053d882bc1520a7e705b829c10fce0af053821f9c16e0af053db82bc14e087e7054829c10fce0b7054829edc1520a7043f382bc1520a7af054829c10f6e0af054829f84142099048f0828413a091a104e8264123c20a104f82478414209f04cd0827c132091e1050827c13b4209f04e8246fc13e09b04bdf828413e097a104f826c12f7e0bb04f826e8413e09d04ded82ec13608b,0xcf80cc90c9a0c6b0c150bbf0b690b130ae40a8e0a3809e2098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041e20ed074c041e20ef074fe83b419a0adf1076833415bfa0f107682b7f41e20ed066fe83b41d60cdf107683ac15be20ed0758337f41e20ed075c041f20f1074fc83a41920a9f10748324153f20f10748327a41ce0c9054fc83a41ce0a9f9074839c193e20e90738326020fd0708377f41ba0cd04efe83841ba09dfd070837419bba0db0668277e41b20c904cfc83841b2099f90708364193f20d906b8267641ae0c904cfc83641ae0c9e106c835c133f20e106c835f841b20d7064f0834419e091d10678324123a20cf0668247b81bc0d0067832818c08eef06f833c09fbe0cf063813fbc19e0cb027ef833c19604fed066831411bba0cd0628237341960c5046f683341960c5dd066832c18bd60cf065822f6c19e0cb045f5836c19e0cbcf066832c117d60cf066832f6c19e0cd065f4832418a089d90648314113d20d906483172418e0c5044f4832418e0c5d9064831c18bce0cf063821f5c19e0c7043f3835c19e0c7cf064831c10fce0cf064831f5c19e0c9063df82dc15e09f,0xbeb0bbb0b8b0b5c0b2d0afe0acf0aa00a710a420a1309e309b409850956092708f808c9089a086a083b080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x5702a012002e0140042b015009001600a00217409e04800e803c010ae04f024005c01e00856027812002c00f0042a013c09001400780215c09c04800b8038010a804e024005001c0084f027012001e00e0042e813009001d00600215c09804800b8030010a804c02400500180084e026012001c00c00438a0c4e28113f40fbf607bf903cfb81dfd40ebe2071ed036f581afa40d3ce067e1030ee81776c0b7b2059cd026e5812f240937e03fbd01edc80e6c40635a02dab015d480a69c04f420219f00fce80766c0372e0179500ac880463401b1600b89004c3801e020f90788386020fd0788386020fd07c8386020fd07c83c7ec1d60db05dfe83ec1d60bb8083e41d20d9f907b83a41b30107c83dc1b3f20f706b82dfe41ee0e705bfc83dc1ce0d78083c41da0b1,0x93f08f608ad0864081b07d20789074006f706ae0665061c05d3058a0574055e05490534051f050a04f504e004cb04b604a1048c04770462044d04380423040e03f903e403cf03ba03a50390037b03660351033c0327031202fd02e802d302be02a90294027f026a023a020a01da01aa017b014c011c00ed00bd008e005f00300000) else (0x3d01cf5019fa033e4067680a404bd00c80565806c017740b605700e806c02eba05b02b00740360165d02b815803a01700b2d815c0ac01b00b8059740b605400e806c028ba05702a007402e0145b02b815003601700a2e81580a801d00b00516c0ac05400d8058028ae05602a005c02c0145d02d813c03a01b007ae815c09e01d00b803d6c0ae04f00d805c01eba056027807402c00f5b02b013c036016007ab815809e01700b003d740a804f00e805001eb6054027806c02800f5702a013c02e014007ab015009e01600a003d740b604e00e806c01cba057027007402e00e5b02b81380360170072e815809c01d00b00396c0ac04e00d805801cae056027005c02c00e5d02a013803a0140072d815009c01b00a00395c0a804e00b805001cac054027005802800e5d027813803a00f0072d813c09c01b00780395c09e04e00b803c01cac04f027005801e00e54027813802800f0072e816c09801d00d8031740ae04c00e805c018b6057026006c02e00c5b02b01300360160062b815809801700b00316c0a804c00d8050018ae054026005c02800c5602a013002c0140062e813c09801d00780316c09e04c00d803c018ae04f026005c01e00c56027813002c00f0062a013c09801400780317409c04c00e8038018b604e026006c01c00c57027013002e00e0062b013809801600700315009c04c00a00380189e04e026003c01c00c5d02b812003a0170042b815809001700b0021740a804800e8050010,0x10ee10db10c710b410a11081106210410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 8 then (0x3f417a0adfd05e82eef417609dbd05d82b7e4172099f905c82a7e41720b7b905b8266e416e0a9f504ad28256f412b7a0a5f505cdc8256e414b7a0b9f5059d98256cc14b7a0b3b9059dd82dc1675a0a9052ce826412b960ab045e5826c1175609b045e582341175608d045cd82341178e0a7043d3825c10f4e08f043e3822410f4e089043cb822410f16087fa07903afb03681af5819fd816c037ec0b604bba05b00dfb02e816ec815c02fdc0b2057b6057fa04101ec101e8076080f405b0407a03bf204101cc101c8066080e405304072037ea015ea025ea03df402be8097a80e7900af2025,0x72a070806e606c406a20680065e063c061a05f805e305ce05b905a4058f057a05650550053b0526051104fc04e704c504a30481045f043d041b03f903d703b503930371034f032d030b02e902d402b30292027e025d023c021b01fa01d901b801a4018301620141012000ff00de00bd009c008800740060004d003a002600130000) else (if page < 9 then (0xbf45d105600b2fd1744150028b5057f04e0073961c0c1c8064db46b106a0153ab1cb41d406aaa808a0420028009dac1f0078e28338181c5060013bb583f80fddac1f807cd60689d1065fbf45d3bf05d1b50581b4c57faa80860420018009dc0bb05802bc14c08ee606b032018e086f106782f815e0aa048ff03f01e00e106f03701a00c005077033c17c0af0548298123f80ed0738330159dc0be05802bc14c08ea0030010004101f00c004140060020008203c01c00bc0414005f82c410004101c00838a0cd064d8010006102f01700a0020b905b81e0050018bc01e40ec0740388160071c50268127f41f20f5eb06582afec1d60cbef07582afb41d60abe7063829fdc1ce0a7f7073831fbc1ce0a7e9073829fa41ce0c7f7074839fac1cff60db04dfd836c197be0db04dee836c137ba0db065ef83741b7ee0d704beb831c12fee0d7063ef835c12fee0df06bec835c12fee0d906bec835c18fbe0d906bed835ff417a09d,0xb2c0afa0ac80a960a640a320a0009c1099c097909560931090c08f408dc08c408ac0894087c083d07f407b8076f06ff06a9066d062405cd0569051204ef0498045c040503e203c0039e037c035a0338031602f402d202b0028e026c024a0235021301f101cf01ad018b016901470125010300e100bf009d007b0059003700220000) else (0x2a01300900448218109f80f007683a81c80ccec05e02c015a0aa0467602f01600ad0520233b01780ad0550290119d80bc05802b41540a4cc056027011a08a0427e03c01da0e406602b3c01da0ea0720330159d40ba05602ac1150007e83e81d80dc8c01d40b002000c8023c419e0be0578298123e20eb05d82c015a0a4e282dc06fae0c705c0280132094d805c028013209604a5b024006c010eac7030b803901000710370140092041016dfa2e883b01780aa05201c4082031fd07c83c41dc0e80678336000fd07d03d019a0c505e4001fc0f407103701b00d005e02800fb8a0bb01dde010007d03c81d80d0038eac7030b802000e20640278134060029c805402601120860424001fa0f4078837015bd58e060e403c81a80d2029e046b1f107203501a20cf0628212d30270039698130018b5009c04c0070031c80d40660314152091044f703a01ce0d706782dc14ddc0be05802bc15408eee05f02bc1540a60475540050018009a00cc050027012208e0450220109e20ec074034019e0af056eb1079ee02f014009d04d0232800c0038810407c03c01c0083241600a00488238119720b005682a813a091a0030010004101f00ec070030f2075039016e0a9053df010007d03a01b00b803ceac70307201e40e206a034d54042013c05e00f00275638183900fe06f032013eaa021009e01f0078013e41e20ee0760340161e20ec073834019e0b0054d0018008003f810407803701050018008002080f006e02000ffe03801ba0da06a0273a81b40cc065822b6817409e04d822bf81f00f7073035a4e022009002800c004c6c5f905b00db1b17e415c02e,0x12be1275122c11e3119a1151110810bf1076102d0ff10fb40f6a0f210ed80eb50e6c0e230df40d670cf40c9e0c470bca0ba70b500ad00a870a3d09e409cc09760951092c08ed0897084107f807af077d070d06b7069f065605f205a9056004fc04b3045c040303b7035e031202c90273020f01ab0162012600ea00ae006400320000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x4001fa0f407582ec15b0007e83d01e20eb05dc001fa0fa07a03b01770007c83d81e80c905c4001fa0f407603701770007e83d01b80cd056db828013a09904b0222000fd07d03d01b80bbdc05e028013a09a04a7f030017e0ba05b02bbf81800bf05d02d813dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d08c016004001900b0023801800a104e0260121b80bc050027412808c8083f81f00f00700302020fe07e03e01c00c08083f81f80f00700302020fe07e03e01e00c0e0060028413c09804870030014209e04e0263a01700b00548298111ec0ee074039c18c0a6ca055026811c08c045fd03b81d80eb06502abc01800b105702b0151d80dc068033419408c8003e41ec0f407402e2000f907b03d01b00b8f907b03d01d00d805c4001f20f607403601717c04001f40f406c02e7d03781b80db065026bf41f40f407603701790007e83e81e80ec05e7c03641ac0d40640263801b20d606a0320131700a004c8258128088bc02000f20760340163801ba0da06a0330139f80dd06d035019809cde05f027c1340960476802c012208e0460223b81600af055029811d0007883b81d80e80687883b81d80e806802c3a01b00d00648318111a00b0050024411c088d0050024411c08c0447083781b80d80680282000f107703b01a00b08003e41e80e806c02e3601700a004c8250111bc0be050027c12c08ede050027c1340960476f02f814009f04d023b1814c096047022010f700b00548298148088e805c02c01520a60527c03c01d20e406402a3c01d20e60720320151f00e907303901900a8,0x1257120d11c31179112f10e5109b105210080fbf0f760f2d0ee40e9a0e500e060dbd0d740d2a0ce00c960c4c0c030bba0b710b280adf0a960a4d0a0409ba0970092708dd0893084a080107b7076e072506dc06920649060005b7056e052504db04920449040003b7036e032402da0291024801ff01b6016d012400db009200490000) else (0xfd07883b81d00e1066dd82c015a0a4048822f401600a004d8244117ce0b805802a4148088b705802a4148099043c600b004100e80640112601b00b805002700345806c01e00c005c00d2603300d805c02700378839c16e0ad054f8833415a0a904edb02781300970437f03dc1cc0d605b7302b81500a70437302d81500a70435d02b81580ab0456d02e813809b0457f03f01f60ea06d7f03ec1d40da05d6d02e813c09c04ded027813809b0456b02d813c0970436b02d813c09804beb02d81300970436a02701300950424001e40ec07403081780b005001c00830010006102f01700a004101f00c00418008003881b80a004902080f8078029b002000e206102f013404001d8c01a409204501c0080032014b801c40d0061027810405f1c03d816c07802000e8053e41ce0d8068033c192088cf064829812c08e044021e3807d030808003a0140065200d0058028012408c008bc02000f207603a01600717e04001fc0f4076037017af808003e81e80e806c01e5700f805d02d015009801c9701b807c030017809801d6004001840bc0580280082c008003081780b80580284b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240065e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d0250032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003ae008003881b80d80680285c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20050018008002200e0044600b003801000640280088c00e004001900b00500119e0c9058028013209104776833418a0b0050024411d6e0af0548290122088,0x141013c7137e133512ec12a31259120f11c5117b113f110310c7108b104f10130fd70f9b0f5f0f230ee70eab0e6f0e330df70dbb0d3e0cc10c440be00b7c0b250ace0a780a2209cb0974091d08c6086f081807c1076a071306bc0665060e05b70560050904b2045b040403ad035602ff02a8025101fa01a3014c00f5009f00490000)) else (if page < 13 then (0x1e20eb06e033c19a08cf907883b81a00cd05682a7b51c0f8185f81fc0e404001fc0fa066032017809e03ea003000fe04101e00e0060020f907382dc1640af04b00dbb01c20d0066832815a09df1074033c19a0af056eb102d01580a91e02d813c07c03b010007c01db60cd050027c13a09404644009e03001000440180088f01fc0c203e010007c03400ebe02000fe07d0360170077fa0e106f03601a00a0e1058024411c08c04470833c17c09f04b024758835c0b4054d6216006a02000c2054027813404001dd620d403f817c0a804fbf20b605700d805d604130018ba60ac0165d305400a2fd82d806d7ec15c02ec6e0ba01d65f06401234483300997e015802cbf00a80146db06d016b5883581a805602a57f04e0260038018ba20ac05400b0051fa0fa07c03d01e20e006e0300177e00ac054010406202fbe02000fa07a03c8170079fc0fd07d03e01e80e006e03001791c01e008003a01a00c8032740ba03f81ac07c03c01d80c80170007e83841bc0d80678337b81bc0d0067832812e087cb05702b01577c0b805902b81500a704b021806dec0e705f02dc1640a901b5e010007903b01d0092038bc81d80dc068033811804d7103b01b80d0067023009af207602f01600ae04600b5c40ec05e02c015c08c016bf81d80dc068033811804d7f03d01780b805b025006afa07a03701b00d604a0155f40f405e02e016c09401ab081e80dc06c03581280556103d01780b805b025006ac007f03881840b004f0104001e20ee074034015bf20e106f03701a00a0e805c02c01520a4043de02bc15a0a9046022fd81e20e7067832414dfa0f4078838419a0bb,0x12c91280122a12121178111410be1068101f0fed0f890f330edc0e780e210dd80d8f0d460d140c940c480c090be40bbf0b9a0b750b500b2b0b060ae10abc0a970a720a3309f409b5094508fc08a5083507de076d071606c00691062105cb0574051d04c6046f041803c1036a031302bc0265020e01b7016d012400db009200490000) else (if page < 14 then (0x2e20d0056028012208e03400f007003001680a8052010b883401580a004882380d806801e00e006002d014eb12aa04781a805e02a00f804001f00e8038009f80c004001fc0fa07a03701780b804101f00c30010007f03b01b80bc04101f00f0070030c004001b808203e01e00e006002f015003ad810007f03b01b80bc03e01c00dc064016aa812e037019c07c03b01800bc01c004c004001840bc05c028010407c03c00cde025008003c81d80d00300148023c81be0d405c028013609904a6b106a01fc0f607903b81900a91e02b813c07c02000f806401d7e03f81e40e206e02f00f806f0007d03081780a001d00c8032fe08003e81e80d803001680aae008003881b80a004902080a63c05e01d808003e0160075e010007f03c81d00d0037fe057027812004101f8043601900b8054028013209404802136c17c0bc05d82c815403ae283e41ce0d605f02e016e0b204f026300100071037013c09a04101c00c005a020c004001840bc04f024810407c03c01000676017009d04c8244111fa0f4075837019a0bbd620f00385fa05602a00e2041018dc0100071037019c0c20490187e83e41d00e106482e37017809d04d0250123c00ac04f026008202c010807b5881a80cc064c705702a014fd5cd63ac4047ac4027d58e0607d03881b40cd7c03e81e80e806c03080f3e41ce0b705802a4149b00b70500264122087afc0900086b10700182fc08003f819c0ae04f01f5540a7044010806e02f013c09a0450180080022004f9073833c1920b7057fc83b81ce0cf06482dc14df40de06e036c1940bb04fdfa2e883b01760af01600a3000fe071037014009204502080c004001d00cfc839c17c0bb05b825806d1c03e816c07602000e8066ec15a0a004e8250117d58e0655409701b80c803e01800bc05200e00275638181f40da066026d54027804401e0048003081780a004d01e008003a0140067c83c41dc0e8070833c1610006102f01600a0038010006402c014aa8110027813408a0300148080022004eac7032aa04b80dc06401f00c005e02d0070013b81d80eb06d83341760aa88013c092030010006402200e,0x185217a016fb166115ca154014b6142c13ac132f12be125b11f51191112d10ca106610020fab0f540efe0e8e0e380dba0d300ca60c5d0c140bef0ba30b3f0af60aad0a4a0a1809e909d109b909a1095508fe08b5086c0847082207cb072406db0685062f05d6053f04e90492044903af0363032402a7025101d4015400ba00640000) else (0x23005801c0080032014003eb103c81680b2019ed610007d03b017607903afe83341780ad0548244119f00e006c832013155017609d04d026412200a0026b83241700b70500264129780b004101f007c03a01900b003a30058024810403a019008eb10b002000c2054027812408a02000ec001c40dc06802c014009204601800232f8314098048022cb00fa04d01e00c005a0290066c832418a0b0050024411df20e705f02dc1640a901b4e817407f03e80f807803b01900abf816c0ae04f010407ffc0ba057027808203fe807302e016c0b005702a41490007d03a01c40dc05c0280134082030fe057027813004101f8063ab1c0c1cc0e40330192f017007c03c010007c03a01a0070033ab1c0c2e00e403e81e40e206e02800c3ab1c0c2f00e403f81e40e206a0320162aa044010805002480c004001d008803a000e206e036014007803001680900190007903081780a00490148080033b807c03b01800bc05a0240070032f016007c02000f806402c00e0045800fe07d030814009e04d01044009e04902080a404001100779035019e0be050027c13408efa06102f014008201d00a0033e81c40dc068030817809a020bf01fc0fa07102d813c07d6003f81f40c204f0268083c81ac0cd05d828013a091f206e03581760a004e8232f807f03e81d00e206b01e4700fa04d0100074032011bf01fc0fa06e02f01040777804001fc0f207402c00def007903a01c40c204901c4700fa04d016808003a014eb06682c015a0a4045fc835c19e0c905b827ef007d03c81d80b0041bc01fc0f2068030815fe41920a905302901119a0bb04f827413374813809000e00432416e09f04e8266aa827813001e00c5d204f026003c018ba409e04e007803974813809800e0062d382a013c02800f70836c17609d04cf8832415a0a904cda705b02b006c02cb4e0b605400d8051fa0fa078838419bd58c6e55407f027c13a09b04202000fe06e032016c0a004f02480f8078004,0x1676161f15e01587153114f5148f143913ca137312f31276123711d3117d112710b6106d10240fc10f440eee0ea20e260da60d260ca60c290bb90b4a0adb0a770a1309b0094e08ec0895083e07e80792073b06e4068d063605df0588053f04f604ac0462041903dd039e0362032302e402a50266022701eb01af0170013100f50000)))) else (if page < 18 then (if page < 16 then (0xba009e00f4001f20f1074036019e0cd05bdd004e0073e41e40f107503a7f81f80f90600047ab1cb41ec0f207703a81d00e4063029bc81e20e406783341760ad054f903c41de0e4067dd02d3808ae916a40456a413c02200f5d22d3827804401ef2077839019e0afbb04f826c10c084f207503981c9c20dc06c033c13e091d620738003881b80a004d01e00c005a0240067e83b01b60d00678334119fa0db050027c13a099fd06d82f014009f04e8253f419a0a004e82501237e01580a802080c6c012c04001840bc04d02280f006002d0148082000fd07a033415a09dfd07d03781b60cf066826a000c205e02e014007802000e80680294006001e40c204101f00f0041a00cf05782b412208c04478034019e0c0056028012208804001c40dc06c02800f005a029b002000c205e02e0140033a00cd058027c13a0910476b83241700a004f82641110007d03c813408202d0100074029e40ec06f836c1a80d0066825c1197c08e02000fa06c02680f004001d0067c83d41920a004c8246f008003e81e40d005701c79039019e0b005782b414c08b8003081780a004d0168074033d58e0617007202000f2071037013c09a030cbe1c5042f382bc14c08e02080fc06397c38a0e5fa05f02ec15409a01d65f0e283577c16c0ae02080ff58858010007d03081780a80500248082fc83f816c0ae02080fef808003e81e80f204d02280f3588580100079030815009e0490107f02e816c0ae02080fef008003e81e40d005801c66832c18a0bc05802b4149dc0e907382c015e0ac047022b2418a0b805802a414c0a4e805c02c015a0a90446002000fe076037017808203e01e00e0041d58e0617c07202000fe07d03a01c80cc06402680f2f808003e81e40d805c020ff03b01c40dc06c030814009e03e0186b10bf81fc0fa07102080bc05397c38a0658003e41d00d705f02e016e036,0x1568154314df14ba147e144213c2135f132312fe12d912a71268122c11f011c11178116010e3108d10440fee0fa50f660ece0e840e2e0db10d4d0cf70c2c0bd50b7f0b290ab90a4909cb0982092b08c8086507d807b3075d073806ef06ca068e060e05c2055e04eb04a2044b03f50392033c02f3026901c2016b00ef008900640000) else (if page < 17 then (0xbf45d105602a004b74813c09c04c007802b74813c098048010404374813c09c04c0104042018e006f83641a80c804c5d204e02600c2041010df82e00f907a036017008003f81c40d8061028013c07dfa0f905d82e01640a404a6f02dc14009f04d023b5885801ba0d604e82000bc0580286002000fe076037017808203e01800832f87140b4056f507883a01520a6048f141f20f1072034019e0cd05802b40830007103701a00a003801800a404c024d6217e04001fc0fa06e03201780a804f01f7141ec0b805b82c814c096e283e41e20ec072034019e0b0020f0307801c3f41e20ee0740340161ac40f206a03481275885801f008003081780b40500106002000d004101800b40520200045702a013807102080c4039dac1fc0fc02080fc072011ed60fe07e0204083960ba04e026ef81700b705902c01520a404380dbc81e20e405d82dc1600ad054f9035019e0be050027c132084eac7030e285c010007f03881a009a030c004001b80c204f02080f806002f013007e800c003e81c40820380180083f81f00f7074835aa010007902480e00600290100066fc1760a004f827412808cf605f02dc14c09601b7903c41d00cf06682ec15a091cbe1c502af56381955025c06402780f805e02d0148013ab1c0caa812e037019008203e01780a401c004f907883b81c80d406803141800b00568210023d58e0655406002000dc06402080f807603801800bc01c004d620f803081680b2054cbe1c50660322e9027813806102080878a0f206782f81600af05502a0130091046021809fe20ee07603a01c80d40678314160084bf02000fe07a037013c08201fba00de05f02ec13e09600e00635884780ac05402780f804001f00e803afa08003e81e40e206e036012408a038dc056828013a094048eb0278130097044fe83c81da0e6056c001f20f2078834019e0ad048fc83c81e20e106782b4123740120010f5073039019a0bb05802b6aa82a013c028011007aaa827813801e00e5d004c0062aa82b813002e00c7903981c80cd05d82c015a0a4,0x1770173116e51699164015f715ab14f914a3145a13e7136a133812ef127111f411671110109f107a10310ff20f7f0f0f0eb90e600e210df20d820d1f0cbc0c3c0bb20b4e0b120aa20a4c0a0309a0097b08ee085407bd06fc06b0067e0632058d051004ac044603c6034802ff02c30287022301cd01a80152010600c700a200630000) else (0x8003f41e40e106f034019e0c90638317f01f40e006f036c1a80cc065024411a08bfd07d03b01b80b00568233ab1cb4db60cf066832c10007d03881b80c205e028012408bc80d4068033c19a0c806383141600a004882381090007c03c81c20de06b035019e0cd06465f0e282000fa079030816c09e04901e00e36c19a0a004e826411808bde06d82dc14009f047022fe41ec0f206f03681ae0c604f82675881f40f2071034019c0c8054027813408397c38a0e907383300fa041cbe1c5067833015e0ac05582a412208ecbe1c507e83a41c20de06782c015e0ad054dd02b012004101e80435883000f206102a013c09204101f00c00413c0980480184082021cbe1c506a033c11e04101880b802197c38a08003c81d00d006102f013c09203801065f0e283f019e0710308104060020cbe17006282000fa071032013c08a030d6210107203841bc0d40680300140071032015009e04d02080f806197c182041d6217c06a01fc0fa07903b81900c205401e5602a013c09802b80b0050017e283d817c0b805b82c814dac42f00e106c835019208003f81f40a8041d6217e06a02000fe07d03701900a804f01f65f0e285fc10007f03e81e40e203c01c6b10bc03e01c80d403f81f40c806102a014009e04d022810407de40d406782f81760a004f82132f87140c2051027dd02b815009002080e8063ac4ba009e042013c01e004ae04f027010804f00f007001e004cbe1c50b802000f207103701840617004001e40e206e0280104053ac42f016004001fc0f207403081600a805002680e35885f81c80d403f81e40c8054027810407dac42fc0e406a02000fe079032015009e03e8003f41e40e106a033c1920c50507c835c15c09001d00d805c01e0084001f80f207083781b40d4068033019397c38a08003f81f40f4079037018409203c01c0082fc17c04001fc0fa07903b01b80b603cf206f035019e0be05d828013e084cbe1c50bc04a01fc0d705f02ec1700b7057027c10003601800a78a0fe07002f81760b705702a012008003f818409e04101b00c005c029010007bf41b60be05d82c813e03aaaa0ae04800b8021ee0b6054029c10df40f407103601840bc0500100076000f207883b81a80d006282c01520849701b807c02f01500a401d6004001840bc0580280076fc08003f81e80d605e02780fa800c0030810407c03c01c00c25c06702780f806002f014803be41e20e906a033018a0848003f41f20f107703a01a80d0067832018a084a002fc14208002080f8078038fa07703b01d60cf06682ab2f87140d4066bc02000f207603a0184070019,0x1d9c1d1e1c941c3e1b7d1ad91a5b19ce1978192218b2182517cc174c16bf167615e915a0152d1493142013a012c512a0121311b0115910cc103f0fbf0ef10e8e0e4f0df90da00d300cbd0c590bb20b250a980a2709b709390892081407a406d605d60580054105050496041803c1036a030602a2023e01e8015000ec009600640000))) else (if page < 19 then (0x3e41e20e106a033c1920a0ee06783141760b705802bc15bc507c83ac1a80bb05b82b413ff80f206e835019e0cc05f028013e0848003e41e40e106f034019a0a0ad048823410d8a0a90488228113d80bb05802b4118086f2077039017c0b005782a411c084f207203781a00cf065031815e084f206a033c17c0a004f82741099e09f0478213c81c20df06a033f4019a0b0050026412208ef106783341520a004882133415a08d0436803341520a004882381199e0910478213b817c0af05682a411c084afc5550095802aa8240024010e283c81cc0cd05782ac10d9e0af0478213c81be0d4067827fc81b40d606a45021810997c38a0fd07c83c419e0b0d6217e04001fc0dc06402f015007c037cbe1c50500204083ac4aa811e04201780a804f01f00dc04001f00265f0e282400e2041cbe1c50b801c40c2041014fc83c81c80d406282b41500a004f824005001c00c0043f41f20f207202bc15a0a9d6217e04001fc0e206e03201780a803e01beb106002e815c0a804e0240108080037019009e04101f00c00380100026b107f03781a80c005f82d815c0a004f826412008e04001b80bc05402080c0021c507f03e41bc0c005f82b81520a4050027c13208e043e002000e206e028013408203e01c00b71b17441e40e406782f811c08401700b0051ac42e208003f81e80f207103701900bc04d02500abf41f20f207403841a80cf064831411197c38a005cbe1700720314100071037013c08a030016e5f0e285c019e0a004001fc0e206002780f8061fa0f2072033c17c0bb05b82bc15408401d65f06281c40a204f022f5836c17c0bb04d022c075ac418008003f81f40dc06402f015009e04101f00e004197c38a079038810406002000e80672f87141fa0f906782800c1ac418008003f81b80c805e02a010407c03c01b80835883f818008003e81b80c805e02a010407c03701065f0e281c40a004101f00c0041f20f207203781a00cf06682c015a0a9047022f2f955038a0b705802b415209904001fc0e206102780832f87141f20b705802b4152099cbe1c50a082000e206e03081780a003001065f0e285c00e206102080c005397c2c00c504001fc0c205e02a014009e0450100066800c004001fc08203b01c00832f87141fe041d8050026412c088f0068030015c0a8050024411c088,0x1a6e1a1819b5195118d418701841180517bc174c16dc1679164a160e15b81562153314dd14ae1458143313f4139d136e1332130312e11288120811c9112f10f010970fe60f900f030e1b0d190c670bea0b5d0ab60a390a14098708ed0863081707c1070d069a0641059a04f3048d03f6034202dc024f01e9014200de00ac00700000) else (if page < 20 then (0x35887142f817807883841a80d005002000fe07d03c81a00c805401e00e35883901a80cf060028013e09004202000fe079032015009e04101e00c002197c38a0ac048010402397c38a09002080f8078030008d702b013c07f02080fc0597c0b705902a413209604380db2f87141c20cf05d82dc1520a004e82672f871415e0ac04801072f87141fa0b7048010407c03c018008358830010007f03701900bc05402080f006e030fd07903901a80cf05f02ec16e0af04f8210074036d620c004001fc0dc06402f01500820370180082e816c09e03f810407fac41c80d406002000fe079032015009e04101f00f0061fa0f907903c41dc0ea06783372f87142f00f607883a819e0be05b82c814c08704001ff5885f010007f03e81e40ee03f01e00b7e41e20e106f0340140099f9079035019e0a8048023808203a01c80d803c010d620f106a034019e0c005f02a012008404001fc0fa06e032015009e04101f00c0021ac42f81780a704401c80a804c021010007f03e81e40c805e027813408a03f01e00e006002000880132f87142c00f80400184082020008eb106a02f816e0b204c81fc0f207702a00db2f87141fa09002080f802397c38a0fd0788104042011cbe1c5048020408397c38a17809b03f81fa0f8078837819e0b6058020007c03801be5f0e283f41e20e106782c38a0f2070837819e0c905b828013a099f206d035019e0a004f827413208e0430213e41e40e106b035019e0a004e8247a018a0b705802a412208a04272035019e0c505802a414009104258004f024009e02f00780133c19a0a00488230110084e283e01e20cf066830015a0a80488213c81dc0e405f02dc1600af04702134019e0c5058028012208cfb06f83581a97481780bb05b82781340610208084021dc0d005f02c015e0a00488213c81e20e406782f816e0af0488213b818a0be05d82c015e0ad01d648244114089e805d82e015a0a90520247c419a0bb05802b4118086cf06682c015a0a00488213c81dc0e405f02ec1600af04702138a0f2077033417c0b705802bc11dc507c83c81a80be05e02ec16e0ae056027c11403af206a033c17c0b7050027c1090007903841b00d40678324141a00cf058028012208c0426783241600ad0500244109f20c905d82e01600ad0548274109e40e406782f81760b00578213c81c80cf05f02ec1600af04255505702a005c028f2072033c17c0af0550298109e40e106e835819bf20f206d035016e0a004c8252aa82a013002800c55505702b005c02cf907903681b2099,0x1ce21bfa1b051ab91a5319fd199a191a18ce184e17b417101676162d15791516146213e2138c12e811d9109610230f960f3d0ee40ea50dd70d7e0d000c760c060ba30b330ada0a840a060996094009110891082e07be075b072c06d60680062a05ba054904a4044103dd0387033102c1025e01fb01bc0159011d00ba007b003c0000) else (0x1d58e0665f0e285fc25c0ae056027812006e032013c08203e01e80dc04401200800132f871415809f04801072f87141fa0f9078830016e0ae05602432f87142fc0b7056024008203ea004e81bc0bf05b827c11c08003d010407c03c01d80ab2f87141f80ac0480106b815809e048010406201e00865f0e285001f20e1048010407d97c38a10007c83c419e0b0,0x4610352030602860220016e012200bf00590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1289 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8916 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x40000000000000000000080000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000800000000000000000004000000000000000000000000000000050004001000000004010000080026080000400050010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8917 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8917 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8917 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8917 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8917 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8917 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8917 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8917 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8917 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8917 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8917 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8917 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8917 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8917 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8917 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8917 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8917 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8917 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8917 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8917 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 9, refAt (1280+i.val)<8917 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1289) : refAt i<8917 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
  · by_cases he10_15 : i<960
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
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
    · by_cases he15_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8917, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1289) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8917, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1289
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2030002c03c4000b02bf0002c0bd4000b08590002c147c000b04af0002c077c000b02490002c102c000b04050002c0b9c000b05550002c1584000b09690002c060c0a51000382328000e08ce000382628000e0cf6000384a18000e0d92000381728000e0f52000383d68000e11a6000382378000e0f4a000382618000e095a000383f88000e05ee000381cf8000e08d2000381328000e08e2000381718000e0582000383b48000e1066000383c18000e120a000382358000e08da0003835c8000e09320003832c8000e139a000380288000e13d20003813b8000e0732000381c38000e06fe000384958000e0d6e0003835a8000e053a0003810c8000e10b2000382918000e095e000380ef8000e052e000383548000e1182000381748000e0126000382218000e0b96000380538000e015e0003805b8000e0096000380998000e0d4a000383348000e0b16000384c68000e00060005800280c060b4e030182d280c06090a0301805e817ba05d304650174c119c05d304c50174c19ec05d304710174c0e2c05d3037f0174c20cc05d308690174c20a405d300df02e640b9e0d5202e781ce80b9e073202e7826280b9e0cf602e7823580b9e08de02e7823680b9e05c602e7835b80b9e0d6a02e7825680b9e088602e782e580b9e014e02e7805b80b9e057e02e7802580b9e009a02e7832680b9e08c602e783f680b9e026602e7835280b9e12b202e7822e80b9e08f602e784b581fa20267004d0099c012c026702bf0099c1374026703050099c228405fd0051817b8014608ca005182338014612860051836480146098a0051833d80146073e005182348014604ee005181c58014606fe005184e68014611a60051823780146095a005183d4801460fe200518172801460f5a005183d2801460986005184958014608da005183c1801460d72005184828014608d60051824c8014610660051817180146055e00518028804ce139e0133817e804ce0d5201338460804ce05d201338160804ce0ed201338132804ce08e201338458804ce023a01338090804ce116a01338163804ce105201338042804ce05920133831f804ce04060133817a804ce10b20133828f804ce095e013380ef804ce002e01338011804ce00a201338157804ce073a013381cc804ce098a0133833d804ce08d60133832c804ce095a0133809980b9e127202e7817780b9e05ce0301846180c0612a2030184b480c0603fa09368099c005c026700230099c0abc026703010099c0bec026708df0099c0f3c026701330181c1a541299030184a880c0612d20301818080c0e05da0303827f80c0e02e6030380b18143a060309690180c04cc138902f581c580bd606fe02f5835c80bd6098a02f5816880bd604ba02f582cf80bd601ba07548132c0a4c04cb0265030540ba608ca02e9823380ba611a602e9823780ba6128602e9836480ba6098a02e9833d80ba6073e02e9823480ba6055e02e9817e80ba60d5202e9800b80ba6004602e984e780ba600a202e981ce80ba6073202e981c580ba606fe02e9817b80ba6139a02e9825680ba60f5202e983f880ba605ca02e983d680ba60f4a02e9826180ba6125602e9823680ba60f0602e9835c80ba6120a02e9823580ba6093202e9841980ba60c9202e9841380ba605d202f5823880bd6087602f584a580bd6052602f584f180bd60cfa02f583e780bd603ae02f582be824e205d306b90174c131405d308b10174c022c05d301210174c1cac05d305b70174c168405d304dd0174c037405d300c50174c1d5405d305ed0174c0bd405d302e90180c0c040607071b017840bf605ca02fd83d480bf60f5a02fd83d280bf6098602fd823280bf608ce02fd825680bf612ce02fd814b80bf60ace02fd845780bf604aa0826817bc273405ef092b017bc234c05ef046d017bc1e0c05ef0465017bc119c05ef04c5017bc1ea405ef06b9017bc19ec05ef0905017bc11ac05ef0499017bc11bc05ef06b7017bc1ad405ef09f1017bc27ec05ef0a0f017bc1b6405ef0a11017bc137405ef0a0b017bc046405ef0113017bc281405ef039b017bc0e7405ef08e3017bc194c05ef02f7017ec0c0c05fb0719017ec1fb405fb0009017ec117c05fb0957017ec20bc05fb02fd043dc281c10f7044b043dc0abc10f7087b04f9c005c13e709f303544281e13f60a0785028281e07360a0783c18281e13e20a0781818281e12560a0782328281e08ce0a07835c8281e120a0a0785078281e0db20a0785088281e09ba0a0785058281e02260a0782628281e11a60a0782368281e0f520a07833d8281e08d60a07824c8281e05ee0a0780048281e0d6a0a07835b8281e0ca60a0783f68281e08be0a0784ab8281e105e0a07817e8281e07160a0784a18281e0d920a07850382836141a0a1382388284e072e0a1384e68284e08de0a1382568284e0fe20a1381728284e0f5a0a1383d28284e09860a1384198284e0cb20a13815c8284e00ae0a13842c8284e13920a1381688284e04ce0a1383548284e11b606488502c1194140b04670502c1314140b067b0502c234c140b09430502c1b24140b09f10502c281c140b09fb0502c2844140b04dd0502c2834140b04710502c0e5c140b09050502c283c140b06d90502c282c140b01190502c2734140b046f0502c0174140b005f0502c0ae4140b0a050509c27241427001703544284613e20a1184fd82846120a0a118507828460db20a11850382846139a0a1182328284608ce0a1184a1828460d920a1183d28284610660a1184698284608da0a118262828460cf60a118235828460cb20a1183c1828460f520a11835c8284609320a1182378284614220a13848c8284e13da0a13815c8284e140a0a1384e48284e002e06a88508c1194142304670508c20cc142307830508c13141423067b0508c24141423046b0508c234c1423046d0508c1ea4142306b90508c1264142307a50508c1964142309f10508c27ec14230a0f0508c1b64142309cd0508c2524142301130508c24ac142306b70508c1ad41421) (ReplayFast.packedGroup 3 0x5812e8001605ea000582b2800160fc6000583aa8001601da000580908001604ae0005806e80016089600058223800160b6a000580258001605be000581a380016068a000580df8001607a601f68001c000c000b04650002c119c000b04c50002c19ec000b09430002c1b24000b02e50002c1ea4000b07ad0002c234c000b046f0002c1e94000b04c30002c12b4000b07f10002c0bdc000b039f0002c11a4000b02650002c11c4000b02e30002c0b04000b07690002c20cc000b07830002c2414000b046b0002c11b4000b06b90002c1264000b06590002c2734000b00510002c27a4000b02770002c24ac000b02cd0002c2304000b02e90002c0e84000b00930002c18fc000b04430002c172c000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3835c8000e0932000383d28000e0cb2000384e68000e00a2000384f48000e073e000382348000e073a000381cc8000e06fe0003815e8000e05ee000382378000e095a000384a18000e0d92000383f88000e05ca000383d68000e0986000381328000e08e200038001800160d52000584b38001613920005814b8001603ae0005830580016042a) (ReplayFast.packedGroup 1 0xe08ca000382338000e11a6000384198000e0f06000382628000e0cf6000384828000e08d6000382368000e0f52))))
def a0 : List (Nat × Nat) := [(1,0x197c38a0c9048010407a030), (40,0x197c38a09002080f4060021), (306,0x3f41f20f107703401920ad), (372,0x197c38a0f804001fc0c205e02d014007a020), (378,0x1ac42f00f1074839019208003f81e40c803d), (379,0x65f0e282b0120041), (382,0x197c38a0fd078838419e0a0)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f815c805be05ee016f84e6805be11a6016f8237805be095a016f83d4805be1286016f8364805be0fe2016f8172805be0f5a016f83d2805be0986016f8482805be08d6016f83c1805be08f2016f8236805be0d72016f824a805be1402016f8432805be04d6016f8345805be05aa016f8138805be0c8e016f8354805be08ea016f839b805be0136016f807a805be020a053c8099c1194026704670099c13140267067b0099c0014026704690099c0ae4026702f70099c2734026708d30099c11bc026704ad0099c1ea4026709430099c1b24026707f10099c0b94026707ad0099c1e94026704c30099c20cc0267046d0099c24140267046b0099c1964026707830099c1ae4026704990099c21840267091f0099c0474026703970099c11c402670a010099c21940267026b0099c1a2c026706470099c1cdc0d5100a782628029e0cf600a782358029e00920916801ac029c006b0035026e4015e08ca005782338015e098a0057833d8015e000a005782348015e0572005780018015e05ee005784e68015e11a6005782378015e095a005783d48015e1286005783648015e0fe2005781728015e0f5a005783d28015e0986005784198015e08da005784828015e08d60057832c8015e0f060057835c8015e09320057823c8015e05c60057802b804ce05b60133805b804ce0582013383b4804ce0266016f83f1805be04e2016f8290805be10ba016f8168805be107a016f8238805be0cba016f81cb805be01ee016f8267805be0212079c8099c13140267067b0099c1ae4026704230099c1a84026704750099c11c4026700f50099c16d40267012303ce402de05ee00b78469802de08de00b78232802de08ce00b78256802de0f5200b784a1802de0d9200b783f8802de05ca00b783d6802de0f4a00b78261802de104e00b7813c802de10ca00b78290802de084a0500802bc138c00af0465002bc119c00af04c5002bc19ec00af0005002bc11a400af02b9002bc000c00af02f7002bc273400af08d3002bc11bc00af04ad002bc1ea400af0943002bc1b2400af07f1002bc0b9400af07ad002bc1e9400af04c3002bc20cc00af046d002bc241400af046b002bc196400af0783002bc1ae400af0499002bc11e400af0837002bc07b400af03df002bc0f8400af02bb002bc0fcc00af091f002bc11c400af0047002bc22fc00af04e5002bc1f8c00af0475002bc180c00af00f5002bc192400af0827002bc22a400af0795002bc02bc00af06a9002bc259c0c550005815c8001600060005817b80016139a000584698001608de000582328001608ce00058256800160f52000584a1800160d92000583f88001605ca000583d6800160f4a000582618001610660005823680016098a0005833d80016120a00058235800160cb2000583c1800160d720005824c8001605c6000581ff8001604ee000584a58001610b2000584e48001608e200058168800160d520005846080016000a0057815f8015e0096005780238015e0092005780278015e023a005780788015e00ae00b78324802de104e00b78045802de0a5e00b7816d802de01ba00b7835e802de0eaa00b78169802de092600b78214802de00ee00b7845f802de014e00b78057802de07a609e08057c2584134900a7826e8029e007a0364803bc254c08990057815c8015e095a005783f88015e0d72005782628015e04ce0057812e8015e0fc6005783aa8015e01ba005782da8015e05be005780288015e117e005784a98015e037604b68028c139400a301bf0028c0f6403ed004f82328013e08ce004f82628013e0cf6004f82388013e10aa004f82218013e0f36004f804981da2000b08b10002c04640f91000384e68000e11a6000382378000e08ca000382338000e095a000383d48000e1286000383648000e0fe2000381728000e0f5a000383d28000e0986000384198000e08da000382628000e0cf6000384828000e08d60003832c8000e0f06000381bf8000e0716000381cf8000e08d2000380018001605720005802b80016009e000584a58001610b2000584e48001608e200058168800160d52000584588001611b6000580908001605ea06488001c1194000704670001c13140007067b0001c0e7c000704690001c0e74000703990001c0bdc000709cd0001c234c0007046f0001c12b4000707a90001c250c000706c90001c1fc4000707a50001c20cc0007046d0001c24140007046b0001c1964000700510001c000c000b08270002c001400ef06a9003bc230400ef00770053c11c4014f043b0053c252c014f02930053c278c014f04c90053c1f3c014f057f0053c075c014f02cb0053c0d1c014f004b02e5401de08ca00778233801de000a00778354801de000600778413801de0c9200778028801de098a0077833d801de073e00778234801de073a007781cc801de0716007781c4801de06fe0077817b801de139a00778469801de08de00778256801de0f52007784a1801de0d92007783f8801de05ca007783d6801de0f4a00778261801de106600778236801de120a00778235801de0cb200778171801de01160077846d801de11c2007783cd801de05a20077803b8029e018a00a780258029e009a00a780548029e0ce200a7842c8029e0b1200a780ef8029e063e00a781a68029e06ce00a7838d80ce2000b00030002c209c000b04650002c119c000b08d30002c20cc000b07830002c1314000b067b0002c2414000b046b0002c11b4000b07a90002c1ae4000b04990002c1e94000b06590002c2734000b00510002c27a4000b039f0002c11a4000b039d0002c0e2c000b037f0002c0bdc000b046f0002c12b4000b09430002c1b24000b07f10002c259c000b09c90002c0a5c000b02fd0002c17fc000b02550002c077c000b01d70002c18b4000b02d10002c15d4000b02c70002c05bc000b03e50002c0f74000b043b0002c14d4000b04710002c1404000b04090002c102c000b05a10002c10a4000b00ed0002c217c000b044b0002c1d7c000b004b0002c063c0689) (ReplayFast.packedGroup 3 0x77d03b7400d602de00358232800d608ce00358262800d60cf600358482800d608d600358099800d6008e00358469800d61066003583c1800d608da003583d4800d60d720035824c800d60f4a0035832c800d6139a00358002800d608d200358053800d605720035817b800d608de00358256800d6128600358364800d60fe200358172800d60f5a00358261800d6006a0051845f8014607f2005181e98014600ae0051835d801460306005182118014604e200518028808560bca0215828b80856086e021581de808560ab6021584b3808e2030703d300c1c0fe4030707e300c1c06bc0307094d00c1c06f4030706d500c1c177403ed016f8232805be08ce016f8262805be0cf6016f8002805be08d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f10028c0b9400a307ad0028c1e9400a304c30028c11b400a307830028c1ae400a304990028c148400a304930028c099c00a307e30028c1d5400a306490028c209c00a3021d0028c1c9400a304e50028c037400a306230028c19cc00a3094d0028c0c1400a307990028c03ac00a301210028c042400a303470028c17dc00a308a70028c0ca400a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4650028c119c00a304c50028c19ec00a309050028c11ac00a300470028c012c00a300030028c273400a308d30028c11bc00a304ad0028c1ea400a309430028c1b2400a3) (ReplayFast.packedGroup 0 0x28c0bdc00a303d10028c0ecc00a3))))))
def a1 : List (Nat × Nat) := [(1,0x65f0e2824008203d), (2,0x197c38a0fd0480104062020), (26,0x65f0e282f815c0a80480104062020), (39,0x32f85801f00c504001840bc054028013c08a020), (40,0x65f0e283b01c20b005702a412007d03c810407e038), (59,0x3b819e0be05802bc14c084), (83,0x35883f818008003e81b80c805e02a010406e020), (87,0x1e20cd05d82c015a086), (91,0x32f87141ee0c805802a0120041), (153,0x197c38a09002080f8062020), (183,0x197c38a0f90480104062020), (193,0x7f03f01e40ea07202f81760b7056829c10803a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8232800f608ce003d8262800f60cf6003d8234800f611a6003d8419800f60f06003d8482800f608d6003d8236800f60f52003d835c800f60932003d83d2800f60cb2003d84e6800f60006003d8002800f613da003d817b800f608de003d8256800f61286003d8364800f60fe2003d8172800f60f5a003d8261800f608f2003d8171800f6007a005180288014e03be005381e88014e0fe6005384238014e09ca005383238014e09ba0053823a8014e105a005384fc8014e109e0053807a8014e08e20053802d8014e0206079c8028c00f400a304650028c119c00a304c50028c19ec00a304690028c234c00a308330028c1e0c00a309050028c11ac00a3046d0028c1ea400a306b90028c126400a307a50028c196400a309cd0028c000c00a300050028c27b400a302f70028c11bc00a304ad0028c250c00a306c90028c1fc400a302e50028c1eb400a304c30028c24ac00a302e30028c014c00a3004b0028c013400a300570028c00d400a300eb0028c016c00a300610028c01fc00a300b30028c03b400a301030028c046400a300510080c1374020307a30080c0d94020303590080c20b4020309d50080c2294020304710080c1aa4020301930080c0c9c020309d70080c20ec0ed1005182328014608ce00518256801460f5a005183d48014608de005183f880146006a0051826880146098a0051833d8014608d2005183d2801461066005182368014608d60051832c801460f060051835c8014609320051823c8014607a600518028804060fc60101823a8040603060101807a804060b6a0101816d804060c06010184f080406104e010184b08269201d7046b0075c012c01d703930075c213c05fd005782328015e08ce005782628015e0cf6005784828015e08d6005780028015e08d2005780298015e00960057817b8015e1286005783648015e03ae0057802b803ae072600eb842780bfa00af0465002bc119c00af0943002bc1b2400af02f7002bc075c00af04c5002bc19ec00af0905002bc11ac00af0005002bc11a400af0053002bc013400af004b002bc00f400af08d3002bc20cc00af0783002bc11b400af07a9002bc1ae400af0499002bc1e9400af0659002bc273400af0003002bc27b400af092b002bc11bc00af07ad002bc0b9400af02e3002bc1adc00af04ad002bc016c00af0061002bc01fc00af00b3002bc03b400af0103002bc015c01d704dd0075c1e7c01d707a30075c0d9401d703590075c1fdc01d709d50075c118401d708a50075c11c401d706a90075c1fbc01d701930075c12fc01d709d70075c20ec0ed10057808c8015e01da005780e68015e03ae005781fc8015e09a2005782328015e08ce005782628015e0cf6005782348015e0f4a005784198015e08da005782358015e0cb2005783c18015e0f520057835c8015e09320057823c8015e08de005783d68015e095a005781e98015e00a2005783f18015e08ea005780c18015e01ea005782da8015e05b6005783018015e119a005784f08015e104e005781f08015e129a005784b08015e037a04f68028c0fe400a304c50028c19ec00a3046b0028c1ae400a304ad0028c108c00a301bf0028c1d5400a306d50028c07dc00a3094f0028c0b7c00a305b50028c037400a304710028c1fdc1159003d817b800f608ca003d8233800f61286003d8364800f6007a005180ef8014603ae0056801ec1194007b0467001ec1314007b067b001ec11a4007b0005001ec000c007b02f7001ec2734007b08d3001ec11bc007b04ad001ec1ea4007b0943001ec1b24007b07f1001ec0b94007b07ad001ec1e94007b04c3001ec2414007b046b001ec11b4007b0783001ec20cc007b0035001ec00f400a300570028c17b400a308970028c1f8c00a302710028c217400a304710028c156c00a303970028c014413c9005782328015e08ce005782628015e0cf6005782348015e000a005780018015e139a005784958015e120a005782358015e11a6005782368015e05ca005781718015e0d6e0057835a8015e00a6005780258015e008e005781828015e0c96005781b38015e109e005782408015e00b6005782308015e00c2005783f78015e08ba005784ac8015e0d1e005783438015e0e8207688029c000c00a709cd0029c0b9400a707a90029c1eb400a708d30029c11bc00a707a50029c119400a704670029c250c00a706c90029c130c00a7046d0029c1e0c00a704c50029c1ae400a7067b0029c241400a7046b0029c126400a708330029c27e413b1003d8232800f608ce003d8469800f61066003d83c1800f6098a003d833d800f6120a003d8235800f608da003d83d4800f60d72003d824c800f60f4a003d832c800f6139a003d8001800f613da003d826e800f60f3209f8801ac254c006b04b7001ac01dc006b01bb001ac06e4006b07e3001ac06b412990005817b80016139a000584698001608de000582328001608ce00058256800160f52000584a1800160d92000583f8800160f4a000584198001608da00058262800160cf6000584828001608d60005832c800160f060005835c800160932000583d68001605ca0005815c80016000a00358234800d6014e00358099800d6008e0035815f800d6006a003d84a9800f612b6003d84d5800f6136e003d826e800f6007a0368801ac1194006b0467001ac1314006b067b001ac0014006b0469001ac05bc006b0471001ac0ecc006b0133001ac014c006b0905001ac11ac006b004b001ac234c006b0833001ac1e0c006b046d001ac1ea4006b06b9001ac1264006b07a5001ac1964006b09cd001ac029c006b02b9001ac000c006b02f7001ac11bc006b04ad001ac250c006b06c9001ac1fc4006b02e5001ac1eb4006b04c3001ac1f7c006b0035002bc225c00af055b002bc259c00af0051002bc09e400af0271002bc191c00af0827002bc1f8c00af0709002bc0b3c00af05ed002bc0c9c00af078b002bc137400af079f002bc1d7c00af0799002bc040400af072f002bc118400af08a5002bc063c0ff5) (ReplayFast.packedGroup 3 0x5783f28015e02f6005780b98015e0ac2005781058015e052e005783008015e0472005782bf8122a00a708330029c0b9400a702e30029c119400a704670029c252c00a709c90029c1aa400a708c1002740146007a005182328014608ce00518469801461066005183c180146098a0051833d80146120a005182358014608da005183d4801460d720051824c801460f4a0051832c80146139a0051800180146000a005184f68014613a2005184f781372007b0005001ec2734007b07a5001ec1194007b0467001ec20cc007b08d3001ec11b4007b04c5001ec19ec007b0905001ec11ac007b0659001ec1e0c007b07a9001ec1ae4007b0499001ec11a4007b003d0028c0afc00a308610028c04640895))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5780258015e057e0057801e8015e05ee005782378015e095a005784a18015e0d92005783f88015e05ca005783d68015e0986005780348015e0166005780768015e00a6005780ef8015e03ae0057817f8015e060a0057836c8015e07a6005784a88015e12d2005784528015e113e005784a78015e02ca005784518015e0a52005781f28015e07e2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x57833d8015e120a005782358015e08da005783d48015e0d720057824c8015e0f4a0057832c8015e139a005780018015e000a005784f68015e09ba005780288015e008e) (ReplayFast.packedGroup 0 0x5782328015e08ce005784698015e1066005783c18015e098a))))))
def a2 : List (Nat × Nat) := [(2,0xcbe1c50480104062020), (26,0xf2077039019e0be05802bc15a084), (30,0xcbe1c507e0240082020), (40,0xcbe1c5048010407c020), (41,0x197c38a16007e83c419e0b0040017809e020), (43,0x197c38a1410480104040010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8262800b60cf6002d8469800b608de002d84a1800b60d92002d815c800b61296002d8238800b6000a002d8157800b605fa002d8354800b6120a002d8235800b600a2002d8090800b6095a002d83d4800b60fe2002d8172800b60f5a002d8261800b610b2002d8168800b60e3e002d831f800b60806002d8337800b600aa002d808b800b60232002d8011800b6003e002d84e7800b605ee002d813b800b607fe002d8001800b6139a002d8495800b60d6a002d84a8800b612d2002d84cd800b610de002d80fe800b600fe002d80b8800b600d2002d84a6800b605da002d832a800b60536002d807f800b61412002d84ab800b6005a04b2803fc0bc400ff05df003fc0f4400ff03c9027a401a607e2006980b2801a60f5a00698469801a608de006984b4801a608ca00698233801a6095a006983d2801a612a200698271801a6080600698002801a6055e0069817b801a60f52006984a1801a60d92006983f8801a605ca00698261801a6079e006982b9801a6138a0069838b801a609c200698098801a6077200698413801a6016e0069811c801a60f2a006981ec807a200c304650030c119c00c308330030c131400c3067b0030c234c00c3046f0030c250c00c306c90030c0ae400c3094b0030c11c400c300050030c0abc00c302fd0030c1aa400c309050030c11ac00c300510030c048400c304ad0030c1ea400c307f10030c0b9400c307ad0030c1e9400c304c30030c216400c302d10030c1c7c00c3066f0030c18fc00c300550030c005c00c300230030c007c00c3046d0030c230400c309cf0030c203400c304610030c000c00c309cd0030c24ac00c307830030c1ae400c304990030c237400c300610034c227400d302f90034c120400d302f30034c0bac00d309510034c25ac00d301590034c143c00d301850034c1c0400d3056d0034c1c5c0c91006184698018608de006182328018608ce00618256801860f52006184a1801860d92006183f88018605ca006183d6801860f4a006182618018605720061842c8018605a200618262801860cf6006184a58018608e2006180028018600b20061802a8018600a20061809080186022a006184e78018605ee006184e680186120a0061823580186006a0061802b8018609ba0061836d8018601c2006184e58018606fa006184a8801860082006182b58018605620458802bc119400af0467002bc12b400af07ad002bc1ea400af08d3002bc11bc00af0943002bc1b2400af07f1002bc0bdc00af0035002bc20cc00af07a5002bc131400af067b002bc252c00af0471002bc001400af02af002bc0bf400af06a9002bc241400af046b002bc014400af0121002bc0b9400af04c3002bc216400af02d1002bc1c7c00af063f002bc100c00af0017002bc007c00af09cf002bc0ffc00af0201002bc25f400af01b3002bc0bbc00af08df002bc1ecc00af03cf002bc0fc400af0489002bc1dcc00af056f002bc0964104d005180028014608ca005182338014611a6005182378014612860051836480146055e0051817e801460d520051800b8014600460051800f80146139e005180018014605ee005184e680146098a0051833d80146120a005182358014608da005183d2801460f06005183d4801461066005183d68014605ca005180288015e05720057802a8015e129600578459811c200a302770028c0ffc00a304ad0028c1fc400a306590028c131400a306b90028c126400a309ed0028c137400a30051002bc0afc00af004b002bc011c00af099b002bc00f400af02fb002bc075c13550051832c80146098a0051835c8014609320051833d8014613ca005182cc8014608e20051816f80146087600518149814da007b04c5001ec1ae4007b0499001ec1964007b09ed001ec1374007b067b001ec12b4007b02f9001ec0bcc007b02eb001ec27f4007b03cf001ec1f64007b098702384001600060005817b80016139a000582328001608ce000584a1800160d9200058495800160f4a000584198001611a60005823680016098a0005833d80016120a00058235800160cb2000583c1800160f520005835c80016093200058237800160f5a000581728001605c60005835b800160d6a0005825680016000a003d84f6800f6007a005180288015e057e005780258015e009a005780238015e00ae006180758018600b600618030801a600d2007f803f802060166008180768020600a6008180ef8020603ae008183268020608c600818040804060206010184ac8040608ba010183f7804060fd2010182308040612a2010183cf804060902010180808192a0207092b0081c234c0207046d0081c0b94020702e30081c1a3c020706870081c1d040ed1010181e98040608de010182328040608ce01018256804060f52010183f88040605ca010183d6804060f4a010182618040612d20101845280406113e010184a78040602ca01018451804060a52010181f28040607e2010183f28040602f6010180b9804060ac20101810580406052e01018300804060472010182bf8122a0103064d0040c1194010304670040c12b40103034d0040c2634010303650040c0d9c0103047d0040c25440103068f0040c1a94010303d30040c1da40103089f0040c02040203074d0080c1a040203094f0080c0594103900eb8232803ae08ce00eb8262803ae0cf600eb8482803ae08d600eb8028803ae008e00eb8025803ae05ee00eb84a1803ae0d9200eb801e803ae04ee00eb81ff803ae11a600eb8237803ae095a00eb83d4803ae0fe200eb8172803ae0f5a00eb83d2803ae098600eb81c9803ae072e00eb8238803ae087600eb84a5803ae052600eb8132803ae111200eb80ef803ae03ae00eb829b803ae0ff200eb814780d9a00af0465002bc119c00af04c5002bc19ec00af0905002bc11ac00af0051002bc012c00af003d002bc001400af0003002bc0bdc00af0943002bc1b2400af08d3002bc11bc00af00570075c19dc01d703930075c0e5c01d704710075c252c01d701df0075c075c05fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x230030c007c00c302f70030c1eb400c302e50030c12b400c309fd0030c266c00c304710030c0afc00c3094b0030c017c00c301df0030c0e4c127d002d8028800b60242002d808a800b6000a002d8232800b608ce002d8469800b608de002d84a1800b60d92002d8157800b605fa002d8354800b6002e002d800f800b6139e002d817b800b6139a002d8256800b60f52002d83f8800b605ca002d83d6800b60f4a002d8261800b6120a002d815c800b600aa002d802c800b61296002d842c800b600c2002d8019800b600d2002d84a8800b6005a007f84e58137200d306ab0034c117400d302ef0034c1c3400d302670034c17ac104d002d8030800b60066002d8419800b608ca002d8233800b60f4a) (ReplayFast.packedGroup 2 0xc304650030c119c00c309430030c1b2400c300050030c273c00c308d30030c20cc00c307830030c131400c3067b0030c241400c3046b0030c11b400c307a90030c1ae400c304990030c1e9400c306590030c273400c300030030c00b400c309ed0030c137400c300510030c046400c3046f0030c0abc00c302fd0030c1aa400c3))))
def a3 : List (Nat × Nat) := [(2,0x65f0e28240082020), (22,0xcbe1c507e8240082031), (30,0x1ac41fa0e406a033c1800ae050024010808003f81900a804f02080f006002e00f0070030010), (40,0xcbe1c50bf03f4120041), (43,0x32f87141fa0b705802bc120041), (48,0xcbe1c507e827c120041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1250012c0e5c004b07830012c1ea4004b04790012c0b94004b02e30012c1ae4004b02d50012c1e24004b05b30012c0b2c004b010b0012c03d4004b06230012c1c84004b04750012c1da4004b02c70012c10cc004b00a10012c1464004b07e10012c1154004b01990198400760006001d84698007608de001d811f800760f4a001d82328007608ce001d82568007612ce001d81cf80076098a001d833d80076120a001d823580076024a001d81cb800760f5a001d84ae800761066001d8236800760cb2001d83c1800760f52001d835c800760932001d81728007610c2001d848f8007613ca001d809080076118e001d8157800760572001d8364800760fe2001d84ff8007605a2001d84108007605aa001d82c1800760f12001d8413800760596001d846581462000707a50001c1194000704670001c20cc000708d30001c11b4000704c50001c19ec000709050001c11ac000706590001c1e0c000707a90001c1ae4000704990001c11e40007046f0001c1eb4000702e50001c12b4000709430001c1b24000704c30001c1fc4000709cd0001c0bdc00070003000ec0014003b02af000ec00b4003b0469000ec0074004b02b90012c0154004b00590012c2184004b01210012c048c004b0025001ec11c4007b03b3001ec00f4008b06a90022c27fc008b02d10022c2084008b02d50022c09c4008b05b30022c03d408e9003d8232800f608ce003d8262800f60cf6003d8016800f608d2003d8012800f608e2003d81d9800f61066003d8469800f608da003d83c1800f60f52003d835c800f6120a003d8235800f60932003d83d2800f60cb2003d84e6800f6000a003d800e800f600aa003d8430800f60246003d8090800f600b2003d8001800f605ca003d8171800f61182003d8468800f6118a003d831181da2004b08330012c234c004b046d0012c1e0c004b04650012c119c004b04c50012c1ea4004b06b90012c19ec004b09050012c11ac004b04990012c00b4004b04690012c1e94004b06590012c2734004b00050012c0074004b00550012c2184004b01230012c0464004b02b90012c0bdc004b046f0012c12b4004b09430012c1b24004b07f10012c0b94004b07ad0012c130c004b04790012c1254004b08650012c280c004b02d50012c09c4004b06470012c1aa4004b04750012c026c004b00f5029e4008612d2002184a88008612d600218422800860e7e00218288800861096002183158008604720021820981742003b0005000ec0abc003b02f7000ec234c003b046f000ec1194003b0467000ec12b4003b07a9000ec250c003b06c9000ec1fc4003b0905000ec1e94003b07ad000ec0074004300210012c00f4004b02bf0012c266c004b00350012c230c0f310021800e80086000a002181578008605ee002182328008608ce002184a1800860d92002184828008611a600218237800860f4a002183d680086095a002180ef8008603ae0021801080096057e002584cd80096118607988010c1eb4004308d30010c11bc0043001d0010c25a4004304650010c119c004304ad0010c1e94004309510010c0ab4004308330010c1e0c004304c50010c19ec004309050010c11ac0043046d0010c1ea4004306b90010c1264004306590010c2734004300030010c27b40043002d0010c11a4004300050010c0abc004302e50010c250c004306c90010c130c004309f90010c2184004309e50010c2764004304dd0010c0464004301170010c11c4004301fd0010c21bc0043005f0010c276c004302a90010c0de4004300f900224007608ca001d823380076098a001d833d80076005a001d823480076000a001d80018007605ee001d84e6800761286001d8364800760f4a001d84198007611a6001d823680076120a001d8235800760cb2001d83c1800760f52001d835c800760932001d8237800760f5a001d80288007603be001d80eb80076003a002184fc8008610c2002184f2800860d560021808c8008608e20021822e8008600be002185018008607260021835480086002e070c800ec0abc003b04c5000ec19ec003b046b000ec12b4003b004b000ec0134003b075d000ec1d7c003b06d9000ec0094003b0021000ec007400af06a9002bc0c5c00af0331002bc259c00af070b002bc0fc400af03cf002bc271c00af094f002bc09140dad0051800280146055e0051817b8014611a6005182378014608ca0051823380146095a005183d480146128600518364801460fe200518262801460cf6005184828014608d6005183d2801460f5a0051801e80146057e0051802580146009a0051801a801460eba005183af801460db20051842380146004a0051801080146003a0051835480146062e005181988014612ce005183858014607e2005181e780146138e005184a780146048a06d6801ec1194007b0467001ec1314007b067b001ec00b4007b0469001ec000c007b02f7001ec2734007b08d3001ec11bc007b04ad001ec1ea4007b0943001ec1b24007b07f1001ec0b94007b07ad001ec1e94007b04c3001ec20cc007b046d001ec2414007b046b001ec1964007b0783001ec1ae4007b0499001ec2184007b09e5001ec0464007b0123001ec11c4007b005f001ec1254007b0865001ec280c007b0385001ec0b54007b0647001ec1aa4007b009b024f400b6000a002d8157800b60006002d817b800b6139a002d8232800b608ce002d84a1800b60d92002d8495800b60f4a002d8419800b611a6002d8236800b6098a002d833d800b6120a002d8235800b60cb2002d83c1800b60f52002d835c800b60932002d8237800b60f5a002d84e7800b605fa002d8354800b6003e002d8011800b6002e002d8028800b60226002d8016800f613da003d826e800f600c2003d801e8015e12960057802b801a608e20069836c82792007b06b5001ec1adc007b07eb001ec117c007b0957001ec1aac007b045d001ec1314007b06b9001ec19ec007b046b001ec1264007b01df001ec075c007b070d001ec00f400d306d90034c26f4105d) (ReplayFast.packedGroup 4 0x4b04650012c119c004b04c50012c19ec004b09050012c11ac004b001d0012c0134004b004b0012c0afc004b00030012c234c004b046f0012c08fc004b07a50012c12b4004b09670012c0ecc004b039f0012c0b84004b01250012c0e5c004b07830012c1ea4004b08330012c1eb4004b02e50012c0b8c004b07df0012c1ae4004b07f10012c0094005b002d001ec0b44007b0821001ec0ae4007b01e1001ec078c007b01db001ec00f4008b00450028c192400a307690028c111400a308cb0028c1e2c00a305190028c02f400a3097901a64011607660045831180116018a004584ef80d7a007b0465001ec119c007b04c5001ec19ec007b0905001ec11ac007b004b001ec1934007b0463001ec0134007b039f001ec0494007b0397001ec000c007b02e5001ec0b8c007b08d3001ec0abc007b0199001ec066c007b0195001ec19dc007b0331001ec21f4007b0757001ec27dc007b0063001ec1714007b07bd03b4400b60f4a002d83c1800b61066002d8172800b605c6002d8232800b608ce002d835b800b60f6a002d83cb800b6099e002d84ff800b60cde002d8085800b60332002d80cd800b6032a002d831a800b60f3a002d83f5800b60132002d83b4800b6012204bc8012c1194004b04670012c1314004b067b0012c2414004b046b0012c0074004b004d0012c012c004b02bf0012c000c004b08d30012c11bc004b023f0012c1e94004b04ad0012c259c004b03b30012c0e7c004b))
def a4 : List (Nat × Nat) := [(1,0x32f8714120041), (14,0x32f87142f80e103e81e408203e), (16,0x3c81dc0d4068033c17c0ba05b028013e084), (18,0x65f0e285f02f00f107081f40f2041)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4710016c0494005b03970016c1e94005b08330016c1964005b07830016c1ea4005b06b90016c1264005b046f0016c1eb4005b02e50016c0b8c005b04ad0016c048c005b01070016c0414005b01090016c2324005b004f0016c0154005b08d70016c1b24005b04c30016c1fc4005b00250016c19bc005b00f70016c23cc005b05b50016c1924005b00dd0016c1114005b07550016c23a4005b05230016c182c089d002580428009601be0720800ec1194003b0467000ec1314003b067b000ec2414003b046b000ec11c4003b0125000ec0e5c003b08d3000ec11bc003b07ad000ec000c003b095d000ec1e94003b0833000ec11b4003b0659000ec1e0c003b07a9000ec1ae4003b0499000ec11e4003b02e5000ec0b8c003b04ad000ec259c003b023f000ec0074004b01230012c0424004b08c90012c1cb4004b02bf0012c0094005b00570016c00b400b3094d002cc016400c3094f0030c18fc00c300450030c037c00c304750030c03d40b69005980918016605c2005982328016608ce00598262801660d720059833d8016608d60059824c80166095a00598201801660cba0059807b801660b6a0059806e801660d7a005983aa8016605a60059803c801660412005982ee8016600b2006183b4801860c8e0061810f801860472006183f88018610b6006183598206200b306b9002cc131400b30691002cc025c00b30615002cc184c00b302b5002cc0aa40f4d003d8048800f6018a07968016c1194005b04670016c1314005b067b0016c2414005b046b0016c0124005b02bf0016c000c005b08d30016c11bc005b023f0016c1e94005b07830016c1ea4005b08330016c1ae4005b002d001ec0b6c007b00dd001ec037c007b0755001ec18fc007b0051001ec197c007b003d002cc06bc0ebd005180b18014602ce075e8016c0ed4005b03b30016c1194005b04670016c1314005b067b0016c2414005b046b0016c0494005b03970016c000c005b08d30016c11bc005b06230016c167c005b07210016c1924005b02d10016c0b1c005b09a90016c081c0a3d0025800e80096021200258091800960006002584698009608de0025811f8009608ca0025823380096098a0025833d8009608e2002581d980096120a0025823580096024a002581cb800960f06002583d4800960f5a0025835c80096004a002d84a6800b6005a005183aa8014601ba00518311801460b3e00518390801460c920051816880146058e005184d480146040e051e8016c1194005b04670016c20cc005b07830016c1e94005b04c50016c19ec005b09050016c11ac005b01250016c234c005b046d0016c1ea4005b06b90016c1264005b01230016c2324005b02bf0016c041c005b046f0016c1eb4005b00030016c2574005b02e50016c0b8c005b00590016c06b4005b085b0016c1eac005b092303a8400960f52002582378009608ca0025823380096095a002583f3800961066002583c1800960f4a00258262800960cf6002582358009608da0025835c8009609320025846480096057e0025811f8009612ce0025823880096076600258170800960f5a002584ae800960cb20025823c80096004a002d8211800b608ea002d807a800b60b6a002d806f800b60c7e002d8201800b60412002d811c800b6043e002d81e6800b6104e002d822a800b60aae08aa8012c1ae4004b04c50012c12b4004b07e30012c1d54004b02d30012c071c004b00dd0012c1154004b059f0012c127410b5001d80018007611a6001d823780076047e001d83d28007608ca001d823380076095a001d84b380076073e001d8262800760cf6001d84828007608d6001d823880076024a001d83d68007612ba001d8236800760f06001d83d4800760d72001d824c800761066001d823b80076003a0025815f80096008e00258012800b60242002d8016801460fe20051803080146059e005181d78014601ba00518028801a60fc600698453801a610ae00698320801a60c9200698110801a6047200698103801a6129a00698022801a600ae006980e38115200c3046f0030c119c00c304ad0030c1fc400c304c50030c19ec00c3046b0030c012400c3004b0030c0afc00c3023f0030c259c00c304710030c0ecc00c3039f0030c049400c3095d0030c11b400c306590030c1ae400c304990030c1f7c00c306bd0030c1d5400c3078b0030c03d400c306470030c16d400c302db0030c277c00c300df0030c18fc00c302090030c08e400c3021f0030c253400c300590030c018400d3003d0034c058c00d3016703af4018608de006180d780186034e006184dc80daa00b301ad02734015e057e005783ae8015e0f32005780ca8266a00a308d30028c11bc00a304650028c119c00a304ad0028c1ea400a3002d0028c1fc400a304c50028c19ec00a304710028c009400a301210028c241400a3046b0028c007400a300490028c011c00a302bf0028c000c00a3023f0028c1e9400a309670028c0e7c00a301250028c11b400a307830028c1ae400a304990028c20cc00a304770028c1eb400a302cf0028c037400a307e30028c229c00a3065d0028c190400a308690028c121c00a302210028c01cc00a306210028c0ac400a304e70028c00f400a3062b0028c253400a300450028c1d7400a307990028c06541335004580c082482007b02bf001ec20dc007b065f03af400b608ca002d8233800b6098a002d833d800b608e2002d8012800b60242002d83d2800b6095a002d8469800b608de002d84b3800b60766002d81cf800b605c2002d8482800b608d6002d8092800b608da002d83c1800b60f52002d835c800b60932002d8419800b605ca002d8171800b610b6002d82ab800b60e62002d8441800b6093a002d806e800b611d6002d8453800b60ed2002d8323800b60cba002d8160823d2004b03b30012c0e7c004b04650012c119c004b04c50012c19ec004b09050012c11ac004b01250012c0e5c004b07a90012c1ae4004b00250016c216c005b07310016c220c005b049d0016c0374099d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d1002cc016400c301210030c03cc00c300f10030c232400c308a70030c16d400c3004f0030c20a400c300f50030c0abc00c300550030c16ac00c308830030c11d400c308d70030c026c00c302cf0030c1b2400c307690030c191c00c304c30030c1fc400c302c10030c09bc00c309630030c14040a45005982328016608ce00598419801660f06005983d280166098a0059833d80166120a0059823580166073e005984688016607660059809280166072e005981728016605c600598012801660c4600598337801660ed20059807b81e72005b08d30016c11b4005b04650016c119c005b001d0016c1aa4005b08c10016c2414005b02e10016c156c005b039f0016c1314005b067b0016c11ac005b) (ReplayFast.packedGroup 2 0xec1194003b0467000ec1314003b067b000ec2414003b046b000ec11c4003b0125000ec000c003b07a5000ec20cc003b08d3000ec11b4003b0659000ec1e0c003b07a9000ec1ae4003b0499000ec11e4003b046f000ec1eb4003b02e5000ec0b8c003b04ad000ec0b84003b039f000ec0074005b06a90016c156c005b08c10016c00b400b3))))
def a5 : List (Nat × Nat) := [(14,0x65f0e283e00fa041), (18,0x5e00fe07d03c81840ae041), (30,0xbc02000fa07902480e0052019), (34,0x1d60db05f02ec11603a), (40,0x3f81ae0ae04b821c08203f), (43,0x3f81e40e106a033c1740ae048821008203f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5382368014e0cb2005383c18014e0f520053835c8014e0932005381728014e095a005382618014e0fe2005380308014e05720053842c8014e139200538029801fe05a2007f8354801fe0156007f8059801fe023a007f838f801fe0b3e007f8297801fe120e007f8458801fe0b6a007f831f801fe0cde007f81c5801fe071e007f816c801fe0116007f815f801fe0096007f8024801fe05be007f8201801fe0b82007f8324801fe088a007f810c801fe0a4e007f80a5801fe0a5a007f831c801fe068e007f84d680d2200c302af0030c119400c304670030c131400c3067b0030c007400c304690030c241400c3046b0030c11c400c301250030c0e5c00c300030030c1e9400c308330030c234c00c3046d0030c196400c307830030c1ea400c306b90030c126400c3046f0030c21ac00c3004b0030c013400c3007f0030c1aa400c301990030c065400c309c90030c0184010301db0040c0b7c010303310040c16d40103039d0040c04640ced007f8469801fe08de007f8232801fe08ce007f8256801fe0f52007f83f8801fe05ca007f83d6801fe0f4a007f8261801fe055e007f8016801fe098a007f833d801fe003a007f8234801fe120a007f8235801fe08e2007f8092801fe072e007f8001801fe1066007f8236801fe0cb2007f8171801fe1182007f8027801fe0166007f802d801fe0716007f8174801fe0c46007f82cf801fe0b6e007f81d0801fe0c92007f8168801fe058e007f831f801fe10b2007f8101801fe02aa051e8030c119400c304670030c131400c3067b0030c241400c3046b0030c011c00c302bf0030c234c00c3046f0030c12b400c307a90030c1fc400c302e50030c1eb400c307a50030c130c00c300030030c257400c309670030c065400c309c90030c0a5c00c307030030c078400c301db0030c209c00c300570030c1d7c00c308ff0030c0ff400c303d30030c08e400c3062900fb400b608ca002d8233800b6098a002d833d800b6003a002d8234800b6120a002d8235800b608e2002d8092800b6072e002d8001800b60f4a002d8419800b611a6002d8236800b60cb2002d83c1800b60f52002d835c800b60932002d8237800b601da002d8090800b601e6002d8077800b61162002d82da800b60096002d8026800b6005a006183548018600aa00618030801fe032a007f803f802060d92008184e4802060572008180f08020603b60081802d8020607360352803fc119400ff0467003fc131400ff067b003fc241400ff046b003fc013400ff07ff003fc011c00ff004b003fc0afc00ff001d003fc11a400ff0471003fc049400ff08d3003fc11bc00ff07ad003fc000c00ff095d003fc11b400ff0783003fc1ea400ff06b9003fc126400ff0479003fc0b9400ff02e3003fc12b400ff0923003fc22dc00ff007f0040c0b04010300bf0040c136c010308270040c1644010305930040c24c4010302550040c0ae4010303b10040c192c010308830040c11d4010309910040c0b3c010306cb0040c202c06a5007f8232801fe08ce007f8262801fe0cf6007f8482801fe08d6007f8092801fe11a6007f8236801fe0f06007f83d4801fe0d72007f824c801fe05c6007f8172801fe1246007f845b801fe009a007f83ff801fe0092007f8023801fe0096007f815f801fe08de007f83d6801fe0006007f84ae801fe0f4a007f8256801fe0c92007f83b4801fe088a007f83d7801fe0572007f801d801fe1262007f8325801fe1322007f81a6801fe0ebe007f81a9801fe0976007f81e8801fe07de007f81e9801fe0cc2007f8424825d200c3023f0030c1e9400c304650030c119c00c304ad0030c259c00c307ad0030c257400c307a90030c0b9400c302e30030c1ae400c304c50030c0bf400c306630030c216c00c302c70030c018400ff0649003fc1da400ff0765003fc0ae40f5d006181718018605ca0061849180186017e006182c8801860b260061815c8018607620061828e8018611060061814e8018600e205b8802ac119400ab0467002ac131400ab067b002ac007400ab0469002ac241400ab046b002ac11c400ab0125002ac234c00ab046d002ac1e0c00ab07a9002ac1ae400ab0499002ac11bc00ab02e5002ac0b8c00ab02af002ac015400c302fd0030c216c00c309230030c1ebc00c305910030c02fc0ed1002d8232800b608ce002d8262800b60cf6002d8482800b608d6002d8238800b6024a002d83d2800b61066002d8469800b608da002d832c800b60f06002d83d4800b60d72002d824c800b60242002d82da800b605be002d8458800b60092002d8026800b60096002d815f800b601e2002d8079800b6003a002d8234800b608de002d83d6800b60006002d84ae800b608f2002d823b800b605ca002d8171800b6095a002d8460800b6009e002d8157800b600aa002d800f800b60046002d845c800b60d92002d8261800b60fe2002d8016801860c92006182228018600d20061802c80186129e00618320801860406006181d38018601f6006182d58018608ea006181638018604da00618030801fe044a007f811c801fe0a96007f84a8801fe0392075c8030c0afc00c3095d0030c253400c309a90030c014400c304b10030c240c00c3096b03ab4016605460059802c8018600c2094c8034c076c135d0061815780186057e006183268018608c600618030801a60eba006984cd81e6200c302af0030c0afc00c303fd0030c230c00c301810030c26c40ebd0059815780166057e005984ae801660546005981da80166025e0059828e801660962005980ed801660802005984b5801660c9a005983ae801660ebe005982318016602f209b08016c0b94005b07a90016c1eb4005b07a50016c130c005b08c10016c03c4005b04650016c119c005b04c50016c19ec005b04690016c20cc005b04770016c0b04005b043d0016c022c005b08270016c16ac005b02750016c0e9c005b06410016c21a4005b05b10016c1f6c005b006f0016c028c005b01430016c1874005b05f10016c0a6c1299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x465003fc119c00ff04c5003fc014c00ff085b003fc00ec00ff0037003fc00fc00ff02b9003fc0b8c00ff02e5003fc234c00ff046d003fc248c00ff02af003fc00b400ff067b003fc007400ff0469003fc241400ff046b003fc11c400ff0125003fc0e5c00ff046f003fc1eb400ff0003003fc257400ff07a5003fc20cc00ff0659003fc1e0c00ff07a9003fc1ae400ff0499003fc11e400ff0477003fc12b400ff06a9003fc157400ff004f003fc02cc00ff00a9003fc047400ff0907003fc22c400ff05b5003fc0afc00ff0049003fc0b7c00ff0061003fc01fc010303fd0040c0204013303d9004cc0f54013303dd004cc0f4c0133057b004cc13540133036b004cc0d9401330813004cc209c0133026304d34020607fa0081816f80206098a0081833d8020608e20081835c8020603ea008180fb8020601020099807d8026608ea0099824e802660866009983bd8167a010304c50040c19ec010304710040c1904010308290040c106c0103043f0040c0b640ae1007f8157801fe072e007f81b3801fe06da007f83ae801fe0f32007f81f7801fe0322007f8194801fe1102007f8047801fe09d2007f8297801fe053a007f816881e3a00c307e70030c00d400c309b70030c263c06dd005381578014e005a005382328014e08ce005382628014e0cf60053800e8014e08d2005384828014e08d6005382388014e024a005381cb8014e11a6005382378014e0f5a005380018014e12ba005383d28014e1066) (ReplayFast.packedGroup 0 0xff))))
def a6 : List (Nat × Nat) := [(22,0xcbe1c50bc83e00ec041), (41,0x197c38a0f807882840ec041), (42,0x32f87142e00f8070810407e021), (44,0x1fc0fd07903c41b60d4068033c1980c9057024410806102080fc05c021), (48,0x3c81c80cf05f02c015e08e04200e806c02c), (52,0x7883b81a00be0578280122084), (63,0x32f87141f00e005081d8082031)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e3005ec04dc017b012f005ec0c5c017b045b005ec008c017b0909005ec02a40efd002184618008613360020805cc0d34017308c301b340296024a00a581cb802960cb200a58262802960d7200a5824c80296095a00a5831180296011600a581c5802960a5e00a584f68029613ca00a5806280296057e00a5802580296009a00a581a680296133603648048c21640123051d0048c0b44012302190048c14bc0123008b03244015600a6005580168015608ca0055823380156098a0055833d80156120a005582358015608e20055809280156072e005584698015608de005583d6801560006005584ae801560f4a005584198015608da0055832c801560f06005583d4801560d720055824c8015605ca005582568015600aa0091815c80246007e0091801b802460076009184df8024600ae009181af802460c76009183f380246012200a5811e80296094e00a582c2802960a3a00a584d780296100a00a584d480296057e00a5809f802960b3600a583fd80296023200a581ce802960032005c8048c1eb40123095d0048c1924012308270048c02fc0123023b0048c25940123052f0048c02441009007f80ff8264200af07ad002bc265400af09a304134015605c6005581728015611a6005582368015612460055816b8015600a6005580168015608ca0055823380156098a0055833d80156003a0055823480156120a005582358015608e20055809280156072e00558237801560f5a005580018015612ba005583d28015610660055832c801560f06005583d4801560d720055824c80156095a0055803f8015600aa005783548015e0aba0057845c8015e003e005780118015e002e0057808f8015e01a60057806c8015e01b6005784588015e0b6a0057815f8015e008e005780248015e05be0057802b802960e3e00a582cf802960a5e00a5831f802960cde00a5816c80296011600a58052802e6080600b981d5802e60c9200b983b4802e6088a00b9811e802e6017200bd8319802f60a6e00bd8296802f605aa00bd84b5802f60b3a00bd8150802f60a3600bd814e802f6097600bd809b802f60dda0312805cc0ff401730401005cc0cd40173099b01a44015e05be0057816b8015e0aba005782328015e08ce005783548015e05c6005781728015e08da005784918015e098a0057833d8015e08e2005783d28015e1066005782358015e0cb2005783d48015e0d720057805f8015e093a005783248015e05a60057807d8015e088a005784148015e087e005782d58015e05b2005781658015e0c66005782758015e07fe04ee802ac01fc00ab02e3002ac0b9400ab08d3002ac11b400ab0923002ac0b5c00ab0053002ac00b400ab0465002ac119c00ab04c5002ac19ec00ab001d002ac11a400ab0905002ac11ac00ab0471002ac049400ab0397002ac11bc00ab07ad002ac000c00ab095d002ac1e9400ab0833002ac196400ab0783002ac1ea400ab06b9002ac126400ab04ad002ac259c00ab023f002ac198c00ab02c7002ac1d3c00ab043f002ac14bc00ab02d3002ac0e2c00ab038d002ac0b6400ab00bf002ac030400ab09e5002ac192400ab0769002ac011c00ab0055002bc111400af08af002bc1d9400af0217002bc031c00af011f002bc096c00af051b002bc16d400af02a1002bc053400af02df002bc1d2c00af04ef002bc14e400af03fd002bc015c017301d901b1401fe00a6007f8016801fe08ca007f8233801fe098a007f833d801fe003a007f8234801fe120a007f8235801fe08e2007f8092801fe072e007f8001801fe0f4a007f8419801fe11a6007f8236801fe0cb2007f83c1801fe0f52007f835c801fe0932007f8237801fe05ca007f8171801fe095a007f8050801fe0d52007f84b3801fe047e007f8331801fe058e007f821f801fe0a5e007f81c5801fe017e007f833b801fe0ed2007f806b81eba00a704650029c119c00a704c50029c19ec00a709050029c11ac00a704710029c049400a703970029c234c00a7046f0029c1eb400a700030029c257400a707a50029c20cc00a7046d0029c196400a707830029c1ea400a706b90029c126400a702e50029c0b8c00a704ad0029c0abc00a70053003fc216c00ff0923003fc01fc017309e9005cc21ac017302bf005cc012c0173004d005cc011c017300a1005cc1aa401730199005cc066c01730195005cc028c01730099005cc0754017300b7005cc0cbc0173091d018a402de08ca00b78233802de098a00b7833d802de120a00b78235802de024a00b781cb802de11a600b78236802de0f0600b783d4802de0d7200b7824c802de05ca00b78171802de073600b78494802de01ae06768051c1934014704630051c1c440147091d018b4028605c600a1817280286124600a182328028608ce00a18262802860cf600a1823880286106600a180278028601b608b8804cc1f9c013309b7004cc11340133096f004cc263c01330061004cc0ac401330369004cc0ddc013300c10431401fe08ca007f8233801fe098a007f8029801fe10b6007f8157801fe005a007f833d801fe120a007f8235801fe08e2007f8092801fe072e007f8001801fe0f4a007f8419801fe11a6007f8236801fe0cb2007f83c1801fe0f52007f835c801fe0932007f8237801fe0f5a007f8172801fe095a007f815c801fe007e007f801b801fe0076007f803f80266047e009980cc802660336009980ca802660102009982cd802660f1a00998086802660712009981c5802660732009981ce802660c46009982cf802660b6e009983fd802660982009983248026605a20099805c80266058e00998222802660eaa00998102802660a3e0099814e802660976009984d480266025e009980a7802660c760099819c8026606120099823e80266067a0099838680266037a009984118026603f6009982c380266001a064e8040c2574010302bf0040c0134010300470040c0124010300610040c015c0103034d0040c1d7c010303530040c0f44010303ef0040c0f4c010305fd0040c21241299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x59815c8016603c6005980ed80166014a0059832480166088a00598171801660ed2005980f080166072e0059832c801660d720059824c8016608ee005982db801660716005981c780166071a005984f280166057e0059802580166009a0059802380166017200598263801660042005984fb8016601960059805e801660a3600598150801660b46005980358016602220059802d801660b6a0059802c8030601f60640805ec1194017b0467005ec1ad4017b064d005ec118c017b06b7005ec1fa4017b045d005ec2564017b08d3005ec11b4017b08c1005ec1314017b067b005ec2414017b046b005ec0494017b0397005ec000c017b092b005ec1e94017b0833005ec1964017b07ad005ec0b94017b) (ReplayFast.packedGroup 2 0x16608ca005982338016611a6005983d6801661066005983d4801660f06005983d28016608da0059823780166098a0059833d80166120a005982358016608e2005980168016600a60059800e8016608d20059802a801660d920059817e801660d5200598172801660006005984ae80166024a0059826180166095a005983f8801660122))))
def a7 : List (Nat × Nat) := [(16,0xf207703501a00cf05f028013e084), (41,0xcbe1c507c02840ec041), (42,0xcbe1c507c01d80e2041), (43,0x197c38a0cf05802b4140091), (44,0x197c38a0f803b01a40b0041), (63,0x79039019e0bb05802bc13e084), (64,0x7f03c81c80e106a033c16009e04882100fe04101f80b8058028), (72,0x197c2f00fd07883b81a00c5058028012208e04001e40ec061), (76,0xf2072033c17c0b0057823810808003c81c40dc05001d00e006c030), (80,0x197c38a0f804001c40dc06102f013c060020), (81,0x65f0e282b813c09c04c01e40e204101800b804001e), (82,0x35885e01c80d4067830015c0a805002100fe07903b01900c20540278124082030), (91,0x32f87140f207102080c005a020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc583d4803160f0600c583d280316098a00c5833d8031608e200c584698031608da00c584828031608d600c5823780316000600c580528031600b200c5845980316023e00c5808e80316003a00c5823480316024a00c5832c803160d7200c5824c803160f5a00c581728031605c600c5825680316118200c5802780316003e00c5801180316002e00c5805e80316018200c5804580316116e00c583f38031600d206c8805ec1e94017b07a9005ec1eb4017b02e5005ec1194017b0467005ec1314017b0963005ec26fc017b085b005ec0ae41171008b82628022e0cf6008b82388022e011600bd8236802f6116600bd8090802f6023e00bd8092802f6072e00bd835c802f6093200bd8237802f6017a00c5836480316137200c5806080316018a00cb82d08032e071600cb84f28032e007200cb801980d4a018303130060c0cb4018303cf03ea402f6116e00bd805f802f60b86034c8052c08f4014b023b04134016608ca0059823380166098a0059833d80166120a0059823580166009a00598025801661066005983d28016608e2005980168016601be0059831f801660f52005983c1801660d720059806e801660eaa005980708016605b60059800e8016608d2005980928016611a600598236801660cb20059824c8016608de005982568016600b200a583f8802960fce00a5811b80296085600a5842d802960eba00a583af80296106e00a581e980296081600a580af802960c4a00a58331802960eae00a581a6802960d5200a5801180296007e00a0802cc119400b30467002cc131400b3067b002cc241400b3046b002cc013400b308d3002cc11b400b30783002cc11c400b3002d002cc037400b306bd002cc20cc00b300df002cc19bc00b30079002cc1e9400b3063f002cc11bc00b307a9002cc1ae400b30755002cc082400b306e9002cc038400b302db002cc007400b30469002cc049400b30397002cc1eb400b30003002cc257400b30659002cc126400b302e5002cc0b8c00b300590052c01a4014b09af0052c216c014b02b90052c0764014b09230052c0244014b06a90052c22e4014b00a10052c0364014b00f30052c008c014b00a5005ec0b04017b0769005ec031c017b0093005ec24bc017b059d005ec0ad4017b02a1005ec12d4017b051b005ec06ac017b0137018c4029608ca00a5823380296098a00a5842d802960cf600a58238802960c9200a5828280296017e00a58394802960a9e00a581c680296056200a580d58029610c6034e8048c0824012307a50048c1ea4012307ad0048c1194012304670048c12b4012309670048c01540123096d0048c209c012305050048c087c0123054f0048c06b41299005982328016608ce00598262801660cf6005984828016608d60059802680166009600598419801660f4a0059823880166005a0059806f801660c7e005984698016608de005983d4801660f060059835c8016601ba005983aa801660412005980708016605b60059800e8016608d2005983d6801660006005984ae801660d6e00598326801660eba005983af8016608c6005981e9801660fd2005984e9801660c4a0059825f80166069a0059802c802460c9200918042802460d520091817e80246120200918282802460996009181dc8153a010b04650042c119c010b04c50042c19ec010b09050042c11ac010b01250042c1e94010b08330042c234c010b046d0042c1964010b08c10042c008c0e91005982328016608ce005983d28016611a60059823780166098a0059833d8016608e20059800e8016608d2005984828016608d600598026801660d6e00598025801660c9a00598231801660fd200598419801660ebe005980168016601c2005983ae8016607a6005984e980166097e00598029801660f52005983c1801660d720059806e801660eaa0059816d801660c4a005981a68016607fa005980238016608da0059835e8016601be005983378016600f20059831f801660dd2005980928016600060059832c801660932005981728016605c600598256801660582005983b48016600aa0059835480166118200598049801660b56005983078016601b60059815480166116e005980fc801660d920059815a8016604ba005983088016610b2005980658016603c20352802ac259c00ab024103314014e095a005381638014e011e005383548014e12ce06628016c1194005b04670016c1314005b067b0016c0074005b04690016c2414005b046b0016c11c4005b01250016c0e5c005b08d30016c11bc005b07ad0016c000c005b095d0016c1e94005b08330016c11b4005b06590016c1e0c005b07a90016c1ae4005b04990016c0b94005b04ad0016c00b400a70053002ac015400b306c9002cc130c00b307f1002cc0bf400b306a9002cc024400b302b9002cc078c00b301db002cc029400b30649002cc0164010b059f0042c14bc010b071f0042c0e2c010b02c70042c023c010b063f0042c27b4010b09e50042c0afc010b004b0042c0134010b00210042c0d64010b03170042c04dc010b015f04814016605ca005981718016608ca005982338016611a6005983d6801661066005983d4801660f06005983d28016608da0059823780166098a0059833d80166120a005982358016608e2005980168016600a60059800e8016608d20059802a801660d920059817e801660d52005980018016612ba0059809280166098600598256801660fe200598048801660572005980f18016603b600598052801660ed2005983248016603c20059846080166072e0059832c801660d720059824c8016605a20059802c80216058e0085804780216010a00bd8414802f60c7e00bd8049802f6040600bd828f802f6026e00bd84d4802f6017200bd84a8802f6004200bd811c802f6057e00bd81e5802f613ca00bd8437802f60a1e00bd81bd802f6073600bd8192802f6054e06f2805cc1aa4017304c5005cc19ec0173046b005cc049401730659005cc1d5c017309e5005cc172c0173039b005cc005c0d7d) (ReplayFast.packedGroup 4 0xb30833002cc119400b30467002cc1e9400b304c5002cc19ec00b30471002cc241400b3046b002cc00b400b300df002cc18fc00b308d3002cc11bc00b307a9002cc1e0c00b306b9002cc037400b30755002cc082400b3066f002cc1af400b306e9002cc007400b30469002cc049400b30003002cc029400b3046d002cc196400b30499002cc1eb400b302e5002cc0b8c00b304ad002cc0164017f08b3005fc0474017f00bf0065c0b04019700550065c1da4019706a90065c024c019708c10065c16ac019707c30065c0b1c019700e90065c0314019706c90065c1fc4019700690065c0974019708590065c147c019702b90065c078401970137005c40316018e04d2805fc1194017f0467005fc20cc017f07a9005fc1e0c017f07a5005fc1314017f067b005fc11c4017f08d3005fc11b4017f0905005fc11ac017f046f005fc000c017f00a5005fc0164017f08b3005fc0484017f011f005fc0464017f002d005fc037c017f063f005fc0074017f0469005fc0494017f0397005fc1ae4017f0499005fc1eb4017f02e5005fc0b8c017f04ad005fc1924017f00c5005fc1aa4017f0967005fc0bf4017f0663005fc216c017f02c7005fc0914017f0923005fc22dc017f0927005fc02fc019704db0065c0ae4019705a10065c26fc019700570065c0e2c0197034b0065c0c7401970015002e40316104e00c583248031608ca00c58233803161066))
def a8 : List (Nat × Nat) := [(22,0x65f0e283e00ec041), (41,0x6b107e83501a00cf05001e40b2019), (42,0xfd07903841ae0d4068033c1920a0), (44,0x197c38a0f805f028013c041), (66,0x32f87140f20610248104052019), (69,0x6b10e283f41f00e406a03341800ae054028013c09104201fc0c806102a014009204101f0078038018), (72,0x197c38a0fd07c03d81e00ee07383841ae0d006782bc1500a0), (82,0x65f0e2834419e091), (92,0x1ac41fc0e407003501800ae056027813007903201700a80500278104060018), (94,0x32f87142e00cf06682a414009104001e40dc061), (96,0x1fa0cd054028013c0910140078038018), (98,0x2000fe07a03881b80d606802f014009a03e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81005cc1f9c017308b3005cc00d401730119005cc221c01730907005cc0e740173033d005cc25f406750099804580266056e009981718026605ca009984698026608da009984918026600b2009981578026608ca0099823380266098a0099833d80266120a009982358026608e200998092802660006009983c1802660f520099835c80266093200998237802660f4a009983d680266095a0099848a80266013200b9845b8020200bb04c5002ec19ec00bb046b002ec049400bb0397002ec12b400bb003f002ec214400bb0081002ec0e7400bb08b3002ec046400b90091804580246056e009181718024605ca009184698024608da009184918024600b20091800180246033200918157802461066009182328024608ce009183d280246098a0091833d8024608e2009184828024608d6009180168024601be0091831f8024608de009183d4802460f060091835c8024601ba009183aa8024604120091835e8024605a6009180708024605b60091800e8024608d20091809280246072e009183d680246095a009181598024607a2009180408024611660091848a8024602320091801b80246120e0091802e80246073a009183fd8024608c200918048802e60cae00b981a3802e607de00b982fe802e612e605f88048c1e94012304650048c119c012304ad0048c259c012307830048c1314012307a90048c11e4012306b90048c1f9c012301a10048c23940fe90081802580202011702e30045c0b94011708d30045c11b4011709230045c0164011700030045c0664011702af0045c1194011704670045c1314011707a90045c1e0c011706b90045c19ec011704710045c24140117046b0045c00b4011700dd0045c1d54011700e10045c0b6c011701250045c12640117046f0045c1e94011708330045c1eb4011704ad0045c022c012302b30048c0244017300b9005ec2454017b0929005ec012c010100b98159802e6098a00b9833d802e608d600b98092802e6072e00b98256802e6006e00b9801d802e6010200b98459802e6023200b98483802e600ba00b981ce802e6068600b981a0802e6067e00b981e9802e603f606248048c1194012304670048c13140123067b0048c24140123046b0048c11c4012301250048c000c012308d30048c11bc0123046d0048c1e94012307830048c1ea4012308330048c1eb4012304ad0048c047c012300990048c22c4012300370048c00ec0101008b802c8022e0006008b80cc8022e055e008b82328022e08ce008b82628022e0cf6008b82388022e120a008b82358022e005a008b806f8022e1256008b84698022e08de008b82368022e0f4a008b83c18022e0f52008b84198022e0f5a008b80488022e0132008b801f8022a01330465004cc119c013304c5004cc19ec01330905004cc11ac01330833004cc1ea401330783004cc1e9401330471004cc0494013308d3004cc11b40133011f004cc22c40133004b004cc0afc0133002d004cc1ba4013306b9004cc12640133081f004cc0e5c01330059004cc0abc013300d7004cc241c013302e3004cc0b9401330923004cc000c0133019b004cc0664013300e1004cc11bc013307ad004cc2574013304ad004cc02640145009181718024605ca009184698024608da009184918024600b200918001802460332009181578024608ca0091823380246098a0091833d8024608e2009184828024608d6009180168024601be00918092802461256009183c1802460f520091835c80246093200918237802460f4a00918419802460f5a0091825680246116e0091804580246122a0091849480246009600808045c13140117067b0045c11ac011704ad0045c00dc0117003b0045c02040117063b0045c0d2c011703370045c22cc011708bd0045c043c1035005984198016608ca00598233801660f4a00598262801660cf60059823880166120a0059823580166005a0059806f801660c7e005983d4801660f060059835c8016601ba005983aa8016605b60059800e8016608d2005980928016611a600598237801660006005980528016608da0059824c801660f5a005981728016605c6005982568016600b2008b815f8022e1166008b808f8022e0116009183548024605fa0091802a8024610b6009183248024612460091845b80246124e0091826d8024605720091801b80246137e0091802b8024606be009183f380242011704650045c119c011708330045c1ea4011707830045c1e94011704c50045c19ec011704710045c234c0117046d0045c24140117046b0045c0164011702bf0045c22cc0117011f0045c0474011701250045c000c011706590045c1ae4011704990045c11bc011707ad0045c0b94011702e30045c23040117004f0045c005c0117008b005cc216c017308b7005cc22e4017302b9005cc00ec017309bf005cc015c0695008b81718022e05ca008b84198022e11a6008b82368022e0f4a008b82328022e08ce008b82628022e0cf6008b84828022e08d6008b832c8022e08e2008b80928022e1182008b83d48022e0f06008b802c8022e057e008b84598022e023a008b80278022e002e008b80118022e003e008b808f8022e0d72008b80168022e01ba008b83aa8022e003a008b82348022e08de008b80018022e014a008b83d68022e12ba008b824c8022e095a008b83f88022e0172008b81608022e104e008b805e8022e1372008b8045802fe03b600bf842c802fe132e00bf80a181e4a017308d3005cc11bc01730465005cc119c017304ad005cc1ea4017307f1005cc0b8c017302e5005cc20cc0173046d005cc1e94017304c5005cc19ec01730905005cc11ac01730659005cc11c401730125005cc23040173004f005cc008c017302cd005cc00b4017300df005cc18fc01730783005cc1ae4017300dd005cc1d5401730209005cc19bc0173001d005cc11a401730003005cc029401730649005cc1da40173025d005cc024c01730859005cc16ac017302b9005cc0784017301db005cc0b1c017300b9005fc04dc0a3d) (ReplayFast.packedGroup 3 0x9181e58175a011701250045c22cc0117011902254017600b2005d8001801760336005d80cc80176055e005d82328017608ce005d8262801760cf6005d823880176120a005d82358017611a6005d82368017605ca005d8171801761246005d802e8022e0572008b848a8022e016e008b80258022e009a008b80518022e03aa008b818a8022e123a032e802ec016400bb0003002ec066400bb02af002ec119400bb0467002ec131400bb067b002ec11c400bb0905002ec11ac00bb002d002ec038400bb0125002ec0e5c00bb08d3002ec11bc00bb046d002ec1e9400bb0783002ec1ea400bb0833002ec1eb400bb02e5002ec12b400bb008b002ec0adc00bb0091002ec026400bb003f002ec01740173))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d83c1801760d72005d806e801760eaa005d810480176003a005d8234801760006005d8052801760f5a005d84ae8017608da005d82568017612ce005d80cc8017600ba00918364802460fe2009184e48024604720091815c8024603c2009180ed802460c520091804580246057e00918023802460eba009183af8024607fa009181e98024603f2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5d84198017608ca005d8233801760f4a005d8262801760cf6005d823880176120a005d823580176005a005d806f801760c7e005d82018017611a6005d8237801760f52) (ReplayFast.packedGroup 0 0x5d802c80176055e))))))
def a9 : List (Nat × Nat) := [(44,0xcbe1c507c028013c041), (46,0xcbe1c507c038413c041), (64,0x3f81e40e4070835019e0b004f024410807f02080fc058028), (69,0x6b1072035018007f03c81900a804f02080f8060020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8580528021608da0085832c802160f06008583d4802160d720085824c802160f5a008580c58021602ca008582058021602b2008580108021612d600858327802160cc6008583f88021608c6008583548021610b60085843a8028200bb004f002ec0ae400bb08d3002ec11bc00bb0465002ec119c00bb04ad002ec1e9400bb0059002ec254400bb0833002ec131400bb067b002ec11c400bb0905002ec11ac00bb002d002ec037c00bb063f002ec038400bb001d002ec11a400bb0125002ec000c00bb00a5002ec1eb400bb095d002ec11b400bb0783002ec1ea400bb06b9002ec126400bb050d002ec21bc00bb050f002ec0afc00bb040b002ec056400bb08b3002ec022c00bb09e5002ec198c00bb011f002ec0e6c00bb06a9002ec22e400bb0023002ec1b2400bb01e101924013e11a6004f82378013e08ca004f82338013e095a004f83d28013e00b2004f84a88013e0f06004f82628013e0cf6004f82388013e120a004f82358013e005a004f806e8013e0d7a004f81698013e1066004f806f8013e0c7e004f83d48013e0d72004f83aa8013e01c2004f816d8013e003a004f82348013e024a004f80018013e014a004f83d68013e12ba004f82368013e0cb2004f81728013e05c6004f802e8013e010a004f80478013e114a004f84cb8013e057e004f80fe8013e030a004f84598013e0c9e004f82878013e023a004f82318013e02c6004f82058013e02b2004f84a68013e0cc6004f809f8013e0d52004f84608013e10ea004e8047c234c011f046f0047c1194011f04670047c12b4011f07a50047c0164011f09510047c11b4011f07830047c1314011f067b0047c11c4011f09050047c11ac011f002d0047c0374011f06bd0047c20cc011f00df0047c19bc011f00790047c18fc011f07a90047c1ae4011f07550047c0824011f06e90047c0384011f02db0047c0494011f03970047c1eb4011f00030047c2574011f06590047c0b94011f02e30047c0abc011f01950047c0644011f018d0047c1aa4011f08c10047c013c011f011d0047c22c4011f02bf0047c012c011f00910047c14a4011f02a70047c0594011f03270047c0d14011f008f004ac0dd40d11009182328024608ce00918354802460552009180c3802460c1e009182b4802460126009183bb80246058207688042c234c010b046f0042c2414010b00030042c1194010b04670042c1314010b067b0042c0074010b04690042c00b4010b02db0042c1ea4010b07830042c1ae4010b04710042c11ac010b00dd0042c1d54010b08330042c1e94010b00df0042c18fc010b06bd0042c0b4c010b00590042c0174010b04ad0042c2544010b046d0042c19bc010b00790042c100c010b06e90042c0494010b03970042c0294010b07ad0042c2574010b06590042c0b94010b02e30042c021401230091004ac0abc012b0195004ac0634012b06a9004ac2304012b004f004ac02cc012b011d004ac241c012b08b1004ac012c012b0799004ac0d1c012b0165004ac025401330529004cc0aa40c1d009184ae8024612d60091839f802460bf605de8042c234c010b046f0042c2414010b00030042c1194010b04670042c1314010b067b0042c0074010b04690042c00b4010b02db0042c1ea4010b07830042c1ae4010b04710042c11ac010b00dd0042c1d54010b08330042c1e94010b00df0042c18fc010b06bd0042c0b4c010b00590042c0174010b04ad0042c2544010b04030042c0824010b01250042c0294010b07ad0042c2574010b046d0042c1964010b02e50042c0b8c010b02bf0042c15b4010b08b30042c05a4010b011d0042c15a4010b00910042c021401330239004cc1fc40133085b004cc248c013300990051c17ec10dd009982328026608ce0099815780266032a0099802781aa2012307ad0048c2534012301af0048c142c0123012b0048c26a4012308270048c1ddc012307c10048c0654012305df04374017608ca005d823380176095a005d83d28017612a2005d8201801760412005d8052801760f5a005d84ae801760f52005d8172801760fce005d803f8017612da005d82ed8017600ba0091804280246129a0091824580246035a0091811580246045200918113802460a9e0091847d81e4a010b04650042c119c010b04ad0042c1e94010b09510042c0294010b07ad0042c2574010b02e50042c087c010b03c70042c209c010b09b50042c149c010b02170042c06240ad1005d83f380176096e005d801a80176079a04ec802cc119400b30467002cc131400b3067b002cc241400b3046b002cc1e0c00b30471002cc20cc00b307a5002cc00b400b306e9002cc038400b30125002cc0e5c00b308d3002cc11bc00b307ad002cc000c00b3095d002cc11b400b30659002cc1ea400b306b9002cc126400b302e5002cc0b8c00b304ad002cc016400bb02af002ec0174010b06a90042c2304010b004f0042c02cc010b011d0042c036c010b09070042c22c4010b081f0042c0afc010b00910042c0214013307e7004cc2644013309b701ae4021608ca0085823380216098a0085833d8021608e20085802c80216055e0085802e802160d52008581718021605ca008584198021611a600858236802160f4a008584828021608d60085832c80216024a0085846080216009e008580598021601b6008583d4802160f060085808e802161162008580488021600960085815f80216005a00858374802160d720085824c80216103e0085806e802160eaa008580708021605b60085800e8021608d2008582378021600060085805280216095a008583ae802160ebe008583268021607a6008582318021613a600858312802160e26008581a680216010a0099845b802660c92009983648026604ba009983f882162012304650048c119c012304c50048c19ec012309050048c11ac012301250048c0e5c012300030048c234c0123046d0048c1e0c012307a90048c1ae4012304990048c0ae4012308b90048c016c012306c90048c0e6c012301e10048c076c13ed) (ReplayFast.packedGroup 3 0x8b82888022e057e008b80c28022e1166008b84f28022e0bb6008b808f8022e0c2e008b815e8022e0732008b81cd8022e073a008b804580246059a0091817e80246124e085a8045c0b2c011702b90045c1194011704670045c13140117067b0045c11c40117046d0045c1e0c011707a90045c1ae40117046b0045c1264011706a90045c18cc011708b90045c024c011703ed0045c1b24011706470045c1f54011701e101a14021600ba00858027802160572008584698021608de008582328021608ce00858256802160f4a0085802c8021612a20085841980216098a0085833d8021608e2008584828021608d6008580168021601be0085831f8021601c20085800e8021608d200858092802160006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d83d28007600b2001d84a88007608da001d83c180076098a001d833d8007608e2001d84828007608d6001d80168007601ba001d835e800761066001d806f800760cde001d803c800760c7e001d82018007605a6001d837480076003a005d823480176024a005d83d6801760006005d84ae801760cb2005d83d48017600ba0085815480216010a) (ReplayFast.packedGroup 0 0x76009e001d815c8007611a6001d82378007608ca001d823380076095a))))
def a10 : List (Nat × Nat) := [(14,0x65f0e283e0140041), (39,0x65f0e283e0160041), (44,0x65f0e283e013c041), (71,0xcbe1c507c02b8142041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f3004ac0f14012b04b7004ac0804012b0325004ac0d04012b0375004ac0e740d19008f801d8023e006e008f81508023e011e0095819180256067e009581ba80256073a068c8047c00dc011f003f0047c0a84011f02dd0047c25d4011f008f004ac0e74012b068d004ac0dd4012b0327004ac1104012b031f004ac0f44012b01a303c84023e006e008f81a28023e10a2008f81f98023e07a2008f80d181e4200eb0465003ac119c00eb04c5003ac234c00eb046f003ac12b400eb07a5003ac254400eb0003003ac065400eb0191003ac063400eb0059003ac216c00eb067b003ac241400eb046b003ac1aa400eb0129003ac11b400eb08c1003ac0abc00eb07ad003ac257400eb0833003ac196400eb0783003ac1ea400eb06b9003ac126400eb02e5003ac0b8c00eb02e1003ac0e7c00eb00a7003ac021400eb08d9003ac02ac00eb011d003ac041400eb02b9003ac00dc00eb003b003ac232400eb072d003ac0afc00eb0061003ac01d4011f02a10047c023c012b0149004ac0504012b0647004ac0334012b073b004ac1ee4012b02d1004ac0d14012b09c104284023e0646008f837180cfa00eb0465003ac119c00eb04c5003ac234c00eb046f003ac12b400eb07a5003ac254400eb0003003ac065400eb0191003ac063400eb0059003ac216c00eb06a9003ac0abc00eb02e1003ac236400eb0037003ac1eb400eb07a9003ac257400eb003b003ac20cc00eb0783003ac241400eb046d003ac1ae400eb067b003ac11ac00eb0499003ac196400eb0129003ac029c00eb02b9003ac0b8c00eb02e5003ac230400eb0085003ac047400eb072d003ac232400eb02bf003ac018400eb064d003ac118c00eb0105003ac036c00eb00a9003ac0e7c00eb001d003ac029400eb0479003ac11dc00eb0527003ac0a7400eb008f003ac192400eb0827003ac23e400eb0095003ac151c00eb02d5003ac01d40b2500958413802560c920095814e8025608ca00958233802560d5200958256802560f4a009584a8802560f52009583d680256091a0095820d802560592009582948025610d20095815380256076e00958041802560ac60095804880c8a011f00370047c1934011f003f0047c0ae4011f04450047c04e4011f012f0047c023c012b06c7004ac25c406cd0075805d801d600ea0095835e802560e620095807a8025609d20095844c81c3a0123094d0048c244c0995008f81728023e09fa008f825d8023e09e2008f81b38023e12f60364802cc119400b30467002cc131400b3067b002cc241400b3046b002cc1aa400b30129002cc234c00b3046d002cc230400b302af002cc007400b3046f002cc000c00b300a5002cc1eb400b3095d002cc1e9400b30833002cc196400b30783002cc1ea400b30479002cc11dc00b302e5002cc0b8c00b306b9002cc12b400b307f1002cc0164011f02b90047c252c011f04950047c2804011f04690047c0b54011f027f0047c0214011f00b50047c0414011f008b0047c149c011f008f0048c0b140123009b0048c209c0123053d0048c084c012300f70048c03d4012302390048c190401230221023a4023e08ca008f82338023e095a008f83f88023e12ba008f83b48023e0c8e008f81608023e04de008f81148023e0fc6008f811c8023e0412008f81068023e0862008f82168023e0a66008f82658023e07ea008f843381502011702d50045c1194011704670045c13140117067b0045c11a4011706a90045c0294011707ad0045c2574011707a50045c20cc011704770045c0b94011702a10045c08bc011706470045c209c0117009b0045c14f40117059d0045c0b7c011700f70045c0b0c011706410045c08e4011708fd0045c081c1299005984698016608de005982328016608ce00598256801660f52005983f880166098a0059833d80166120a00598235801660252005982368016611820059815780166003a0059800180166014a005983d68016612ba005983d28016610660059832c801660f060059835c8016609320059823c8016605ca005981718016613d20059802c8022e1296008b824a8022e08d2008b816a8022e073e008b80428022e0156008b80598022e023a008b80588022e00f2008b82258022e00b6008b83968022e0542008b815f8022e0096008b81c08022e0706008b81ca8022e0b76008b82d18022e00c2030c8042c1194010b04670042c1d0c010b07a103b4401e6073e00798094801e608ce0079835c801e6016600798082801e600b6007981c2801e60d620079824f801e601ea00798165801e601360079823a801e60cfe0646802cc119400b30467002cc234c00b30833002cc1e0c00b304c5002cc19ec00b30905002cc11ac00b3046d002cc1ea400b306b9002cc126400b307a5002cc196400b30129002cc0abc00b309e9002cc11bc00b304ad002cc1fc400b308c1002cc007400b30003002cc1eb400b302e5002cc0b8c00b30153002cc078400b301e3002cc076c00b30059003cc11a400f300790042c02cc010b044b0042c013c010b004b0042c0e6c010b039d019f401e605260079821d801e608ca00798233801e60cb200798256801e6088600798484801e60b5a00798165801e6058e0079802e801e60c8e00798445801e6013a0079828a801e607e6030e802ec19fc13c5005982328016608ce00598262801660cf6005984828016608d6005980948016611a600598236801661182005983d28016610660059832c8016605ca0059817180166073e00598027801660166005983a1801660f4207688027c112c009f005b0027c012c009f03950027c0e4c063d002d84a6800b60bbe002d8106800b60842002d820d800b60fc6002d8136813aa003b0003000ec1e94003b0465000ec119c003b0833000ec234c003b046d000ec1314003b067b000ec2414003b046b000ec1964003b0783000ec1ea4003b06b9000ec1264003b0471000ec0494003b0059000ec013c003b02b9000ec0074005b02af0016c0654005b008f0016c1aa4005b01db0016c028410b5) (ReplayFast.packedGroup 4 0x8f80018023e02a6008f81508023e08ca008f82338023e098a008f833d8023e00ea008f82348023e11a6008f82378023e095a008f83d28023e12a2008f80ca8023e0322008f80c68023e00b2008f842d8023e120a008f82358023e0d52008f80948023e08da008f84608023e055e008f800e8023e0f5a008f84ae8023e1066008f832c8023e0f06008f83d48023e0d72008f824c8023e0c8e008f84138023e011e009b84f48026e122a009b84868026e057e009b80258026e008e009b804a8026e0132009b81a28026e068e009b81e98026e0e46009b844f8253a0133039d004cc1a3401330383002d402560fce0095803f8025600c2009584db802560656009583d880d22011f08270047c1194011f06470047c000c011f01530047c119c011f04c50047c19ec011f00750047c11a4011f08d30047c11bc011f04ad0047c1e94011f09510047c0654011f01910047c0634011f00590047c216c011f09050047c11ac011f06a90047c04a4011f046d0047c2304011f02af0047c0074011f08330047c1964011f07830047c1ea4011f06b90047c1264011f07ad0047c0b94011f02e30047c00dc011f008f004ac0124012b0949004ac2464012b011d004ac0e64012b039d004ac2424012b030d004ac01fc0621008f801d8023e007e008f81508023e12ba008f8047802560fce0095803f80256012a0099801a80266127a00998100802660642009981b4802660676009981ba802660732068c804ac0a84012b))
def a11 : List (Nat × Nat) := [(14,0x32f87141f0041), (22,0x8003f41e40f1072033c18e0ba04e026c114084), (39,0x5001800ae054026010007f02080f0060020), (44,0x65f0e283c41c00de0508270130041), (46,0xfd07c83c81e20ee06e033c19a08c), (58,0xcbe1c5050827c0fa041), (60,0xe5a6890b083c419e0c004601fc0fa06c0308104060020), (66,0x65f0b0031410007f03e81840bc054028013c08a020), (69,0x197c38a17c0a603f01dc0ed070037819e09104682000fe050), (71,0x197c38a0cc050827c11a041), (72,0x3e41e40e406f034019e0cd06402c015a098047022410c084), (74,0x1e40e406782f81600af04f827013008e04202000c205e0280134074036), (76,0xa0030010006102f014009a041018008003a00c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x195003ac064400eb018d003ac016400eb085b003ac0abc00eb046d003ac1aa400eb08c1003ac245400eb0047003ac012c00eb02bf003ac20cc00eb0783003ac1ea400eb06b9003ac126400eb0659003ac04a400eb09e9003ac026c00eb0827003ac01d4012b0469004ac0074012b00950051c0d14014703470051c1c8c014703d30051c227c129d009582328025608ce00958262802560cf6009584828025608d6009584698025608de00958256802560f4a009584a8802560006009580ca802560322009580c68025600b20095842d80256055e00958236802560d520095846080256122a0095802380256057e00958419802560f06009583d4802560d720095824c802560cb2009580948025613d20095804d802560c8e0095803a8025608d2009583d68025612ba009581728025605c60095804a8028e015600a380ea8028e03b200a381ca8028e121200a383688028e01b600a3848580cda01370465004dc119c013704c5004dc19ec01370075004dc11a4013708d3004dc11bc013704ad004dc1e9401370951004dc000c01370195004dc06440137018d004dc01640137085b004dc24140137046b004dc1aa401370129004dc11b4013708c1004dc0abc01370833004dc196401370783004dc1ea4013706b9004dc1264013707ad004dc0b94013702e3004dc0b1401370769004dc026c014709e90051c2454014702bf0051c012c014700470051c028c016f00b1005bc02ac061900b18469802c608da00b183c1802c608ca00b18233802c6098a00b183d4802c60d7200b1833d802c6120a00b18235802c6093200b183d2802c6106600b1832c802c6025200b18460802c6121a00b18172802c605c600b181ca802c6121200b1833b802c6015200b1806d802c6071200b182e2816420157030f0055c27ac062100a382328028e08ce00a382628028e0cf600a384828028e08d600a384698028e08de00a382568028e0f4a00a384a88028e000600a380ca8028e032200a380c68028e00b200a3842d8028e055e00a382368028e0d5200a384608028e013600a3848a8028e008e00a380258028e057e00a383c18028e0f5200a3835c8028e093200a384198028e0cb200a380948028e121a00a384f48028e05ca00a381718028e058a00a383b48028e011e00a3803a8028e08d200a383d68028e12ba00a381ce8028e0eda00a3834d8028e00b600a3806d8028e100a00a381c98028e0b1e00a384948028e126200a3816a8028e014200a383258028e13d600a3832781a72013702e5004dc0b8c013702c5004dc1da40137008f004dc119401370467004dc13140137067b004dc01d401370469004dc234c0137046f004dc12b4013707a5004dc254401370003004dc065401370191004dc063401370059004dc216c01370905004dc11ac013706a9004dc04a4013702af004dc0074013700a5004dc1eb40137095d004dc11b4013707a9004dc20cc013702b9004dc00fc01370037004dc00ec01370527004dc0a740137009b0051c0e740147076d0051c02cc014700a90051c12440147008d0051c12fc014700a10051c1f9c014700a30055c0c74015707050055c0804006900a3849e8028e12de00a3810080c92014303230050c0c7c014303ff03bc40236011a05f4804dc119401370467004dc1314013708d3004dc11bc013704ad004dc1e9401370951004dc000c01370195004dc06440137018d004dc01640137085b004dc00ec01370037004dc0b94013702e3004dc0b1401370769004dc023c0137067b004dc01d401370469004dc026c0143033f0050c2144014303ff03bc4026e08ca009b82338026e098a009b84698026e08de009b82568026e0f4a009b84a88026e0006009b80ca8026e0322009b80c68026e00b2009b842d8026e0076009b801f8026e0572009b833d8026e00ea009b82348026e120a009b82358026e0d52009b80948026e055e009b800e8026e1066009b82368026e0cb2009b83d48026e0f5a009b83f38026e00fe009b804d80286006a00a1849e80286057e00a1819e80286061200a181cc81b3a01370465004dc119c013704c5004dc19ec01370905004dc11ac01370129004dc234c0137046d004dc2304013707a5004dc20cc01370659004dc0b94013702e3004dc0c2c01370343004dc0e5401370909004dc02cc120d008f82328023e08ce008f82628023e11a6008f82378023e095a008f83d28023e12a2008f80018023e032a008f80c88023e031a008f802c8023e10b6008f833d8023e120a008f82358023e0d52008f80948023e08da008f84608023e055e008f80528023e0f5a008f84ae8023e1066008f832c8023e0f06008f83d48023e05ca008f81718023e0542008f80a98023e011e009b81628026e0292009b80a18026e0456009b83b48026e129a009b804d80286006e00a1801d80286014200a3819f8028e061600a3803f8028e072a00a384848028e068600a380598241a014301290050c12b4014309510050c1964014306b90050c13140143039d0050c1db4014300ab0050c02cc0143011d0050c1244014300a10051c1f9c0147096d0051c08340147020b0051c0f04014707550051c18fc014700770051c0afc0d4d00a181ce802860c8a00a1832b80286064600a180b0802860d9e00a1831880286057e00a18154814a2013702e5004dc0b8c0137008f004dc0b1401370769004dc000c01370143004dc052401370153004dc119401370467004dc13140137067b004dc01d401370469004dc234c0137046f004dc12b4013707a5004dc254401370195004dc06440137018d004dc01640137085b004dc24140137046b004dc1aa401370129004dc11b4013708c1004dc0abc0137001d004dc1eb40137095d004dc20cc01370659004dc1e0c013707a9004dc1ae401370499004dc27a401370915004dc0afc0137004b004dc011c0137009b0050c1db40143069b0050c036c014309290050c01840645009b804d802860fce00a1803f80286133e0348804dc0d1401370347004dc0ff41339) (ReplayFast.packedGroup 4 0xb308d3002cc11bc00b30465002cc119c00b304ad002cc1e9400b30951002cc007400b30003002cc029400b307ad002cc257400b30833002cc11b400b304c5002cc19ec00b30905002cc11ac00b30659002cc1ea400b302e5002cc0abc00b30195002cc064400b3018d002cc1aa400b308c1002cc04a400b30059003ac216c00eb008f003ac026c00eb0647003ac209c00eb0075003dc0ae400f7003f003dc00dc00f70527003dc0a7400f704bb003dc085c00f709a9003dc04bc00f70213003dc025400f70851003dc0c7c00f7039d003dc196c00f7009d003dc1bbc00f700a9003dc012400f5009584a8802560fce009584b680256079a0095811180256096e0095829280256129e009580c48025604020095844d815a200f70643003dc0c7c00f70657003dc17d400f70723003dc021c0c7d00758232801d6013600758323801d608ce00758262801d611a600758237801d6095a007583d2801d612a200758001801d6032a007580c8801d6031a0075802c801d610b60075833d801d6120a00758235801d60d5200758094801d608da00758460801d6055e00758419801d60cb2007583c1801d60f520075835c801d6093200758171801d6121a0075803a801ee0cb6007b804c801ee01b6007b803d8163a00eb0465003ac119c00eb04c5003ac19ec00eb0905003ac11ac00eb08d3003ac11bc00eb04ad003ac1e9400eb0951003ac000c00eb))
def a12 : List (Nat × Nat) := [(44,0x65f0e2828413e041), (70,0x4600c20490208074032008), (74,0x7903901b00d4068033c18c0b005782a014209f047022c10c084), (80,0x1fa0cd057026012208c01700b0050018), (88,0x65f0e281c40c204902080c0040019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9590013c012c004f09490013c009c0147049b0051c044c0b5d009f83d28027e08ca009f82338027e0d52009f848d8027e0a560608804ec26fc013b013d004ec09a40a3d008f82378023e12ba008f804d8023e0286008e804dc100c0137094d004dc058c01370511004dc143c0137018502ef4023e088a008f82018023e08de008f84ae8023e05ca008f84da8023e0a36008f84af8023e00f6008f82888023e0a1e008f80c28023e1096008f82ef8023e076a008f82658023e0496008f81fb8023e09be008f81ed8023e07da008f803a8023e0ada008f82718023e050e008f84768023e0d7601e8803ac076c00eb096d003ac082400eb0411003ac140c0a8100338018800ce00b2003384a3800ce11a600338237800ce08ca00338233800ce095a003383d2800ce12a20033800e800ce000600338052800ce0f5a003384ae800ce106600338236800ce098a0033833d800ce120a00338235800ce0cb2003383c1800ce0f520033835c800ce09320033823c800ce08ee00338172800ce05c6003384b5800ce00660075803a8023e058a008f82228023e028e008f84af8023e1376008f83b48023e0132008f84a78023e00f6008f80478026e0a1e009b83f38026e03b6009b80ff8026e03a6009b80b88026e10b6009b84a68026e1246009b81dd8026e12da009b81148026e043a009b81138026e0fc6009b82ed8026e0c12009b81418026e0d52009b82b48026e0a9e009b847c8026e051a009b8275811a201330253004cc19ac01330175004cc0fa40955008f80a38023e08de008f84dd8023e088a008f815f8023e12ba008f82628023e0cf6008f82358023e0cba008f803d8023e0a1e008f80b98023e02e2008f82b68023e129a008f82718023e07e6008f81438023e0772008f80f48023e07ae008f81ed8023e0faa008f82af8023e08d2008f81658023e01ee06f8803dc058c00f701590265401d608de00758019801d60f4a007583d6801d608ca00758233801d6095a007584b5801d612a200758052801d612ba007583c1801d6098a007583d4801d608f200758172801d6104e0075803a801ee0a36007b809b801ee0432007b810b801ee1352007b8097801ee0426007b80b8801ee10de007b8287801ee0ba2007b820a801ee00f6008f82b68023e1072008f81f18023e07da0540803dc1ae400f704ad003dc1f9c00f7096d003dc074c00f7022503fa401d6104e00758232801d60c8e00758237801d60066007583d2801d60f5a00758233801d6095a007584b5801d6057e007584a8801d6014a007584ae801d608da007583c1801d6098a007583d4801d60d720075833d801d608d60075824c801d608f200758172801d605c6007580a8801d6027e007584a6801d6040e0075803a801ee0fce007b80ed801ee12da007b80e9801ee10b6007b8285801ee1246007b80b1801ee129e007b84e1801ee0442007b8354801ee0fc6007b823a801ee04be007b82a7801ee018e007b816d81e1a00eb0827003ac11bc00eb07ad003ac04fc00eb094d003ac081c00eb0145003ac00cc00eb0151003ac1e9400eb0465003ac119c00eb04ad003ac25ac00eb0951003ac029400eb095d003ac20cc00eb046d003ac131400eb067b003ac11ac00eb0659003ac1e0c00eb07a9003ac0b9400eb02e3003ac01d400f7085b003dc240400f70923003dc09a400f7051f003dc0b1c00f70247003dc253c00f70175003dc21bc00f7050f003dc15b400f703bf003dc0fec00f7071d003dc0fac00f706c1003dc1f5c00f7086d003dc11a400f700db046b401d608de007584b5801d612a200758172801d60fe200758445801d604720075828f801d60c5200758123801d6129e007580ba801d6083e0075820c801d610de007582b6801d609a2007581fd801d603e6007581ed815ba006700a50019c1eb40067095d0019c1474006709970019c1f040067013f0019c26a4104d0031802c800c611a600318237800c6000600318052800c60f5a003184ae800c605720031828e800c6132e00318018800ce0f820033809f800ce135208268018c00c4006708d30019c11bc006707ad0019c000c006700a50019c0164006702b90019c265c0067095d0019c1474006700570019c0b94006707a50019c1ea4006709bf0019c1194006704670019c12b4006709510019c0074006704c50019c00cc00eb0445003ac23dc00eb0583003ac08ac00eb096d003ac217400eb0851042d400ce11a600338237800ce000600338052800ce0f5a003384ae800ce0f5200338172800ce08ca00338233800ce098a00338256800ce104e00338279800ce0426003381e3800ce0472003384b6800ce0fe2003384288216a006308d30018c11bc006307ad0018c000c006300a50018c0164006302b90018c265c0063095d0018c1474006300570018c1194006304670018c12b4006307a50018c25440063001d0018c0b94006302ab0018c00c4006706a90019c246c006706090019c08b40067052b0019c209c006704f30019c100c0067017d0019c16140067012f0019c23bc006705d10287400c6073a00318155800c611a600318237800c600060031802c800c605720031802b800c605ca003183d6800c60f4a003183d4800c6137e003183e9800c6128e00318232800c608ce00318256800c612a20031800e800c6014a00318419800c608da00318262800c60cf600318482800c608d60031832c800c60f060031835c800c6093200318171800c611820031800f800c6006600318018801d60fce007584d7801d600fe00758100801d60c9e00758241801d60d8e00758325801d60d92007584a5801d610ba00758234801d605aa00758042801d6013e007580828199200670049048c400c60572003184cb800c612ba00318172800c600ea0031831b800c6006600318018801ee10ba007b81b0801ee0b06007b8437801ee0bf604f2803ac1f4c00eb02b9003ac265c00eb095d003ac0b9400eb064d003ac195c00eb06c7003ac21bc00eb06c9003ac17ec00eb085d003ac160c09e5) (ReplayFast.packedGroup 3 0xa50013c1eb4004f095d0013c24ac004f046d0013c1e0c004f04c50013c1ea4004f06b90013c19ec004f09050013c11ac004f04990013c20cc004f02e50013c100c004f065d0013c026c004f008f0013c191c004f08270013c080c004f07230013c091c004f009d0013c027c004f08c10013c024c004f00ab0013c009c016f07e7005bc25b4016f0021005bc0f1c016f03cb005bc0894016f09b5005bc146c016f050f005bc1f8c016f01d3005bc0864016f041502a74009e098a0027833d8009e08d60027832c8009e095a002780518009e004e05ca8055c0fdc0157013703df4028e057e00a3846181e62004f06b50013c007c004f08750013c008c004f063d0013c0c34004f030f0013c1944004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9809b802e60a3600b98258802e60b7e00b981e3802e60bce00b984b6802e604220540805bc21ac016f044b005bc0e8c016f00b302d64027e003e009f80118027e061e009f81888027e073209ec8013c00cc004f00310013c0164004f09470013c234c004f046f0013c1194004f04670013c12b4004f07a50013c2544004f001d0013c000c004f) (ReplayFast.packedGroup 0 0xb981fb802e612ba00b98172802e6088a00b98128802e60f6e))))
def a13 : List (Nat × Nat) := [(19,0x65f0e2835c13e041), (24,0x65f0e2827c082031), (25,0x65f0e2827c13a041), (58,0xf907a03c81c80de06c035c1a00cf06503201700b105782a0122084), (61,0x35c1900a804f825c112084), (71,0x7141fc0f907903901bc0d706803341800a004f8270122084), (76,0x1b60cd050027c13a08c), (77,0x6f035c14009f04e0238114084), (78,0xf907203601a80d0067832418c0c50548280122084), (79,0x35883001740b604e026010007f03701900c205e02a0104060021), (81,0x3f81e40d406782d815c0a004f821008203f), (85,0x3e41ae0c9050027c132091), (91,0x6002000fe06e03081780ae05002080f8060020), (92,0x1c507f03e41e40e406f03581a00cf06482d815e0a004e0264122084)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4650019c119c006708330019c11b4006704c50019c19ec006709050019c11ac006706590019c1e0c006707a90019c1ae4006704990019c0b94006702e30019c12b4006708270019c0944006705850019c1edc006701370019c240c006705bf0019c0ae40067051b0019c1b34006705130019c1f8c006707550019c0534006704f30019c0fa4006703db0019c0894006703b50019c0f0c006703c50019c00cc014707e70051c076c0147085b0051c248c014700590051c18fc014705d50051c038c014700730051c027c014705410051c0b44014705910051c047c0147061f0051c166c014702b10051c0afc0969009f80f28027e03ce098a802cc080c00b3040f04b6400ce08ca00338233800ce098a003383d4800ce0f060033835c800ce003a00338469800ce08de00338001800ce014a003382df800ce0eaa00338256800ce0fc6003383d6800ce12ba003383d2800ce05ca003380198016604060059820a80166013a0059828f801660af2005984808016604fa00598207808e2006709470019c009c0067001d0019c24ac006707a50019c1194006704670019c20cc006708d30019c11b4006704c50019c19ec006709050019c11ac006706590019c1e0c006707a90019c1ae4006704990019c11bc006707ad0019c12b40067094f0019c18fc006700e30019c00c40067075d0019c1a9c0067086b0019c044c0067011f0019c00cc00b30017002cc007c00b30331002cc22ec00b30807002cc1bc40669003383d2800ce08ca00338233800ce0d5200338493800ce12fe06c88018c13440063029100f94009e003a002784698009e08de002780018009e014a002783d68009e12ba002783d28009e08ca002782338009e1066002782368009e098a0027833d8009e120a002782358009e0cb2002783c18009e0f520027835c8009e09320027823c8009e095a002784a88009e00b2002784a38009e0062002780198009e004e009f84a78027e013e00a380518032e07ee00cb84228032e019600cd84138033604a200cd809b80336120600cd82df803360a3600cd8258803360a2600cd80b480336031600cd83f180336078a00cd81f48033607b600cd82b680336052200cd8268807ca019703f70065c11bc0197095d0065c0b94019704ad0065c086c019709650065c032c019b022f0066c0524019b01430066c0544019b094d0066c055c019b050f0066c14c4019b017f0066c1084019b03eb0066c1784019b09350066c2404019b07f10066c08e4019b054b0066c08340fc500cb810d8032e057e00cb84ae8032e098a00cb833d8032e08d600cb835c8032e0a3600cb80958032e129a00cb84778032e02fa00cb82b68032e0a9a00cb80f88032e039200cb83e68032e0d3e00cb823a8032e08d200cb81658032e01ea06f88051c027c014704650051c119c014704ad0051c1e94014700270051c253c014700330051c00c4014700590051c251c014708d30051c11bc014709510051c0074014700030051c0294014707ad0051c2574014708330051c11b4014704c50051c19ec014709050051c11ac014706590051c1e0c014707a90051c1ae4014704990051c0b94014702e30051c02e4014704450051c086c014700a30065c26d40197051b0065c257c019704cb0065c0eec019703b70065c08e4019705110065c143c019707f10065c0afc0197041b0065c216c019705490065c1824019705470065c248c019709150065c09ec019706a90065c21d40197001f0065c008c019704690065c19440197030d0065c1e1410c100a380018028e11a600a382378028e0f5a00a384ae8028e014a00a382328028e08ce00a382568028e0f4a00a384a88028e00b200a380198028e004e00a3805c8028e013e00a384198028e0c7e00a380188028e128e00a3800e8028e125600a382368028e098a00a3833d8028e120a00a382358028e0cb200a383c18028e0f5200a3835c8028e093200a381728028e054200a381168028e029200a383048028e0d5200a384608028e019600a3805180336016e00cd843a80336003e00cd8011803360ca600cd818780336073609ec8065c1ae4019706b50065c1314019704ad0065c266c019701fd0065c0afc019700b70065c21d40197001f0065c008c019706530065c0c34019703110065c18f4019709590065c126c0197082b0065c0e040e8d00b98232802e608ce00b98256802e60f4a00b984a7802e60f5a00b98413802e6017200cb82588032e11de00c6805cc26a40173012f005cc23bc0173017d005cc17440a1d009f82328027e08ce009f82568027e0f4a009f80138027e129e009f80198027e00b2009f84698027e08de009f84a88027e003a009f80018027e014a009f83d68027e12ba009f84828027e0f52009f81728027e0fce009f80108027e0402009f805c8027e013e00cb84138032e018e00cb84d48032e042600cb8111825b2018f051b0063c12c4018f03c30063c0ed4018f05d102874027e11a6009f82378027e120a009f80018027e003a009f802c8027e0066009f80138027e0172009f82328027e08ce009f82568027e0f5a009f83d28027e014a009f83d48027e0fce009f80108027e0402009f80ff8027e057e009f84a78027e0062009f84a38027e12a2009f84ae8027e1066009f82368027e098a009f833d8027e08d6009f832c8027e0f06009f835c8027e0932009f81728027e05c6009f82228027e0436009f84b68027e11ee009f80ed8027e03a2009f842d8027e017e009f84918027e122a009f828d8027e013e00c781168031e0c1206a8805cc119401730467005cc12b4017307ad005cc1e94017300a5005cc1ea4017307e7005cc008401730201005cc253c01730951005cc2574017302e5005cc02e4018f08270063c086c018f09650063c25b4018f01d10063c02fc018f051b0063c08bc018f01430063c2534018f01570063c0834018f050f0063c1f8c018f04210442402fe02a200bf81dd802fe129a00bf80be81532017b051b005ec240c017b0143005ec055c1299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcd832c803360f0600cd83d4803360d7200cd824c8033613ce00cd848a80336019600cd808f80336127600cd833c803360c9e00cd82348033608c600cd84128246a019708d30065c11bc019707ad0065c000c0197095d0065c0294019700330065c2594019702b90065c0b8c019702e50065c11b4019704650065c119c019704c50065c076c0197085b0065c248c019709150065c0754019702c50065c1da4019709470065c009c019707830065c1ea4019706b90065c19ec019709050065c11ac019704990065c136c019709270065c194c104900a382718028e050a01ec8019c0074006703f70019c251c006700270019c234c0067046f0019c000c006700a50019c1eb40067095d0019c1e940067) (ReplayFast.packedGroup 2 0xcd81718033605ca00cd84698033608da00cd82328033608ce00cd826280336000600cd8237803360f5a00cd84ae80336014a00cd80198033612ca00cd80ed8033610b600cd849180336057200cd84a380336004e00cd800e803360f4a00cd8419803360cf600cd84828033608d6))))
def a14 : List (Nat × Nat) := [(19,0x32f871413e041), (24,0xe283ac1b60bc05d82c815409a), (25,0xcbe1c50660280132041), (44,0x1e40e406b834019e0ca06482bc12e084), (79,0xf7079039019e0b705782a812e084), (81,0xe283e41ce0be05c02dc1640a6), (92,0x32f87141bc0d6068033014009f04e026012208e), (94,0x1b00d0066828013e0990488238110084), (95,0x1b60ca06382c415409f0488238112084), (99,0xde06b03401980b6050027c1380980488238110084), (101,0x65f0e285c015e0a004e026408203e), (102,0xcbe1c505d02d815e0a004e02640cc041)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381037a40366098a00d9833d8036608d600d983af80366016e00d9841280366002e00d9800f803660ca600d9819980366073609ec8065c00cc019700030065c234c0197046f0065c0294019707ad0065c25740197094d0065c04ac0197051b0065c0524019702e50065c08bc0197022d0065c0a84019704650065c119c019704ad0065c1e940197094f0065c0324019708330065c18fc019700750065c0334019709650065c0ae40197001d0065c0fdc019709470065c009c0197046d0065c13140197067b0065c24140197046b0065c1964019707830065c1ea4019706b90065c1264019709670065c1074019709b30065c1aa4019708c10065c032c01b300d9006ec14c401bb015b006ec1e8c01bb00b7006ec209401bb0017006ec007c01bb0653006ec0ccc01bb039b04f64036608da00d9823780366046a00d9811b80366098a00d9835c80366093200d9833d80366095a00d981f480366054a00d981ed8036607da00d980b5803660a7200d982858036608d200d9815880366073e00d9839e8036613da00d9806c80376034600dd80d7803760fc600dd83aa803760a9600dd8071803760bc200dd82688037603ea00dd815f80376016e00dd837b80376104a00dd81c98194201b307a3006cc0d1401b3084101994032e025600cb82628032e0cf600cb82898032e0d5a00cb81f48032e07da00cb83d18032e0a7200cb805b8032e08d200cb800b8032e003e00cb81cf8032e13da03328064c051c0193051b0064c23c40193012b04a6401d6006600758469801d608de00758001801d6014a007583d6801d612ba007583d2801d608ca00758233801d6095a0075803a80326129e00c980648032e028e00cb828d8032e11e200cb80958253200eb02e5003ac1eb400eb08d3003ac11bc00eb0003003ac029400eb0033003ac033400eb095d003ac259400eb0445003ac007400eb03f7003ac1ea400eb0465003ac119c00eb04ad003ac092c00eb00750065c103c019700cb006cc0f3c09bd00cd84ae80336045600cd810f803360a3600cd809582532019704650065c119c019707ad0065c1ea4019707830065c1e94019708d30065c11bc019704c50065c19ec019709050065c11ac0197046d0065c1ae4019704990065c20cc019706590065c000c019700a50065c0074019700270065c251c019700330065c11140197095d0065c2594019700cb0066c047c019b00c90066c1974019b00d90066c092c019b03f70066c12b4019b02310066c1034019b040f0066c240c019b04df0066c04ac019b01510066c0f6c019b094d0066c1534019b01d10066c070c019b01cf0066c2554019b01ef0066c0b3c019900d9812580366080600d980ec8036603b600d98256803660fce00d981fb8036612ba00d982ec803660bae00d981e580366038600d9803a80366081a00d983758036607da00d982a0803660a0600d9821480366059e00d9825a80366057e00d982cc8036601f606bc803ac092c00eb01d9003ac0fdc00eb0075006cc25b401b303ed027040326019600c9806d8032605c600c981728032611a600c982368032608ca00c9823380326098a00c980018032608de00c983d68032612ba00c9805280326006600c984b28032603b600c9842d80326124600c980ec8032603aa00c983d480326095a00c983f380326057200c98162803260ed200c984a380326004e00c9800e80326054600c983d280326106600c9833d80326120a00c98235803260cb200c983c18032608f200c9835c80326129e00c9831f8032601b200c9820e80326083600c98210803260c1200c9835480326010600c98449803260c1a00c9826080326104a00c9800b803260e1a00c9832980326072600c9806180326073600c9837e803260dfe00c9816a80326019200dd815a80376110a0474806cc00cc01b308d3006cc11bc01b30465006cc119c01b304ad006cc1e9401b3094f006cc086c01b30833006cc18fc01b300cb006cc0b8c01b302e5006cc11b401b304c5006cc000c01b307ad006cc257401b300a5006cc259401b301db006cc216c01b30923006cc0ae401b302c5006cc1da401b30947006cc009c01b3001d006cc19ec01b30905006cc11ac01b30659006cc1e0c01b307a9006cc036401bb094d006ec04ac01bb051b006ec08b401bb00dd006fc037c01c306a90070c259c0c1100df80378037e098a00df835c8037e093200df80418037e01be00e180708039e0eaa00e781538039e035a00e781068142a019702e30065c0b94019708d30065c11b4019704650065c119c019704c50065c000c0197046f0065c1eb40197095d0065c0294019700330065c2594019701db0065c216c019709230065c0764019701d50065c0b14019707690065c251c019700270065c1e0c019707a90065c1ae40197067b0065c24140197046b0065c1264019704db0065c1b7c019700cb0073c0134069500e1806d803860c3600e1830680386112600e1807380386002e0332806fc020c01bf06c5006fc038c01bf011f006fc036c01bf059b006fc224c01bf004d006fc0124066500dd809580376098a00dd835c80376093200dd80d4803760d5a00dd80ad803760a1600dd812780376046a00dd8106803760d5200dd829d803760eaa00dd816f803760d8a00dd807180376023e05b4806cc234c01b3046d006cc0b9401b302e3006cc00cc01b302c5006cc1da401b30833006cc119401b30467006cc1e9401b3063f006cc01bc01b3046f006cc12b401b3094f006cc086c01b304c5006cc000c01b307ad006cc257401b300a5006cc259401b301db006cc216c01b30923006cc0ae401b3001d006cc0fdc01b30947006cc1e0c01b307a9006cc1ae401b3067b006cc241401b3046b006cc126401b303b5006cc050c01b3051b006cc153401b3029d006cc074401b301c3006cc073c01b30955006cc0b3c01b300cd006cc138c01b30285006cc028c01b30837006cc0f7401b3016d006cc150401b302d1006cc109c01b3076b006cc25b401b30083006cc259c0d51) (ReplayFast.packedGroup 3 0x2981fb800a6128e00298013800a6125600298236800a6098a0029833d800a6120a00298235800a60cb2002983c1800a60f520029835c800a6093200298172800a6129a0029814d800a602560029828d800a6054200298116800a6045e002980a4800a6019600298304800a60d5200298460800a601b200298271800a60d5a002980ad800a60a62002981f4800a607b600298014800be057e002f8023800be0eba002f834c800be03d6002f84fa800be0daa002f83f1800be0516002f8144800be1202002f821a8148a005306b90014c1314005300b70014c2094005300170014c007c005306530014c201c005303310014c22ec0053039b0014c12cc005306850014c00a4005f002f006ec16a401bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x54d0017c1f8c005f01bd0017c028c005f04290017c1a64005f05490017c1aec005f042b0017c05b4005f02390017c1ff4005f028103dd400a60f5a00298001800a611a600298237800a612ba00298052800a6006600298232800a608ce00298256800a60f4a002984a7800a6019200298419800a60c7e0029803a800a612ca0029815c800a6003a) (ReplayFast.packedGroup 1 0x5f03f70017c11bc005f02bf0017c011c005f00490017c1d74005f075f0017c0604005f00450017c0f4c005f))))
def a15 : List (Nat × Nat) := [(20,0x197c38a0d60500264114041), (23,0x7141fc0f907903901b60d406803341940c005882b815009e04c823811808b04481fc08203f), (58,0xcbe1c50578280132041), (100,0xdb068033414009d04c824411c084), (102,0xd006783341960c50500264122084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3818c8034e13ce00d381a78034e0c9e00d381ca8034e0ebe00d3835c8034e098a00d382568034e0fce00d384d78034e057200d380ea8034e099a00d3843f8034e01a600e782d28039e038600e781588262a019703f30065c0a1c019701eb0065c0f740a81009384a68024e0406009382628024e10b6009384ae8024e095a0093828d8024e0a3a009384808024e0b7e0093828f8024e0066009381e28024e0572009381688024e12ce009382068024e1316009382c88024e0d52009382f18024e01b6009380498032e07e600cb80f58032e0f8600cb81e980c6a012f012f004bc16f4012f051b004bc1474012f0901004bc0534012f01a9004bc0d54012f034f004bc0e6c012f00cf03e2401d604060075815f801d612ba00758256801d6081e0075803a8025e025e009780288025e077e009782df8025e0fce009784b68025e096a0097821c81f8a00eb0415003ac103c00eb0203003ac131400eb067b003ac11ac00eb0049003ac0afc00eb085b003ac12b400eb094d003ac17a400eb03f3003ac00cc00eb0219003ac1e0400eb0541003ac0b6400eb043b003ac11a400eb0559003ac025c00eb0759003ac0ae400eb003f003ac00ec0101003384ae800ce0a3600338480800ce078e096c800dc00a4003708d3000dc11bc00370003000dc0294003707ad000dc257400370905000dc1ea4003702e5000dc119400370467000dc12b400370445000dc006c00670033003ac253400eb04cb003ac050c0a3500338209800ce081e003384ae800ce00a2003381db800ce12da003381158146a003702e5000dc0b8c003702c5000dc1da400370465000dc119c003704c5000dc19ec00370905000dc11ac00370049000dc01340037085b000dc00a400370027000dc234c0037046f000dc000c003700a5000dc1eb40037095d000dc1e94003707a9000dc12b400370033000dc146c0037051d000dc240400370147000dc050c0037022b000dc0ae40037094d000dc082c0037050b000dc25b4003701a9000dc259c00370319000dc0ccc003706a9000dc006c016100338172800ce05c600338162800ce0ed200338222800ce08ca00338233800ce098a0033833d800ce120a00338235800ce009200338026800ce057e00338013800ce003a00338469800ce08de00338001800ce014a003383d2800ce0f52003383d6800ce095a00338265800ce0416003381dc800ce0066007582b4801d6106e007584b3801d60632007581a7801d60d520075801f801d6004600b08019c0a1c0067040d0019c0a0c0067075f0019c1f8c0067021d04b6400a6004e0029800e800a611a600298237800a6000600298052800a60f5a002984ae800a608ca00298233800a6098a0029833d800a6120a00298235800a60f5200298172800a6095a002981fb800a6006600298066800a600ea002980148032e049600cb806f8032e01c200cb80658039e120200e7815f8039e009200e783ae8039e0ebe00e780958039e07a600e781438039e02be00e783138217a01c309650070c04f401c3095f0070c240c01c301430070c0574129900df81258037e07ee00df83f88037e01b200df81f68037e01ba00df82088037e081a0238806ec150401bb026b02a14036609c200d9826f80366081e02388065c1194019704670065c20cc019700290065c1974019700750065c234c0197046f0065c1eb4019700030065c2574019700a50065c00cc019709650065c0ae4019702e50065c0b8c019702c50065c1da4019709470065c009c0197001d0065c24ac019707a50065c11b4019704c50065c19ec019709050065c11ac019706590065c1e0c019707a90065c1ae4019704990065c216c019705490065c248c019709150065c00bc019700cb006cc0f3c01b307d5006cc205c01b30469006cc0b2c01b300f7037c4032e003e00cb800b8032e0d7200cb82628032e104a00cb83288032e117600cb81988032e100e00cb836f8032e01aa06928017c1194005f04670017c1314005f067b0017c246c005f09270017c11a4005f011f039c400a600ea00298172800a60f5a00298469800a608de00298001800a6014a00298019800a6019a002984ae800a612ca0029815c800a605c600298162800a60ed2002984a3800a6004e0029800e800a608da002983c1800a608ca00298233800a6098a002983d4800a60d720029833d800a6120a00298235800a60932002983d2800a6106600298256800a6129e0029831f800a600de00298064800a60052002f80a1800be0a36002f84af800be053a002f80178032e019600d980f08036610b600d9849180366122a00d9806c803760d5200dd84c48037612ce0608806cc020c01b30825006cc1dac01b300c303284032e08ca00cb82338032e095a00cb84698032e0f5200cb83d28032e120a00cb82628032e0cf600cb82358032e08de00cb83d68032e000600cb84ae8032e014a00cb800e8032e004e00cb80198032e12ca00cb81728032e019a00cb803a8032e129e00cb80148032e028600cb828d8032e12be00cb80178032e076a00cb80648032e106600cb831f8032e057200cb82228032e128e00cb84958032e08da00cb832c8032e0f0600cb835c8032e093200cb823c8032e0a9200cb83f88032e019600d984ee80366047200d983548036608ae00d9821380366118200d982118036609ae00d9805b8036608ea00d9823480366104a00d9800b80366003e00d98430803660ca600d9832880366117600d9819880366022600d9801582252019708d30065c11bc019704650065c119c019704ad0065c1ea4019707f10065c000c019701430065c009c0197001d0065c0294019707ad0065c2574019707a50065c20cc0197046d0065c13140197067b0065c24140197046b0065c1964019707830065c1ae4019704990065c11e4019709670065c1074019704170065c1aa40197054d0065c151c0197067f0065c0174019708c10065c0ad4019702d50065c11d4019704690065c02dc019708610065c03d4019708250065c1b840ca5) (ReplayFast.packedGroup 3 0x7a9000dc0b94003702bf000dc01240037001b0028c26fc00a3013d0028c076400a303f50028c146c00a3075d0028c1d7c00a303d30028c0a1c00a301eb0028c104c00a30051003ac027400eb094d003ac050c104d001b80138006e08ca001b82338006e098a001b833d8006e120a001b82358006e009a001b83ff8006e0092001b80238006e057e001b84198006e0cba001b81718006e05ca001b84698006e08da001b842d8006e1246001b80148006e128e001b800e8006e08de001b80018006e014a001b83d68006e12ba001b83d28006e0cb2001b83c18006e0f52001b835c8006e0932001b800d801d60c8e00758413801d600ea0093804b8024e129a009380498034e053a00d3810c8034e0196))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5183d680146137e005180ee8014603b20051815c80146122a0051801780146002e005181668014600460051835f801460e2a0051818b8014612520051824d8014601aa0684800dc009c0037001d000dc234c0037046f000dc000c003700a5000dc1eb40037095d000dc119400370467000dc13140037067b000dc24140037046b000dc1e940037) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51801380146003a00518001801461256005183c18014608ca0051823380146098a005183d4801460d720051833d80146120a0051823580146093200518237801460f4a) (ReplayFast.packedGroup 0 0x14605c6005181728014611a6005182368014612460051801480146128e))))))
def a16 : List (Nat × Nat) := [(13,0x32f87141e00d806b828008203f), (20,0x65f0e28280132041), (23,0x65f0e283e419e0a004001fc0e206002d813c07c030), (25,0x1e40f007203781a00cf06303001500a0048822c110084), (40,0x32f87141520a0038816c08203e), (75,0x78034019e0c906002a014009e04b024411c08704001c40dc050026810406c01e), (101,0x7c83a01b00d705f02dc12c036), (108,0x3b81b00d7068033c1940b8050026412808e), (110,0x1f20f607a03c41b00b8), (111,0x3e41e40f1072035c1a00cf065028013208e), (112,0x1b00d706803341520a004c824411c084)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d0028c11bc00a300030028c029400a307830028c1ea400a306b90028c19ec00a309050028c11ac00a304990028c1eb400a304ad0028c0afc00a3004b0028c013400a300470028c012400a300510037c192400df08270037c01bc00e7075d0039c1d5c00e707350039c0cc400e700930039c0ae400e7003f0039c00ec00e709bf0039c015c06bd006f8236801be00de00738256801ce129e00738237801ce12ba00738172801ce05c6007383f3801ce135e0073815c801ce00e60083828d8020e028e008381178020e0286008384a68020e01060097818d8025e066a0093800c81a6a010707e70041c020c012707e30049c07140d05008380d68020e041a008382858020e0ba6008381f98020e07a600a28039c075400e701d90039c0ae400e704ad0039c1f9c00e7094f0039c086c00e7095d0039c0a7400e708150039c132c00e701510039c0eec00e703b90039c0ed400e7096d0039c12d400e709670039c105c00e706a90039c151c00e700830039c10cc00e7076b0039c1f8c00e704ed0039c030c00e7069901a74014600a200738232801ce08ce00738262801ce0cf600738482801ce08d600738023801ce009a0073815f801ce095a007383d2801ce0036007384a7801ce05c600738172801ce11a600738236801ce10b600738491801ce0052007384a3801ce004e0073800e801ce08de00738001801ce014a007383d6801ce12ba007383c1801ce0f520073835c801ce093200738160801ce088a007383b4801ce00e6009383f38024e135e009380498025e02a2009784d48025e0426009781118025e12da0097820e8025e0a9a009780e18025e038e009780e78025e13ce0097835081f8a012707e70049c26bc012701d50049c07640127095d0049c16fc012707e30049c024c012f0351004bc0d5c012f039b004bc033c0f89009381488024e008a009380e28024e0962009380bc81e9a00e702bf0039c253c00e7046f0039c257400e702e50039c1d7400e7075f0039c0f4c00e703f30039c1b4c00e707e30039c011400e7094d0039c26a400e702070039c02741201005182328014608ce00518262801460cf6005184828014608d6005180268014600960051800d8014610b60051801480146128e0051801380146003a005184698014608de0051800180146014a005183d68014612ba00518236801460f06005183d4801460d720051824c801460f4a0051817280146095a00518017801460c8e0051841380146049a0051810b801460d520051828d8014600a2007383b2801ce029a007383ab801ce0572007381a9801ce072a0073801181b4200a304650028c119c00a3001d0028c12b400a307a50028c234c00a3046f0028c000c00a300a50028c00a400a3001b0028c00bc00a308270028c093400a306a90028c0b9400a302170028c083c00a306470028c0b1c00a304c50028c19ec00a309050028c11ac00a300490028c011c00a3004d0028c0afc00a308330028c18fc00a302e30028c11b400a3085b0028c248c00a309470028c009c00a307ad0028c257400a306590028c1e0c00a307a90028c1ae400a304990028c1f9c00a309af0028c076400a300510039c253400e700970039c0a9c00e705d30039c0efc00e706a30039c12d400e707e30039c1d5400e701c50039c038c00e700730049c0d440127061b04a0401460fce005184d78014603aa005180ec8014612ba0051828d801460066005181e180146027e005181e2801461366005183d38014606360051819a801460f6203568017c1114005f05330017c259c005f098903044006e05c6001b81728006e11a6001b82368006e08ca001b82338006e098a001b842d8006e1246001b80148006e128e001b80138006e003a001b82378006e0006001b80528006e0f5a001b84ae8006e0f4a001b84198006e0cf6001b84828006e08d6001b832c8006e0f06001b83d48006e0d72001b824c8006e08f2001b823b8006e095a001b832e8006e005e001b815f8006e0092001b800d801460486005181238014608160051820280146081200518203801460d520051832480146104e005180288024e00ea009383f38024e12da009380ea8024e04520093810e8024e043e009381138024e11f2009383f18024e129a009382348024e035a0093821d8024e096a009382a78024e09da00938146815da00eb02bf003ac1d7400eb075f003ac0f4c00eb03f300f540146057e005184ae80146137e0051828e80146132e00518265801460456005181dc8014612da0051841b81d7a005f00030017c234c005f046f0017c01d4005f002f0028c075400ad002f8028800be05c6002f8172800be11a6002f8236800be1246002f8014800be128e002f8013800be003a002f83c1800be08ca002f8233800be098a002f83d4800be0d72002f833d800be120a002f8235800be0932002f8237800be0126002f848a800be005e00d381668034e004600d3800b8034e0d7e00d381898034e073600d384948034e072600d3806b8223a012700510049c0b8c012702e50049c234c0127046d0049c248c012700290049c251c012700270049c00740127092b0049c1e94012704650049c119c012708330049c13140127067b0049c24140127046b0049c1964012707830049c1ea4012706b90049c12640127046f0049c1eb40127003f0049c00ec0127034b0049c0c740127063b0049c0e54012700150049c22f40127091f0049c11a40127091b0049c2424012700ad0049c0474012706670049c0eb40b3100758028801d6000600758469801d608de0075803a8024e05720093801f8024e006e0093801d8024e00ae035e803ac014400eb02e3003ac0b9400eb08d3003ac11b400eb0923003ac00a400eb0947003ac009c00eb001d003ac24ac00eb0783003ac119400eb0467003ac131400eb07a9003ac1ae400eb067b003ac241400eb046b003ac126400eb046f003ac1eb400eb0915003ac00bc00eb0017003ac008c00eb0715003ac0c4c00eb0317003ac126c00eb0941003ac03540d25) (ReplayFast.packedGroup 3 0x7a50039c119400e704670039c12b400e706a90039c246c00e709670039c262408a5006f8028801be1066006f8232801be08ce006f83d2801be0036006f831f801be098a006f842d801be0052006f8013801be11a6006f8237801be0006006f8052801be0f5a006f84ae801be1256006f8236801be0cf6006f8482801be08d6006f832c801be0f52006f8172801be0572006f801f801be0076006f84df801be00ae006f828e801be0696006f8467801be063a006f831d801be053a006f8044801be002a006f845e81d1200a308330028c119400a304670028c1e9400a3001b0028c18fc00a302e30028c0b9400a308d30028c11b400a304c50028c216c00a309230028c00a400a309470028c009c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f8013801be003a006f8237801be0006006f8052801be0f5a006f84ae801be0f06006f83d4801be0d72006f833d801be120a006f8235801be0932006f8256801be0c92006f8413801be00de0073848a801ce00e60083800b8020e00460083800f8020e060e008380a38020e0e6a008384af8020e0636008381898020e073205c88039c11bc00e7) (ReplayFast.packedGroup 1 0x1be00a2006f800d801be05c6006f8172801be11a6006f8236801be08ca006f8233801be098a006f842d801be1246006f8014801be128e))))
def a17 : List (Nat × Nat) := [(13,0xcbe1c5078035c140041), (23,0x7141f20f206c83581a80d00678334140098), (40,0xcbe1c5078028008203f), (55,0xcbe1c50780320140041), (58,0xfe07c83d815c09e04b010407e036), (73,0x3000fe071037014009204502080c003a019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x465000fc119c003f0833000fc234c003f046d000fc1314003f067b000fc2414003f046b000fc1964003f0783000fc1ea4003f06b9000fc1264003f046f000fc0554003f0153000fc076c003f0757000fc005c003f06a9000fc006c003f0469000fc2134003f044b000fc046410c1001b82328006e08ce001b82568006e0f52001b83f88006e0036001f812a80172003707a5000dc1eb4003702e5000dc119400370467000dc12b400370827000dc222c12590017800a8005e055e001783d28005e08ca001782338005e1066001784698005e08da001782628005e0cf6001784828005e08d60017832c8005e0f06001783d48005e0d720017824c8005e1182001780948017a00130009000bc1634002f088d000bc00ac0d790015801380056003a001584698005608de0015800180056014a00158495800560f4a001582328005608ce001584198005608da00158262800560cf6001584828005608d60015832c800560f06001583d4800560d720015824c800560f5a0015825680056128e0015801480056002a001783f88005e0032001783548005e11820017800d8005e003e001780118005e08d2001784a58005e0572001780f18005e03b6001780f08005e00be0017800b80146062a005181cd8014200bf044b002fc02dc00bf05cb002fc046400bf066f002fc0e9c0b310051835c80146098a0051838a8014606260051818b80146062a005181c9801461062005180368223a004707ad0011c2414004700030011c234c0047046f0011c0294004700270011c00a4004700150011c1194004704670011c12b4004707a90011c1fc40047001b0011c007c0047046d0011c0074004700190011c1aa4004708c10011c251c004707a50011c20cc004704c50011c19ec0047046b0011c1964004707830011c1ae4004704990011c0b94004702e30011c0e7c004708c90011c04640047011d0011c0214004700170011c008c00a302b90028c078c00a3005f0028c0e4c0625002382328008e08ce002384698008e08de002380018008e014a0023800e8008e002a0023800c8008e0d52002381718008e05ca002384198008e08da002382628008e0cf6002384828008e08d6002383d28008e0cb2002384608008e128e002383c18008e0f520023835c8008e0932002383d68008e004e002380148008e095a002383f88008e00360023800f8008e11920023808e8008e010a0023800b8008e0222002381cf8008e12ba002384df8008e00ae002384cb8008e10ba002382c18008e06260023818a8008e0542002383238008e00720766800fc0afc003f006903ab4006e11a6001b82368006e08ca001b82338006e08de001b80018006e014a001b800e8006e002a001b800c8006e0d52001b84608006e095a001b83d48006e0fe2001b84a38006e004e001b83d28006e1066001b82628006e0cf6001b84828006e08d6001b832c8006e0f06001b835c8006e0932001b83d68006e05ca001b81718006e072a001b80118006e1212001b80598006e023a001b800d8007e0526001f82348007e073e001f84308007e0892001f833b8007e057e001f80268007e0572001f80348007e00ae001f84df8007e06a6001f801c80d32003702e3000dc0b9400370833000dc234c0037046d000dc119400370467000dc13140037067b000dc24140037046b000dc1e9400370659000dc251c0037046f000dc000c003700a5000dc007400370015000dc0064003706a9000dc230400370023000dc2424003700b3000dc0e5400370027000dc12b400370811000dc2804003702b9000dc076c0037044b000dc016c0037039b04fb400660f4a001982328006608ce001982568006612ce001984bf800660532001984bb8209a002b0947000ac009c002b001d000ac234c002b046f000ac000c002b00a5000ac11b4002b0783000ac1194002b0467000ac1314002b07a9000ac1ae4002b067b000ac2414002b046b000ac1264002b07a5000ac20cc002b02e5000ac0b8c002b04ad000ac216c002b0923000ac006c002b0051000ac01bc002b02c1000ac1da4002b001f000ac0e54002b0933000ac01cc002b0015000cc0064010700230041c1aa4010709670041c270c0107024d0041c26640107032f0041c2354010702b9002b401ce11a600738236801ce0f0600738232801ce08ce00738262801ce0f520073835c801ce0cf600738482801ce08d60073824c801ce05ca00738171801ce00de00738160801ce0ed2007384a3801ce10b600738491801ce00a20073800f801ce072a00738499801ce1066007383d2801ce00360073831f801ce005200738013801ce003a00738237801ce000600738052801ce0f5a007384ae801ce0cb20073848a801ce123e0073815c801ce007e00738234801ce137e0073802b801ce0a3a00738467801ce12360073814e801ce121200738043801ce01520562800fc0b94003f02e3000fc01bc003f02c1000fc1da4003f0051000fc006c003f08d3000fc11b4003f0465000fc119c003f04c5000fc216c003f0923000fc00a4003f0947000fc009c003f001d000fc11bc003f0003000fc0294003f067b000fc2414003f046b000fc1e94003f0783000fc1ea4003f0833000fc1eb4003f0805000fc007c00e709150039c0ae400e7003f0039c00ec00e709bf0039c015c0c75001f831f8007e0cb2001f82568007e003e00738354801ce12ce007384e1801ce049a007384cc801ce10f20073846a801ce05720073801f801ce137e0650800fc005c003f0713000fc007c00e702b90039c00fc00e709bf03284007e002e001f83898007e059a001f84ae8007e098a001f835c8007e0932001f800f801ce0ca2007384df801ce027a007380ee801ce0a360073835f801ce0542007381cd801ce1266007381c081f72003f0017000fc007c00e703070039c0b3400e706b90039c131400e704ad0039c0e4c00e704cd0039c24cc00e700d70039c047c00e700db0039c1afc00e704a30039c166c00e701450039c0c6c00e703a30039c21b40e65) (ReplayFast.packedGroup 4 0x2382328008e08ce002382628008e0cf6002384828008e08d60023800a8008e0006002380cd8008e0d52002380948008e11a6002382368008e11820023809d8008e08de002382568008e0f52002383f88008e055e0023800e8008e014a002383d68008e12ba002383d28008e10660023832c8008e05ca002381718008e10ba002384a58008e1402002382938008e08d2002381358008e045e002380428008e104e0023805a8008e020a002381288008e0a3e0023811a8022a003f0015000fc0abc003f0027000fc0074003f07a5000fc1194003f0467000fc20cc003f08d3000fc11b4003f04c5000fc19ec003f0905000fc11ac003f0659000fc1e0c003f07a9000fc1ae4003f0499000fc11bc003f07ad000fc0b94003f02e3000fc12b4003f001f0011c0ae40047094b0011c2804004704690011c2134004702990011c1aa4004708c10011c02140047011d0011c23240047072d0011c0afc0047004d0011c1d5c00470991018d4007e002a001f81578007e004e001f800e8007e11a6001f82378007e0006001f80528007e0f4a001f82328007e08ce001f84198007e08da001f82628007e0cf6001f84828007e08d6001f832c8007e0f06001f83d48007e08f2001f81728007e05c6001f800f8008e10ba002384a58008e14020023816a8008e08d2002384268008e0532002383548008e0aa6002384608008e02960023803c80212003f0015000fc0abc003f0027000fc0074003f0003000fc1e94003f))
def a18 : List (Nat × Nat) := [(4,0x1ac425c06e032013c07c03001780b405201f), (10,0x32f8714140041), (11,0xcbe1c5030810407c030), (12,0x32f87141f20f1070834019e0a0), (13,0x65f0e283f41f20f1070833c118088), (15,0xcbe1c50788260082018), (17,0xcbe1c507882c0132041)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c5000bc0004002f085b000bc0afc002f067b000bc2414002f046b000bc011c002f0049000bc007c002f0023000bc0134002f0027000bc0074002f0061000bc0754002f01d9000bc0d2c002f0357000bc0d54002f0393000bc0f4c002f03f3000bc005c005304690014c2494005301cf0014c0714005300a303f14008e05720023801d80182003f0465000fc119c003f04c5000fc19ec003f0905000fc11ac003f0049000fc0134003f004b000fc0afc003f0001000fc216c003f0127000fc0054003f02af000fc009c003f001d000fc234c003f046f000fc11b4003f07a9000fc1eb4003f06b7000fc1ad4003f04ad000fc1d74003f075f000fc1934003f03d3000fc0fcc003f0463000fc1fa4003f045d000fc2564003f001f0011c1aa4004700230014c2364005302b90014c00fc0053003b0014c0d34005309f70014c1d8c005309110014c0f44005308010014c154c0053099304134008e08ca002382338008e003e002383548008e098a0023833d8008e120a002382358008e009a0023835b8008e004e002380258008e0c9a002382318008e0fd2002383af8008e0eba002381e98008e0092002380238008e057e002381718008e05ca002384698008e08da002380008008e10b6002384918008e024e0023800a8008e055e0023800e8008e0006002383d28008e10660023832c8008e0f52002382568008e0876002381fe8008e005200238011800ae06fe002b81c1800ae072a002b81c9800ae097e002b81a6800ae032e002b83b1800ae0662002b83f1800ae051e002b80fa800ae03ee002b8154800ae0866002b83e5800ae059605388014c0ff4005303d30014c012c0053064d0014c0134005307ff0014c0124005302bf0014c00fc0053003b0014c0d34005309f70014c1d8c005303d10014c1f8c005308130014c06fc09b1002382328008e08ce0023800f8008e0d520023800e8008e120a002380138008e0ebe002381f98008e0eba002382628008e0cf6002382358008e009a002380258008e05c6002381728008e11a6002382368008e00020023842d8008e1246002380938008e002a002381578008e0006002383d28008e10660023832c8008e0f06002383d48008e0d720023824c8008e0f5a002384868008e0cee002381cd8008e073a002384fb8008e0662002380cb8008e0eae002384848008e01620023806d8008e0c92002384858008e069a002380ee8264a003f001d000fc2414003f0027000fc1d7c003f03f3000fc1194003f0467000fc1314003f067b000fc11ac003f004d000fc012c003f02e3000fc0b94003f08d3000fc11b4003f0001000fc216c003f0923000fc049c003f0015000fc0abc003f0003000fc1e0c003f07a9000fc1ae4003f0499000fc11bc003f07a5000fc1eb4003f04ad000fc0664003f019b000fc0cc4003f0757000fc0e74003f0395000fc007c004700930011c016c004700170011c1924004707690011c035c004704690011c210c004702d103614007e0572001f801f8007e00760080800bc1194002f0467000bc1314002f067b000bc2414002f046b000bc0004002f085b000bc049c002f0015000bc0abc002f08d3000bc11b4002f0783000bc0b94002f02e3000bc20fc002f00d7046b40006002a0001815780006004e0001800e800060006000183d28000608ca00018233800061066000184698000608da00018262800060cf6000184828000608d60001832c800060f06000183d4800060d720001824c8000608de000181728000605c6000182568000600460001800f80006072a0001800b800060d52000180cc800060532000184078000614020001815c8000602aa000180a98000603c6000180ed8000600360001823480006109a000181cf80006123e00018027800060096000180268000613ee000180328000600c60001819880006069a000181ba800060e4e000183b4800060002002982e28214a002f0023000bc007c002f0395000bc234c002f046f000bc1194002f0467000bc12b4002f07a9000bc1fc4002f0015000bc0abc002f0027000bc0074002f07ad000bc000c002f095d000bc1e94002f0833000bc11b4002f04c5000bc19ec002f0905000bc11ac002f0659000bc1e0c002f06b9000bc1264002f0129000bc005c0053094b0014c11a40053091f0014c0afc005300290015c26b4005709a104f3400a608ca00298233800a6098a0029833d800a6120a00298235800a611a600298419800a60f0600298236800a60f520029835c800a60932002983d2800a60cb200298094800a600460029800f800a6072a0029800a800a6055e00298237800a6003a0029800b800a6129600298234800a6123e00298026800a6057e00298171800a605ca00298460800a6121200298059800a6073e00298224800a608f200298001800a6004e00298166800a60aa6002980a5800a6014a0029842e800a605aa0029803c800a6014e00298500800a604d6002983d6800a612ba00298293800a6120e00298256800a60fe2002983ae800a60ebe002981e9800a60052002b81a6800ae0072002b84fb800ae106a002b8138800ae104e002b83f1800ae030606a08014c12ec005307630014c09bc0fc5001781718005e05ca001784198005e11a6001782368005e08ca001782338005e098a0017833d8005e120a001782358005e0f4a0017832c8005e0252001780118005e003e0017800a8005e055e001784608005e1212001780598005e072a001780138005e00060017815c8005e03b6001780f08005e002e0029833b800a6073609f68011c0054004702af0011c009c004700030011c1e94004704650011c119c004708330011c234c0047046d0011c13140047067b0011c24140047046b0011c1964004702e50011c0b8c0047019b0011c065c004706a90011c04a4004700230014c0ae4005301e30014c076c005301e10014c005c005309f70014c012c0053004d0014c0e6c0053034d0014c0cc4005303930014c19dc0053006b0014c02cc005307d10014c1db40ed1) (ReplayFast.packedGroup 3 0x4c5000bc19ec002f0905000bc11ac002f0001000bc216c002f0127000bc0054002f02af000bc009c002f08d3000bc11bc002f07ad000bc000c002f095d000bc11b4002f0783000bc1ea4002f06b9000bc1264002f07a5000bc20cc002f02e5000bc0b8c002f04ad000bc0afc002f004d000bc011c002f0049000bc007c002f07e7000bc008c002f00170015c0e6c005709290015c035c005700db0015c19dc005703950015c0e4c005700290015c25bc005701b10228400a6055e00298232800a608ce00298189800a60ca2002980cd800a6032e00298354800a60e220029832d800a60eda0768800bc1194002f0467000bc12b4002f07ad000bc1ea4002f08d3000bc11bc002f0003000bc2574002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f83d28007e1066001f832c8007e0f06001f82628007e0d72001f824c8007e05ca001f833d8007e10c2001f82cc8007e08d2001f816f8007e0876001f849e8007e06aa001f818a8007e033a001f80fd8007e0276001f82848007e0a4a001f82938007e07ce001f81e28007e11ce001f82768007e0866001f8116814e2002f0465000bc119c002f) (ReplayFast.packedGroup 1 0x1f83d68007e0f52001f82328007e08ce001f82568007e0fce001f84ae8007e12de001f81fa8007e014a))))
def a19 : List (Nat × Nat) := [(0,0x32f87141e2041), (11,0x32f871408203f), (15,0x197c38a17e07c833c1600af054828413c09104001fc09e03e01b00b003c018), (20,0x197c2c00d406282a014209e04882000a804f02280a003c018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c50023c19ec008f06b90023c1ecc008f01bb0023c2534008f07e30023c0b3c008f06a30023c0834008f02850023c153c008f08270023c0b44008f01490023c164c008f05270023c0b54008f06b30023c0edc008f04690023c19d4008f03ff0023c0f6409f1004380528010e0f4a004382328010e08ce004384198010e0cb2004383c18010e098a004383d48010e0d720043824c8010e08f20043823b8010e0cf6004382568010e10c2004382cc8010e08d20043801c8010e06c6004380dd8010e0fc60043823a8010e0d460043807d8010e104e004383208010e02920043813d81f6a00730783001cc119400730467001cc1314007307a9001cc1ae400730499001cc1e9400730833001cc196400730599001cc03fc007300fd001cc21a4007306a70441400a6003e002983d4800a611a600298237800a608ca00298233800a6095a002983f3800a6098a00298000800a610b60029800a800a6055e00298171800a605ca00298236800a612460029800b800a6122a0029801d800a6007e0029815c800a60cf600298482800a608d600298093800a60f5a00298001800a612ba002983d2800a610660029832c800a60f060029835c800a609320029822c800a603f6002980e5800a6056200298014800e6127600398327800e60e0a0039823e800e606c200398232800e608ce0039835a800e608ba003984ac800e60f5a00398495800e611a600398236800e6004e0039845e800e6003e0039800b800e6098a0039833d800e6120a00398235800e600020039842d800e6024e0039800a800e6055e00398237800e6000600398052800e60f4a00398419800e60cb2003981fc800e6005600398402800e603360039809d800e6032e00398354800e60f8e00398260800e602920039837d800e60c8e003980568171a005704650015c119c005706b50015c1174005709590015c0054005702af0015c0b8c005702e50015c234c0057046d0015c1314005700010015c216c005709230015c005c005709150015c0ae40057067b0015c24140057046b0015c049c0057001d0015c11bc005700030015c0294005707ad0015c25740057092b0015c1e94005708330015c1964005703950015c00ac007304c1001cc0e74007306fb001cc019c0951002b8232800ae08ce002b8262800ae0cf6002b8419800ae0f06002b83d4800ae0d72002b824c800ae0f4a002b832c800ae10c2002b8234800ae0876002b8171800ae05ca002b8491800ae055e002b80cc800ae0296002b8252800ae0d52002b827d800ae0a4e002b8484800ae05aa002b813d800ae01b6002b8439800ae042e08268014c1194005304670014c1314005300010014c216c005300150014c0abc005302e30014c0b94005308d30014c11b4005309230014c005c005309150014c00fc0053067b0014c24140053046b0014c049c005300270014c000c0053092b0014c1e94005308330014c1964005307ad0014c1ad40053010f0014c04740053000d0014c193c005307050014c11f40053045d0014c22f4005309590014c1bec005307fb0014c0664005301970014c1aa400530909025f40036022a000d8087800360232000d835b800360ca2000d83f680036055e000d835a800360722000d84a280036091e000d84ac8003606f6000d81ce800360086000d823d80036001a002980cb82612003f07a9000fc234c003f046f000fc1194003f0467000fc12b4003f07e7000fc1314003f0001000fc216c003f0015000fc0abc003f02e3000fc0b94003f046d000fc248c003f0017000fc2454003f003b000fc00fc003f02b9000fc19ec003f0905000fc11ac003f0127000fc009c003f07ad000fc000c003f095d000fc24ac003f07a5000fc20cc003f0659000fc1e0c003f06b9000fc1264003f0479000fc1ffc003f001f0014c19440053063b0014c00d40053002b0014c07ec0053034f0014c2464005309490014c0e740053011d0014c1c4400530029001cc0664007309090354400ae095a002b83f3800ae006a002b835b800ae1012002b8262800ae0cf6002b8235800ae024e002b835c800ae06a2002b82b5800ae0732002b80d9800ae0a4a002b83d9800ae0376002b8239800ae08ea002b807e800ae1122002b808c800ae022e002b8254800ae06f2062e800fc009c003f07ff000fc1ea4003f08d3000fc11bc003f0465000fc119c003f04ad000fc1f9c003f04c5000fc0004003f085b000fc0054003f02af000fc0b8c003f02e5000fc11b4003f0923000fc005c003f0915000fc00ec003f02b9000fc19ec003f0905000fc11ac003f0127000fc0074003f07ad000fc000c003f095d000fc1e94003f0833000fc1964003f0783000fc1ae4003f0499000fc25bc003f001f0015c247c005704690015c24f40057047f0015c00ac00730357001cc241c00730119001cc1664007300ff001cc03f400730869001cc1a9c1105002b835c800ae098a002b822c800ae03f6002b8158800ae0342002b8327800ae0eaa002b848c800ae1292002b8072800ae06f6002b808a80102003f07ad000fc0054003f02af000fc0b8c003f02e5000fc234c003f046d000fc1194003f0467000fc1314003f0001000fc216c003f0923000fc005c003f0915000fc0ae4003f07a9000fc11bc003f04ad000fc1f9c003f0003000fc2574003f096f000fc00ec003f067b000fc2414003f046b000fc049c003f0027000fc0074003f037f000fc0de4003f0391000fc0e54003f001f0015c045c0057011d0015c00ac0073019f001cc06cc0073094d001cc15ac00730355001cc0504007303f90302400ae0f5a002b83d4800ae08de002b8232800ae08ce002b8256800ae0fce002b84ae800ae12de002b8262800ae0cf6002b8235800ae08da002b822c800ae0a4a002b82b5800ae056a002b8011800ae062a002b818d800ae127a002b83b0811a2004702af0011c1e94004708330011c0b94004702e30011c1194004704670011c066c004701970011c243c004706a90011c0cbc0047065b0011c1db40ed1) (ReplayFast.packedGroup 3 0xf83f38003e098a000f80008003e10b6000f800a8003e055e000f81718003e05ca000f82368003e1246000f800b8003e122a000f801d8003e007e000f815c8003e0cf6000f84828003e08d6000f80938003e004e000f800e8003e0f5a000f80018003e12ba000f84958003e0f4a000f84198003e0cb2000f83c18003e0d72000f824c8003e0d6e000f835a8003e0052000f82b58003e0366000f82928003e0086000f80878003e023e000f80238003e0c76000f81b18003e0fde000f845e8003e0cda000f836e8003e08ba000f82ca8003e10d2000f84ac8003e0026000f8007812ca008f07ad0023c2574008f07a90023c1194008f04670023c12b4008f07e70023c1494008f04e30023c0294008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9150006c00ec001b003f0006c0ae4001b067b0006c2414001b046b0006c049c001b07ad0006c000c001b095d0006c24ac001b07a50006c20cc001b06590006c1e0c001b06b90006c1264001b000f0006c26dc001b00350006c1134001b03610006c0ac4001b000d04a44003e003e000f83d48003e11a6000f82378003e08ca000f82338003e095a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8d30006c11bc001b04650006c119c001b04ad0006c1f9c001b04c50006c0004001b085b0006c0054001b02af0006c0b8c001b02e50006c11b4001b09230006c005c001b) (ReplayFast.packedGroup 0 0x1b001f0006c1ea4001b))))))
def a20 : List (Nat × Nat) := [(6,0x65f0e282bc150041), (15,0x65f0e282bc08201e), (17,0x197c38a16007c82dc1600a90508278132091040013c05801e), (21,0x197cb4c1c50bf02f015a0aa020807c03200e), (28,0x32f87142fc08003f813c07c03b)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x150006c0abc001b02e30006c0b94001b09230006c2454001b003b0006c00dc001b02b90006c009c001b046f0006c000c001b00a50006c1eb4001b095d0006c11e4001b04ad0006c00ac001b00130006c08dc001b02330006c0034001f094d0007c0104001f065d0007c03ec001f04750007c003c008700430023c09a4008f08270023c244c008f01430023c0db4008f05270023c1534008f03d30023c04d4008f01b70023c05dc008f05cf04384010e07e6004382838010e0a82004381ec8010e081601e88020c13140083067b0020c1ae4008304990020c1964008308610020c11a40083043b0020c166c008302db0020c18fc008306a70020c1d54008302610020c1544008305450020c1504008301350020c04e40083029502994003612ba000d835c80036098a000d81da80036001a004184e0801060c7e00418130801060d4e07548015c0074005703f30015c234c0057046d0015c1e0c005704650015c119c005704c50015c1ea4005706b90015c19ec005709050015c11ac005704990015c00040057085b0015c049c005700170015c1e94005708330015c19640057059b0015c0b6c005700390015c24ec005700070015c0054005702af0015c0b8c005702e50015c248c005709150015c00dc0057003f0015c0ae4005700270015c11bc005700030015c0294005707ad0015c25740057092b0015c0d340057098d0015c0d9c005704970015c0f4c005701e90015c0a9c0057001f0015c059c005703b70015c056c0057063f0015c149c0057031f0015c0e8c0057014b0015c1dc410a1001f82328007e08ce001f835b8007e098a001f80008007e10b6001f800a8007e055e001f81718007e05ca001f84698007e08da001f84918007e002e001f848a8007e006e001f80038007e0c9a001f801f8007e08fa001f83f78007e004e001f81a68007e0f5a001f84958007e131a001f824b8007e0cf6001f84198007e0f06001f83d48007e0d72001f84828007e08d6001f824c8007e024e001f83d28007e0cb2001f84308007e08d2001f801d8007e06be001f81ff8007e0072001f81b38007e0572001f82378007e0006001f80528007e12ba001f84a68007e12ea001f80de8007e0a4e001f80158007e0276031e8009c0fcc002707830009c1194002704670009c1314002707a90009c1ae4002704990009c1e94002708330009c1964002705990009c0b7c0027067b0009c2184002704690009c00e4002707ad0009c2574002702e50009c12b4002700290009c1f8c002707550009c1a9c0027063f0009c00340027094d0009c003c002702250009c152c002702730009c209c002704bb0009c09a40aa1000f80e48003e0382036c8006c04b4001b020b0006c059c0a150007800a8001e055e000781718001e05ca000784698001e08da000782328001e08ce000782628001e00020007842d8001e12460007800b8001e122a0007815c8001e0cf6000784828001e08d6000780938001e004e0007800e8001e08de000783d68001e0006000784ae8001e0f4a000784198001e0cb2000783c18001e0f520007835c8001e0932000782568001e0fce000780068001e12de000780038003e1276000f84308003e08d2000f849e8003e001e001382b58004e033a001382928004e0052001384738004e0eaa001384aa8004e0d4e001380968004e0c7e001381058004e02ce050a8007c1e0c001f04650007c119c001f04c50007c1ea4001f06b90007c1264001f07a50007c20cc001f06590007c1664001f02df0007c19ec001f08610007c11a4001f07ad0007c12b4001f07e70007c2574001f096f0007c0294001f02e50007c1164001f01cb0007c067c001f01a10007c2534001f07e30007c1d54001f02250007c152c001f06a70007c09cc001f063f0007c209c001f04bb0007c080c001f02470007c09a40a3d000783d68001e002a000781578001e05c6000781728001e11a6000782368001e08ca000782338001e098a000780008001e10b6000784918001e002e0007848a8001e0572000783d48001e08de000782568001e0fce000780018001e12ba000780068001e12de0007833d8001e120a000782358001e024e000780138001e003a000783d28001e10660007832c8001e0f060007835c8001e09320007823c8001e0246000780038003e127a000f81e88003e08d2000f81cf8003e123e000f81c28003e0e62000f823a8003e0376000f82928003e033e000f80d98003e129a000f82fe815aa000f011b0003c043c000f001d0003c0034000f03f50003c007c000f07a90003c234c000f046f0003c1194000f04670003c12b4000f07e70003c1314000f00010003c216c000f00150003c0abc000f02e30003c0b94000f046d0003c248c000f00170003c2454000f003b0003c00dc000f003f0003c0ae4000f067b0003c2414000f046b0003c049c000f00270003c1eb4000f00030003c2574000f092b0003c1e94000f08330003c1964000f07830003c1ae4000f04990003c1adc000f06b50003c003c000f04e30003c0674000f05250003c239c000f02c50003c1da4000f00290003c1d54000f09550003c004c000f00710003c0a6c000f05f30003c1214000f00070020c165400830373003e400a607ea00298130800a60d5e00298142800a60972002982a8800a607b20029809a800a6102a01e88009c0674002704e30009c1314002706b90009c1264002704ad0009c1d54002709550009c02ec002700710009c04b4002706190009c1604002702db0009c038c002703d90009c18fc0027016700f44003e022a000f80878003e095a000f84b78003e098a000f833d8003e08d6000f832c8003e0d72000f824c8003e0d6a000f82b58003e08b2000f81588003e033e000f80d08003e129a000f83aa8003e053e000f80078004e0c9e001383838004e08fe0013822e8004e117a001384ac8004e0b2e001382ca8004e09660013837d8004e0552001380058004e0ff6001383ba82012001f03910007c2464001f00e50007c0dec0081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd8093800360f4a000d832c80036002e000d84308003608d2000d821d800360b32000d816f80036000e000d800a80036055e000d81718003605ca000d849180036122a000d801d80036006e000d801f800360572000d80138003608de000d800180036014a000d83d68003612ba000d849580036095a000d80068003e001e001181a68004606be001184c680046003e001181ff80046092e0011814d800460772001180d780046096600118293800461026001181508004602960011829c8004610a20011816580046073a0011800881d4a001f03f30007c1194001f04670007c1314001f067b0007c20cc001f046d0007c1e0c001f07a90007c1ae4001f04990007c1e94001f06590007c2184001f04690007c10ec001f059b0007c0b6c001f046f0007c0294001f07ad0007c2574001f04ad0007c068c001f01a50007c1284001f094d0007c1d54001f02250007c1a9c001f063f0007c100c001f000f0009c1514002705410009c0a54002709810009c091c002705530009c209c0027014b0009c09640027027302a34003e04d2000f80da8003e104e000f80a18149a001b001d0006c0fcc001b04650006c119c001b04c50006c19ec001b08330006c234c001b046d0006c1e0c001b07a90006c1ae4001b09050006c11ac001b04990006c0004001b085b0006c049c001b07a50006c1964001b00170006c2184001b04690006c10ec001b059b0006c0b6c001b00390006c1664001b093b0006c001c001b) (ReplayFast.packedGroup 1 0xd800e8003608ca000d823380036098a000d833d800361066000d84698003608da000d83c1800360f52000d835c80036120a000d8235800360932000d80008003610b6))))
def a21 : List (Nat × Nat) := [(3,0x32f871415e041), (6,0x65f0e285f816e041), (20,0x3e41dc0e706782dc1600a90530278122036)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x150000c0abc000300010003c216c000f01270003c248c000f00170003c2454000f02b90003c00fc000f00370003c00ec000f00070005c1934001704630005c0034001701190005c043c0017011d0005c003c001700110005c004c0017000b000fc1ffc003f0353000fc1fa4003f0023000fc0f44003f04bf000fc1abc003f0395000fc1f8c003f091f000fc241c003f04a9000fc11a4003f035b000fc0af4003f0813000fc06fc09b1001381718004e05ca001383d68004e1066001383d28004e11a6001382368004e08ca001382338004e098a0013833d8004e120a001382358004e1256001380018004e004e0013800a8004e00020013842d8004e024e001384918004e002e001381578004e122a0013801f8004e006e001380038004e001a001380878004e023a001380088004e003a0013815c8004e0076001380078004e0232001383268004e0cb2001383c18004e0f520013835c8004e09320013835b8004e0d6a001382568004e12b2001384c18004e08ba001381e88004e121e001383f78004e0d5e001384018004e08c2001383f18004e072a001382408004e123e001384838004e0952001382348004e0c960013815e8004e1026001380df81362001702af0005c1964001704970005c1bec001705970005c1654001700130005c1aa4001701990005c002c003f019b01864002e095a000b84b38002e054e000b824b8002e0dce000b80058007e0c7e001f822d8007e050e001f81058007e048605688009c1834002704430009c0e94002703a90337400460c9a001181578004608ca00118233800460cb2001181a680046131a0011823e80046092e0011837d800460ff6001180cc80046032e00118354800461212031e8007c24ac001f07a50007c1194001f04670007c20cc001f046d0007c1314001f067b0007c11ac001f06590007c1eb4001f00110007c003c0027034d0009c0d940027098d04a24003e08de000f80528003e0f5a000f84ae8003e0f4a000f83d48003e05ca000f82328003e08ce000f82568003e07ea000f81e88003e001e001381308004e0bf2001382838004e0c0e0013809a8004e02720013825d8004e085e001380488004e12ce0013843b8004e0a7e001382a08004e087605588008c0d4c002309830008c251406d5000f82328003e08ce000f82568003e0f52000f83f18003e07ea000f81728003e07a2000f83ad8003e04d2000f84138003e0292000f83928003e12e605268006c001c001b04650006c119c001b04c50006c0004001b085b0006c0054001b02af0006c0b8c001b02e50006c234c001b046d0006c248c001b00170006c2454001b003b0006c00dc001b003f0006c0ae4001b067b0006c2414001b046b0006c049c001b001d0006c000c001b07a50006c20cc001b06590006c1e0c001b07a90006c1ae4001b04990006c12b4001b093b0006c00e4001b000d0007c0d94001f036b0007c0dc4001f03f50007c0f44001f09a70007c09a4001f02610007c2004104d) (ReplayFast.packedGroup 2 0x5c0664001701950005c11a40017069701984001e01a206e48000c234c000304650000c119c000304c50000c19ec000306b90000c1adc000304ad0000c0b8c000302e50000c1eb4000308330000c1ea4000307830000c1e940003046d0000c11bc000309050000c11ac000304990000c19640003092b0000c000c0003001d0000c009c0003))
def a22 : List (Nat × Nat) := [(0,0x197c38a041), (3,0xbf01fc0f207102f013c07c037), (5,0x76b08e03f01c20ae05082440b603b017008003c019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1290 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1290 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1290 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1290 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1290 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1290 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1290 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1290 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1290 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1290 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1290 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1290 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1290 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1290 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1290 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1290 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1290 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1290 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1290 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1290 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1290 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1290 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1290 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1290 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1290 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1290 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1290 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1290 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1290 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1290 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1290 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1290 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1290 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1290 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1290 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1290 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1290 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1290 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1290 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1290 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1290 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1290 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1290 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1290 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1290 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1290 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1290 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1290 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1290 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1290 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1290 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1290 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1290 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1290 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1290 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1290 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1290 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1290 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1290 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1290 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1290 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1290 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1290 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1290 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1290 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1290 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1290 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1290 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1290 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1290 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1290 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1290 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1290 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1290 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1290 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1290 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1290 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1290 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1290 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1290 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1290 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1290 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1290 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1290 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1290 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1290 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1290 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1290 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1290 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1290 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1290 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1290 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1290 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1290 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1290 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1290 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1290 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1290 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1290 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1290 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1290 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1290 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1290 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1290 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1290 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1290 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1290 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1290 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1290 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1290 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1290 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1290 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1290 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1290 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1290 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1290 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1290 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1290 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1290 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1290 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1290 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1290 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1290 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1290 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1290 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1290 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1290 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1290 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1290 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1290 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1290 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1290 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1290 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1290 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1290 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1290 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1290 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1290 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 50, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1290 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8882) : outRef i%2≠0 → outRef i/2<1290 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8882 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8882 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8882 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8882 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8882 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8882 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8882 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8882 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8882 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8882 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8882 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8882 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8882 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8882 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8882 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8882 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8882 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8882 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8882 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8882 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 10, newAt (1280+i.val)<8882 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1290) : newAt i<8882 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
  · by_cases he10_15 : i<960
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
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
    · by_cases he15_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
