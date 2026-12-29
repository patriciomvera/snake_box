import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x819e05580e8ec48150d460a2cec60a242873af602b084cd400838d8e361815c000600923b0a7b22e8ba22338a6122a839b1d2c9550e6030d1b809520c286de255c27a254c27825402020818741080c2001b55fc61d381541d0c1521cfc39d050c13e0c380c5030c0c2094820802e0130 else 0x531caa0532d5952a7d4c9573490b2435fef7f35458531151d513951e0ed43b281b14cc530831c4f5d47651d1473515821a7fb53fa039d3cc4f2e08781fe07581aa05880f60308068bef41e4c0130e917c412917b81fa074815c9643b3495d81ce0561c58d941d4ce78398ce6d39b0e5b) else (if page < 3 then 0x81ee071817a03680815df5a515de5a4d26649c9277464d195466e09581e605c559556655a1673417d05c41ad53841b505e41b906a54dd5395a120cc5a44f9b5338fa4534d65553496828319fe33a2ce893a38e8a3a46094315d55d317556056ea09e2f2152b2f1cbd554a20492a60a9a else (if page < 4 then 0x49e5b5446851a446791a3697da6a69a5a6d69b1d646381d5f6379829609dd0a6da1bee6fa58d26d858186055813664d87161bd99466559916641802630993764c593964d19325e718785e3d78e5fdd7f64e1d38c4e4a0e9839a098823a08681f2072817e04580dd5f15a860978236085 else 0x43490733e94ed33a58d9b3540c612f70aa225a89141d846f016183bb0c8021f05a40f07e19e4877f1e027815dbb7c5dd9a7549ef07e39f977dcdc687c9df2471adc297d7dbd06f5dee87d19ee77d45a7e69eda7a69d5a7d69f1a796391ef360b57c84d9ddf7715ddac77d9bdf49f127f))) else (if page < 8 then (if page < 6 then 0x1f887e11f807dd1f347b71ed07a61e887a11e7479b1e607941e4c7831e0077f1de87771dbd6094cc462d4c3100a3f506043cf46033c485ff1790b2727e45ce173483516f917f5d457405cb17135c3d6f25bb56d05a8d6965a2167b59b965c58f15f8578d5d557155b1567956c5351486 else (if page < 7 then 0x288ca19283ca0127dc9f427c89f127c09ef27289c627149c4270c9c126e49b526cc9b226c49b026bc9ac269c999264498e262098725ec97a25dc97025bc87e21d487221ac866219485d214884e212083220b882d20a882720988251fec7f81fdc7f41fcc7f21fc47e91f987e51f907e3 else 0x3c5cf113c38f0d3c30f0b3c28f093b78edd3b70e273884df937d8df537ccdf137c0def370cda9369cccc3328cab3278c9d3264b622d7cb572d44b502ce8b302c90b212c80b1e2c74b1b2c64af42bc4af02bbcaed2bb0ade2b74adc2b6cada2b64ad82b14ab62ac8aae28c8a2f289ca24)) else (if page < 9 then 0x3504c95321cc861b840d31b6c0d21b5c5cb16e85b909f8262097812f04ac0c102e80b702c05eb0a0c14e03800d0029612b84896a9581d601526d3304c893194c593144c2d3084c1d3064c052fe4bf52fc4bed2f74bcd2f14bc12ef40250034008ff03f70f423cecf383cdcf2d3c90f20 else (if page < 10 then 0x7e95d1b72b1b7a6de5aad7d4db187085d8778d1df46cb1b4973d5b3f73b97be6cf17aa5ea5ac46ad98195fe57f55e5d78b566d65a5b656d55b50ed1520d6685998d4e5944cf359b166959415cc1d7c75e1bb159119655d356b959956400a2491c8fc39fd1761bbcd4f1b8cd47350c0e1 else 0x59fc04e040544b5b496d378c923d77c116d5cfa13184a2121848211f847611c846e11a8466118845e11400f03524155c740735cab6ac1aa16ab093675e0e4a786c6ff24a070765a1cf95dc903c5d6cb4f400470130a0d634b250904b3909420adb4f49697577d35f9475bdfa975b9fa7)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x544d36c4d4c70f0b9400629e89341c549353c8492e000dcaa773577a5dcc0455ee4a652e51f7f16740153204c8031f8c7931e0c7431c001316d45ad16885a1002801700586ae1ae46b81ad86c11aec6b440ccf68393d37e2aa8c84320d6315458a552261648599564e52f45b85a996c6 else (if page < 13 then 0xd9da7122f1bdd7d0164684953f10968e565f6d7dc295c89a1e3123e6604d6a1a34a783a780dc013124229b0037299d90d490507768fcbb564697652e9d0e62eb4ea90109d09419908c4a540d64631647319872654cc8a524e4cb24a7091d1c7092d234d2d11c8c6fb019c0d721c2123 else 0x65b5cd77491d76647591c737dd6d6839e070cf95e806d8d075cd9ad223c5b223a88fa184b0a893a6cea14ea504b3430b8439a903650bd049355d2960a106e5012c95e3df4d2735a40d129a52430dc129d3485ce16c8d62701a5aab4addc9c77a8b820d69ca56a817710d8c8a72e7d750)) else (if page < 15 then 0x4a5d2940ad8a090d98044309cc2930941c53440d230b7c2de070c2e30bd033a0cfc362426d096425c33719bc1960fb8699782c10f64159087685b7c5f6985d616d8b2747423604619287879e15785d5d66f85e6c610c235073183373ec2e9618984d60dd83263bd83571fddcb7731974 else (if page < 16 then 0x34bc9422504d7d252c0af3adcd7c34e06d135bc07e3ac4d3325147331b3069e2ef06a66b64141608cf7a329126e6481f7c76258ca6991a1656882e828b9a0423401ab34a4c0f656dca6228924919b108f1a44a8e2a1c28509c0b4406600f60f483d10f5048912201dc4ef883f4b492a0 else 0x29bde1149a81d455d957c57f0f6940d137f513151752f8f6a394538040d557936d909e06dd24006c027523cc2901a149252325574568157b199d0163ff162a6ba4e55346c68169842802a6d2912978d613564d5a49702b7397c1c949c5352343489f229012035dcd7235c4eb23ac0eae))) else (if page < 20 then (if page < 18 then 0x5340d4a4979303783da9a59142ec5930fed29392c8345cd1e20d09f82c9836d00cd6333dc156f6a41bb271e49ce292088c5435c2735906655b8612d72b8f7e3460d2b2f794ff58fd5753decb8578295275489260495dcd3542935722f4e5935882dc2f392691bd08b523287082f2c703 else (if page < 19 then 0x1ec0c651ea88f5319cf713a681d22a1962f3b8d5254215d8f77c46c72f4d5004ca564a4620fa06425b21225929f02747482ea1080283957a260879e45e858c1ff0b9226d16bf2a40a335820b6421d8a3421dd660070858d172802d00b92be2398d0b29c212a6a8da975f81054460524a else 0x6794b1c49752bf4934829088ce666788742214cf8c3ca54ca4ae19e867f96e63c20669645526f1db47795b9cee267d8839560507d5ca99e91b10e571e10d9520a124f1ba135529d59f104498fc6039aaa3b38a6e35ad2644cb0c6428894a25381430503940f57fc1d31e1dcf81fd5284)) else (if page < 21 then 0x19d529223208cc2e444221040e6939ac35741ed9df4a699e01a088c0398808a30b01591fb4af9201080167f079f0d1128e63f47af3dbc6873e0d9de29c573567748f422798f030ada511aa1a9d46248f0691906268d59f867b9a47678d6264c84b1f20b097425cc9fd4b4d28667d5198 else (if page < 22 then 0x3e5974623499ec29e471d3a40ba01eb42e41f0992f4920bcc67dcbcd1c7ce672e786b04c78aa739c0d54687ce6025659e167ecc15079c7c48498d0a5b88666648cda41f0c9941c88abe1a54c216954abd22b926808946d81c0983922c16616accc2e081040e101804d0f643ec2e38e46 else 0x84d09a84c8009c5d148f82a0cba91f30db01f14e481e38e7339c48f637c88b93915a38643cfd11a581c85895a2c0afd9f022e0f6067999e76ac88eb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x8494e696925659849419c1ec0e674a20c2a30a0f7909e08c8345ca283578e5b849561c1eb0c3a849483284961253494b9541e163b267d6b0074cf5d30ec79b23d0a6567552c91d983d8234c7e23964a670db08cc1ff87b1236529b21a47ae399212536400004cdc8ca1d84e741f64e93 else 0x849612584961253998fc68496125849478c42280ff24408ef84948be343d912849475f8494717112a1258494702849406d849612529da1258496125849612584961258494e5e3488e85849524384961251a9a12526ac2e758507a5849612575899e184959d8520a12584948d48494224) else (if page < 3 then 0x8495a378495a3623ae1258496125849612584961258496125849612568d6125849612584961258496125849612584961258496125849612584961255312125849612584961258496125849612584961258496125849612584961258496125849612508c076c849612584961258494a64 else (if page < 4 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258495a1c else 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125))) else (if page < 8 then (if page < 6 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else (if page < 7 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125)) else (if page < 9 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else (if page < 10 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else (if page < 13 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125)) else (if page < 15 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else (if page < 16 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125))) else (if page < 20 then (if page < 18 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else (if page < 19 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125)) else (if page < 21 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else (if page < 22 then 0x84961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125 else 0x212584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125849612584961258496125)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4bc25b2f094cbc23fbc06202f015cb4253b406202d012eb01d80ac017ac07602f015f602f015802fb01680ac017d80bc05a02b948477480a404e009d20290138096901380940139c06e02f013e701b80a404fb80a404e007dc05e029013c8422f8408202100ce1020808403b0404201d00ce1020808403f0404201f00cc1010807c03b0807c03a019be02100f803ef808403e017be02100f806e100f806c01f7404201d006dd010807402b7404201d00dc201d00d8036100e806c02b6c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806ec806402a009b201900b8026c808403201784032017004e402e015004c201900b80562e109ae03700f805f700f805c00f5c06e01900bee01900b801f700f806402f3c05e01f007cf017803c00f7807c01e0079a02d00e8036680b401a0059a01d0068016d00e803400b6807401a00b9202900c8026900c802400b48064012007,0xabf0aa90a930a7d0a4f0a390a0b09dd09af098209550928091208e408b60889085b082d080007d307bd078f07610733070506d706a9067c064e062005f205c505970569053b050e04e104b304860458042b03fe03d003a203740347031b02ee02d802aa027d024f022201f501c70199016c013e011000e200b50088005a002d0000) else (0xfa05d02a8137e81840ba01dfa06102e8137e81840ba055fa05d02d8077e81740b604dfa06102e816f081640aa019c205902b8066a210fa88427881840a2049e20610288137881840a204fa204f0268127881bc0a204fbe051027803e8813c09600fa684b7e81b40ba04dc205d02881376813408a00dba05102681176814409a04bd604f026812ed813c09a04bc205902881268812408e009a3843f3813c0920479a049022801728134092045aa04d02481168213ba084de8212fa084b682129a0847e8211da08466800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c01c008204082031010ff01f80ec06ff80ec06e02f8203f01d80de761379d84be76129bb03d80ec0377607b01d80aeec07602b00dcdc25f37094cd80ec03e01c00dc06402600b5b81dc06e027b701b809c02fc4082031014c101880b4053c406202f014c101880bc053880bc05a029,0xac40a960a680a3a0a0c09de09b0098209540926091008fa08cc089e08700842081407e607b807a207740746071806ea06bc068e06600632060405ee05c00592056405360520050a04f404de04c804b2049c0486042203be035a032b02fd02d002a2028c027602600231020201d301bd01a70143011400e500b70089005b002d0000)) else (if page < 3 then (0x5f425f7d096df42537d08edf42330207d0368176040fa075036fd03d81b40bbf40f6075036fd03d816c077f40f606b01dff03e81ec077dc0ce05701bff03b815c06ffc0ee06701bdc428371097dc4253c40da069028f103781a40a3c40de06d028f103781b40d3fc0de04f017ef033813c05ffc0de067017ff037819c09ffc0de06b017f1037813c05ffc0e206f017f1037819c05fc40de067027f103781ac09ffc0e206f035db42b30207d03881b7e81b409a02dfa06d0328137e81c40da02dfa0710368137e81c40da065fa06d0358137e81c40da06bb48546d210de206902480a748194092029e206903280a74819c092029e206903380a6c2141c205d0288087081740b2051c205f02e80870817c0ba051c205f02e8166be145fe05f027807ff817c0b604fc205f027807f0817c0ae01fc205f02b813eba121fa05d0268077e81740aa01d,0xa330a1d0a0709f109db09c5099609670939090b08dd08af08810853082507f707e107cb07b507870759072b06fd06cf06a106730645061705e905bb058d055f0531050304ed04be049004620434040603d803aa037c03660350032202f402c60298026a0254022601f801ca019c016e0158012a00fc00ce00a00072005c002e0000) else (if page < 4 then (0x1760ab04d80efd817c0b805b82c814c096f705b825c06fee0b705380dedc14e09701bdf82dc14e037f105882a4123e20b10568247041620ad048f882c415e091c105882bc123d60bb05782aeec15e0ab045f582ec15a0abbb05682ac117ce0b7053821edc15e0a7043f382dc1520a7df050827c12fb60bb04f826f6c17609d04ddd827413608bd9050826412fae0b704b821edc13e097043db826412e087d1050824411fa209104782268412208f044d882bc12208fcf057824411f9e09f048823ebc13e091047cf824411e087af048823c117620ad04882368413a091046e682b412208dcd04e824411b5a09d04882373412208d042e48264122089a9048822410b320910448216a4122089043cc82441120878103e81840830207d0388106040fe07d020dfc2fb7f0b8dfc2837f09ddfc26f7f097dfc25b7f094dfc23f7f08eff03b81bc0bf0207f03b81befa141be84eefa137,0xaa10a720a1c09ed09be098f09600931090208d308a408750846081707e807b9078a075b072c06fd06ce069f06700641061205e305b405850556052704f804c9049a046b043c040d03de03af03800351032202f302c4029502660237020801d901aa017b0165014f01390123010d00f700e100cb00b5009f00710042002c00160000) else (0x162031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d89004c3801e1400b0107c83c41c3fe0fb06d82efe41ee0d705bfc83dc1ce0b7ff07c83dc16ffe0ef06782bfc41da0e5066f883b41d60adf907883a4153f20f10748327e41e20e9072fc83c41d20e78083841be0ddff06f833c13ffe0df06d833f841be0d7067f0837c1b609fdd06a833413b0107c83841b3f20d90648267e41c20d904cfc83841b20c9f907083641abf20d906b8327e41c20d906bf883841a2091f10688334123c20d106682474419a0c9048f8834419e091e1068833c123a20cf06682473c19a0cb045ed833c19a0cbe7064831c10f9a0c906282170417c0bc05c02c0140040ff05f82ec16f7e0bb05b827efc1760b7057e082fc1760b7fa05f02f01760b2055026bec17609b01dfd82ec15603b,0xa0909f409df09ca09b509a0098b09760961094c09370922090d08f808e308ce08b908a4088f087a08650835080607d707a80779074a071b06ec06bd068e065f0630060005d105a205730544051504e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c601700141011200e300b4005e002f0000)))) else (if page < 8 then (if page < 6 then (0x33015809802600b0031900ac04c0120058018c0056026008002c00c5702b013002e01600630015009802000a003180098020008c03158098016008c031fc09e04c01f803c0189e04c01cc03c018f004f02600e001e00c70027813006000f00633013c09802600780318009e04c010003c018ae04f026005c01e00c56027813002c00f0063f813809803f0070031380980398070031e009c04c01c0038018cc04e026009801c00c60027013004000e0062b81380980170070031e00e004981c00c180093039810380180060020004f3818009302701038015c09303000bb0015c09302000bbc0158070016004f8015809303000b380158060016004f0015809302000b300158040016004fc013c07000f004f0013c093020007b001380930200072b813802e00e004eb013802c00e004f001300930200062b013002c00c004f3c1760b702780ec06f01040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3ae057d502ae881473409b9604b,0xc360bed0ba40b5b0b120ac90a8d0a510a0809cc0983093a08f108a8085f081607cd0791074806ff06b6066d0631060205c6058a054e051204d6049a045e042203e603aa036e033202f602ba027e024201f901e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 7 then (0x3c01c009c0380180039e00ce04e01c009c01cf006602700e004c00e7803201380700240073f818009c03f01000398009c0398100039c00c004e018008001cce060027009c04000e66030013804c02000732018009c0240100039fc0ae04e01f805c01cae04e01cc05c01cf005702700e002e00e7002b813806001700733815c09c02700b8039900ae04e012005c01cfe05602700fc02c00e5602700e602c00e7802b013807001600738015809c03000b00399c0ac04e013805801ccc056027009802c00e6402b013804801600730015809c02000b00395c0ac04e00b805801cc0054027008002800e7f02700fc02300e7802700e002300e57027005c02300e56027005802300e4f02700e601e00e78027813807000f00733013c09c02600780395c09e04e00b803c01cac04f027005801e00e7f02600fc07300c7f03c013007e0380063c01300730380063f81c009803f0180031c00980398180031e00e004c01c00c0018fe06702600fc04e00c7f033013007e0260063c01980980380130031fc0c804c01f8090018fe06002600fc04000c6002600e604000c78030013007002000638018009803001000319c0c004c0138080018cc060026009804000c6403001300480200063f815c09803f00b80315c09803980b8031e00ae04c01c005c018e005702600c002e00c6702b813004e01700633015c09802600b8031900ae04c012005c018fe05602600fc02c00c5602600e602c00c7802b013007001600638015809803000b00319c0ac04c0138058018,0x118a114110f810af1066101d0fe10f980f4f0f060ebd0e740e380def0da60d5d0d140ccb0c8f0c460bfd0bb40b6b0b220ad90a900a470a0b09cf09930957091b08d20889084007f707bb0772073606ed06b10668061f05d6058d054404fb04bf0476042d03e4039b0352030902cd0284023b01f201a90160011700db009200490000) else (0x1c00c8056018009002cfe06002b00fc0400166002b00e604001678030015807002000b3801800ac03001000599c0c0056013808002ccc06002b009804001664030015804802000b2b815807301700b3c015c0ac03800b8059c00ae056018005c02cfe07002a00fc06001478038015007003000a3f81800a803f0100051800a80398100051e00c005401c0080028e006002a00c004001467030015004e02000a3301800a80260100051900c00540120080028e005702a00c002e0147002b015006001600a3301580a802600b0051c00c00300100047980c00260100047c00ae03000b8047e00ac03800b0047c00ac03000b0047800ac02000b0047fc0f004f01f80e001ef004f01cc0e001efe07002780fc06000f7002780e606000f78038013c070030007b8019809e030013003de00c804f01c009001efe06002780fc04000f6002780e604000f78030013c070020007b8018009e030010003d9c0c004f013808001ecc060027809804000f64030013c048020007bf815c09e03f00b803d5c09e03980b803de00ae04f01c005c01ee005702780c002e00f6602b813c04c017007b2015c09e02400b803d5809e03980b003de00ac04f01c005801ee005602780c002c00f6702b013c04e016007b3015809e02600b003d900ac04f012005801ec0056027808002c00f6002a013c040014007b8013c060011807b0013c040011807ab013c02c011807bf81e009c03f01c0039e009c03981c0039fc0e004e01f80c001ce004e01cc0c001c,0x1149110010b7107b10320fe90fa00f570f0e0ed20e890e400df70dae0d650d290ce00c970c4e0c050bbc0b730b2a0ae10aa50a690a2d09f109b50979093008f408ab086f082607dd0794074b070f06c6067d063405eb05a20559051d04d4048b044203f903bd0374032b02e202990250020701be01820146010a00c10085003c0000))) else (if page < 9 then (0xb4052025ac0473808e5011d500e8057a015002d500c80572015002f4032015d804ee013a804e5806c0175803c017b007802ee009003f802400f5006801650048016a009002e802400b1804e3005cc00f180166005e005e2c703d846affe07801f80e6070fe07803800fc0700307803800e60700307003300e60600267f03000fc0730207803000e60700207f038018007e0300103801800730300103c01c00c00380180081fc0ce06001f809c040ce06001cc09c040f006703000e004e0207003381800600270103f81980c003f0130081980c00398130081e00cc06001c0098040e006603000c004c02067033018004e0260103f81900c003f0120081e00c806001c0090040e006403000c004802067032018004e0240103301900c00260120081fc0e005701f80c002ee005701cc0c002ef007002b80e006001770033815c06002700bb801900ae030012005de00ac03981c0059fc0e005601f80c002ce005601cc0c002cf007002b00e006001670033815806002700b3c01980ac0380130059c00cc056018009802c,0xc500c300c1d0c0a0bf70bd60bb70b960b770b580b460b340b220b010ae10ac20aa30a850a660a460a270a0909f609e309d109be09ac099c0984096c093008e708ab086f083307f707ae0772072906e006a4065b061205c9058d054404fb04b20469042003d7038e034502fc02c00277022e01e501a90160012400db009200490000) else (if page < 10 then (0x1de0ed075f7839c14fe40ea0730390145be0d704bec835c12fe40da06b0350125b60d7d5049de82ec13b7a0bb056e082f4177f20b905bfa02f01700b20520253d412bea0a5a504af282b414b520a5042ea827412b3a095042cc825410b3609397049e3825c10f2e089043c7822410f1608587042fd03a8157e81d40cbec0e7dc0e7d40e7bc0d602bda06b025f7034819f781a40cfb40ca025da069032e7011f3033eb033e7032df02e816ef815c02f640ae017b205500add02c81579804f9816f9815f98156b8156880c403201300900450027d01e80ef901b8067901b80a6080e406fd402bd404b28057280b404b94052025a404a005,0x7b1078f076d0731070f06ed06b1069c068706650643062105ff05b605a1058c057705550533051104ef04cd04b804a30481045f043d0428041303f203d103bd03a90395037403530332031102f002cf02bb02a70293027f025e023d021c01fb01da01c601b2019e018a0176011f00fe00de00be009d008900750062004100200000) else (0x75639683a80d55501140840050012aa022810c00a00368832e8320091da8e820f203975707901cb880bae200eb880b6e200dbb583f80fdd58e5fc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c0840030012dc15c09e02f010406e030017808003e00ebf01fc0fa07a038817807c02ffe07e03c01c20de06e03401800a09401940920380148098011fe0f2077839019e0a2f907903841b40d90497f83c81be0d404f824bfc1e40df06a033c1253a03d00f807803b015006bf01da0e706602b2a01260288003e41ec0f107282e23c04f01f008003e01a00b4780b205701f008003e01a8f01780b603e01d808003e016be050027c12608ef507402c01520a6af051024812208f0425c0100071034013c092030017dd828813e09b0430212020c104f01e00e006000f4041820ae03c01c00c002e8f017807c02000f806802d6004001840bc05c02800825c06e01f00c005e02a0135f80fe07a03b01b80bc03eb801f40ea07103701740a0030bf02000fe07a03b017807d7004001c40d806802800c3e41b20c90600180080018de05f028013e09a04b6082ec08203ba2049022810c084f907a8357e41ea0e5ef07582afec1de0ebed07582afec1da0eb,0xe770e450e060dc70d950d630d3e0d280d120cfc0ce60cc10ca90c910c790c610c490c310c190c010be90bd10bb90ba10b890b4a0ac00a5c09ec0995094c090308ba0871081a07de07bc0772071b06c40660062405e8059f053b04f2049b044403ed0396033f02e80284022d01d601800137010800cc00aa00880066004400220000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x3fc1dc0db068033c19a0c602778830417c0bc05c02800810006082f81780b80488102a00ec06801f00dc0640300148098048016a803400f007003001680a80520260064c0160088024010006802800c0049781d007603801900c005e02d014808403bf808003e81e80e806c01f00f007602a00d4001fc0f407603700f8070037019009802d0007f03d01d80dc03e01e00ec05401ab601c00da06a0320130059e80dc03e01e00ec06002f01500980350802400600200090030013c81e20ef072033c145f20f107703b01a00b0f106783341520a20500248122084cf051024812208f04243009802c0080034014004dc06682f013a09a042ce80fe07d01f00f007602f016807c03b40060020008203c01b808003ff80fb077837f901a80cc06402d01580a80220097203501980c8022009002800c004bb81c80d4066032008ade07203501980c8022b481c80d4066032008a9607203501980c8022a381c80d4066032008a4207203501980c80228681c80d4066032008b901680ac05401100480140060025dc0e405a02b01500254b03901680ac0540094340e405a02b01500250903901680ac0540094a015004401c00c005402400a00300121a022009002800c00484808802400a0030013500e805c02c015408803c01c00c80480149b81d007803801900900292f03a00f007003201200525207401e00e006402400a5fc0e803c01c00c8048014a081d007803801900900291d03a00f007003201200531b17e415c02ebf45d105600b2fd1744150028cbc6350600102e9169c14409e011007ae916a4144022ba05a7051008b811bb41c0060d60687067013ad415fc13801cb5057f04c0063971c0c1cc0e40330193961c5c1cc066e587030720193581a1c19804cafc555049004bb51cfc1e40f003901c3ab1d041e0070,0x14ba1457140113aa132012a3123411a9111f109510180fc10f450eee0ea50e5c0dec0da30d4c0d030c850c210bf20b830b140aca0a800a3609ec09a20958090e089f0855080b07c1077706fa06b0066605dc0585052e04d70480042903d203a0036e033c030a02be028c025a022801f601c401920146011400e200b0007e00320000) else (if page < 13 then (0x12e01f00dc06002f01500a401d0007883b81d00e10578247000e804101f00f0070032018009003a019e203e81540a504f826b811abc1b40d606a74037681a80cc064e046b1e2031408bc408f00f804001f00c80380172e03700f806e03001780a8053d80bb05802b4144092046021ab4144092048823410d69813801cb4c09800c5a804e02600380188003f81f40ec06c02e013c07c03c01df702f815e0aa053023b8813602f815c0820268c02600b005701c00dc04001900a5801c008003e81840bc0580100076f812c04001f40f407102080f005a02aa082700fa03c01c00c806002d010007400bc80b405401b80880320170050012f80fc04001f40e806102d80f00777c08e027010007d02d80f007602000ed5400500180091c030815407601f00eee02f014009d04d0232f80fc04001f40d806102d80f0077e00c004001c40dc06c028010407c03c01c00c3e41e20e106f0370140091bf03f810007f03d015c07c03700fde02c015a0aa0520233401900b005402801300910460213f80fe07d03b01b809e03e01800bc04c01fe200cf880e005702000e206001800bc03f2f03f81b80d806b02500ec0550802400dc03e0170080024009e40ea07202dc1520a7eac70303881bc0c802fb802000e206e03401340617c04001f40e806c02e00f2a013003801800a404c02000c805800b7e04001fc0f407103380f806fd58e0606a0330193f01c80de06a033019009c02e0114d80de06701f00e006e03200b75638181c40de064027f1023c05e020807c034019b704001fc0dc06b01f00f007603701800bc0352e03700f806002f011df010007d03d01c40ca03ce204d823c05701c009804001f00d4001fc0f406e03380f806e032014805bd01b007c03b01800b405402400d71026c07f03380bc03e019bf02000fe07303700fb8813603f819c07c038017805a300f907b03a017009803c01d407002000c805aa202f011007c02400f0027202600e806c03401940780380190080032016002dd007002600c0018dd86af,0x172116bd166615dc15921553151414fc14d91475141113ae13651340131b12dc125f121611cc115b10ea106c0fe10f720f010e830e510e070dbe0d4d0cb60c600bef0ba60b360aac0a960a2509c1095d091408c80871081a079d073906fa068b062705db058404ed04a3044c03db035e02ef0298024e01ea015200fb005700180000) else (0xbe050027c1340960477402e01600a90530293c01d20e60720320151f80ed07503901980acec05e02c015a0a40467602f015a0aa0520233b01780b005682a8149e40ef0748390157c20cf04f824c1230007c83a01aa0c505c47813c05e01d808003e0160077102fc0e1060027c12609103e817a3006102b80dc040019004703079008f880e1060027c12607ee20274127f808003e81e80d805501e00e006402400ceb1049ff02000fe07a03380f806e03001780abab1c0c0fa06d03300b7a01c0e000fa07402d80f807803b0150076580ac03e819407803001680aa5c0ae038819c07c03701800bc055c40498106fc0fe04001fc0f406701f00dc05f800a804001a008203e01e00e00600290130092e807101bc093048807b8812e03881ac07c03001780a7f816e08003f81ac08203e01d80dc06002fb401e00e006903301900917e04001fc0fa06701f00ec06e02fbe04a015008003e81e80ca03c01c00c0052026be02000fa07302e00f27412c03d00f807803b01800b404800ba082ec10007d038810407602d00af2035019006e0290138048014004be04b017608003e81c407803b01800b4037c40a082000fa06501e00c005b2c03e81ac07803b01800b4049c409b01640ae0410135040fa06501e00e0064014002df02380fc05d827010007d02e00f00760250100076f80fc04001fc0fa07403600f00774107f02ec16e0ae04001fc0dc03e01d80dc06002f00772e38185f01e40f0073039010007d03d01980792c02680f006002d0150093c41d60bb05802b4149b00b8050026412c0948003e41e40e106f034019a0a00490182aa00bc03e00f0027903841be0d4067824a000fe07d03701b00bc05b02680fbab1cb41ec0f207703a81d00e40630298145c4059f9035019e0be050027c134092047007b0008203e01e00e006002f015009804000eff07903bc1c80af0517903841be0d404f824a8813e092048823c109800ae04001b808203e01e00e006002f013003a3809c02e010407602000f80740335809c04c010405802100ff10126081,0x177c173316ea16a11658160f15c6157d1541150514bb145713e6138f136a132012fd1273125b11de1192117a110a10a6103510120fa10f0a0ebe0e5a0dd00d790d080c700c260ba80b370ac80a3d09d90975092b08c7082207b106ff0665060e05c5057c04fe04bf047604060379036302e6025c021301ca018100ea007900230000))) else (if page < 15 then (0xbe02000fa07a03a01700797c03e81e80e806c02e00f23805c01e00740340140065700c005d02d015009801c9701b807c030017809801d0c026007002000d0050012c008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e005202601200225006801c00c00520260124b00d803c01800b40540249601b007802d01500900192c01e00c005a02a01200325003801800a404c0240044b00d803c01800b404800ca601b00b805002681280191e02f00f803e01a00b003a3c05e01f008003e0160074b80dc03e01780a804c00eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e8c016007002000c80580291801c008003201600a002240060020008403c01c0084700b803c0100074034014f907b03941b00c905c4580ac01e00c005c00db80bc04e826812808cdc05e028013a0940467f03bc1d40e606702bb801800a104f02701319c0ae04f023c114086e805c02c01520a60447402e01600a905202232815409a0470230117e00c005882b81580a8a501a809c04c025802a8c066027012008e006ec06e034019a0ca0464001f20f607a03a0171f20f607a03a01b00b88003e41ec0e806c02e2f808003e81e80d805cfa06f03701b60ca04d7f83e81ec0ee06f02fae014009904b02501114a02d013809804b0054a00d00300148098011a00b00488238118088ee05f02c015e0aa0534b00d803001680a8019d00d80680324188088d805c02801320960446802c01400910470223401400910470230111a00b0050024411c08cd0058028012208c0444001c20de06c03401410007883b01d00d00584001e20ee0740340161bc0be050027c12c08e,0x13d4137d132612cf1278122111ca1173111c10c5106e10170fc00f690f120ebb0e640e0d0db60d5f0d080cb10c5a0c030bac0b550afe0aa70a500a0709bd0974092b08e208990850080707be0775072c06e20698064f060505bc0572052804df0496044d040303b90370032702dd0294024b020201b90170012700dd009300490000) else (if page < 16 then (0x25a07403601a00ca0440124bc0f405e02e016c09401a9481e80bc05c02d81280357f03b01b80d0067023009afe07a02f01700b604a00d5fc08802400a0030010005be81e80dc06c03581280557d03b01b80d0067023009afa07403601a00ca0440125f40e805c02c01540880148e81d80dc068033811804d0904a015003801800a80128207a03701b00d604a0155040e806c0340194088024a081e80bc05c02d81280354103b01780b0057023005a8207402e01600aa04400a4700b803b010007c03a014bf01fc0fa07102780ec03f1c03e816c07602000e8053880ff07c838413e0939401a0060029007801fa01700b0054829010fc403f81f40e202f016cb00d803c01800b40477c03f81f40e206501df283341780ad0550233880ff07d03e41dc0deff075833c19a0bb056dd828013a094048822fc41ca0bc05682a8123c20c905c026412c091bb01f80f0077033015a5803b01780b405200cba00e004e0180039f20e104c824c123800a8034012408203e01e00c005202600f80665011805b82a00d003701800a404001900450417608003e81d00d803b01800b40490007d03a01c40c205e02680f0041a00cd05802a41440a0049024411d0007c83c41d00d806802e01600a28f017807c037010007c034019bf01fc0ec06e02d813c07c03b8c012407002000c80580297004001c40d806802780c23006102b80dc04001900a5f010007d03a016c07601d96013407602f01680a403b2e03700f806002f013002e3805c01e008003a014005d780fc05f02d015809c01e8c016007001900b00500110e02700b802000f005001a4006002000840380180084800c002100f007003001090018008002100f006002150038014409c04c0240042a006002881380980480085200d0058028012408c008a601b00b805002681280895803c01640ac0540240062fc08003f81e80ec06e01f5f010007d03d01d00d803c,0x15d2157b152414cd1476141f13c81371131a12c3126c121511be1167111010b91062100b0fb40f5d0f060ebc0e720e290ddf0d950d4b0d020cb80c6f0c260bdd0b940b4a0b000ac10a8509ee096308e5087508050794073006cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xe203f018009c04001f40aa0410100077e41ec0f407883841b00b8be02000fe07d036017007728038819407003001480237601680ac054d620d702d0153a003800d40660320182e982b00597ec15c02ec6e0c002065f064012344833809da2419804cbf00ac0165f805400a32e03000818d015c02ed620d606a01580a97e81580a801600a31a071015c0ac04001fc0fa07101870235784600c205a01b8080032008be02000fe07d030815407803be204a023005801800a404001900471006002f014808003e019005d040ca05901e00e006403001480980333a035816c07c03c01d802f0010005802080f006e01f00c80523c06102b80f806e02000f806a3005802a80dc04001f00cf0235781680ac054e046c306a81680adc08d5e0d702d015376004fa083c81e00ae03800bb58033815c04e0176af070024c0c1f20f405e02b415209396013407802f01680a805328038819c06e03001480923005801b808003e01900a4001e20eb0740384152091a080ec06002d01000740177c07e02000fa07a02a8076f808003e81b00c205501e4700fa05501d808003e01d97013c07c03001780a804d280340194070030014809a5007103280e00600290135f010007d036016c09a03b8e017007801f00e80500192c03e81c407602f01680a65003701800b40520260045f010007d03a01c40d603bc105f02ec1520a004881025004901c00c005202601247013805c02080740340198f013c08203700f806803329023009802c00e004001e9207603701a00ce0460134b40ec06e034019c08c0269481d80dc068033811804d4d03d01b80d806b02500aa7607a03701b00d604a0154bc0f406e03601ac09402a,0x134812ca1274121d11c611941162111610f110cc10a71082105d103810130fee0fc90fa40f650f260eb30e400ddc0d6b0d070c890c320bc20b5e0b070ac80a890a4a0a3209e609a70975092c08d5087e082707d00779072206cb0674061d05c6056f051804c1046a041303bc0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 20 then (if page < 18 then (0x75638181f40da066026df01780ad05502300fa07a02e00f004b7c03f81f40d806102680eeaa83301800a20260102000f907b03841aa0b8f907903c41c20c905c028013e092ed46af03501980c9c407e03000fe07d026810406002d00672e38187102000f907a03c40fe0770325a706602b814404c0175d0051027012401cd621c40bf05f01f808003f81f40c205602a00fa5004901c00dc06002f01480938817e06002a00fe07d033810406002901255506002881300920200062aa830014409c04901000395541800a204f024808001ee202000fe07d037017806002f015003b5783c80e406a033019004400a00300135887102fc17c07e02000fe07d0330187880fe04001fc0f406701800bc05babc1c006002d01580a9f20f206d0364132092e204001f20e806c02801330007c83841aa0d006682838814107e03c81c00ac054027012407f030010406001cb5055507f027012407e00e55507f028813009203f0063c81dc0d4068033c19a0c9057827c12404ef906a833419209d97013c07c03b01800bc05a026e046af009f0235781cfb51c0fe41e40f107503a4145d58e061c40a082000fa06601e00c005b2803400e006e03001780a40494102e815407803801900928208003081780aa03c01c00c8048020f207703501a00cf066832413e092047013bb51abc0e406a03301935881680ac054be04b010007d03580f0076030016dd0051027812401ef907b03a01aa0c905c70235781fc0be054027f0235781840be054027df01f808003f81f40e804d01ddf810007f03e81b80bc04101df10147fe0de068033c1940af048813b880ff07c8304122040e205f023809c04001f40d80610208074033b80d803b01b80c005e02d014db825c07e03801a80cc03e01800bc054026e2050410007d030808003a00ce046af07001840be05400fdf010007d03881ac0b803be046af08c01840b403701000740320168e02700c205b01d808003a0198c01840aa037010007c0331e030816c07c03b010007c02dc08d5e0e002f81680a801f8f017807c03b010007c03a016,0x17b3176716e91692164615fc158c154d14cf144f140313c4132a12c6123b11e21189113010b210320fb20f410ef50eac0e550dfe0d4c0cf30c9a0c100bd40b700b4b0b260b0e0ac50a4509e1098a090c08820836080407930754070b06bf0673060f05ab0595053204e8045d03fb0370030c02b3025c01dc0178012100bd00640000) else (if page < 19 then (0xe2038015c09804001c40c003000f8062aa83801580a20490180058022ba40a204f026003c018e202000fe07a037015c04c019aaa0e00570288124060017008ba01bb43880fe07e02000fe07d01800bc05b0007d03d019407803001680aba01bb438808003f81f40ea06a01800bc052008fc04001f40f405501e00e006402400eeb10700182aa82b81580a204900b8059abc1c007f02f815009fc4070030015c09e04001c40c00400187c839419a0c9056fc83d01ce0d806482e016f1d05e02c015a0aa03e81e80e805c01e00e0064014e046af03f817c0a801ff207303901bc0d0067833415e0a2047013aaa83c81e00c005102480e0040eac70303f81c40de064d6217e04001fc0fa07a037015009e03e01bf4037681f40da066016ed833417609d04a0233811abc12774014409800c5f010007d03981b0079c40a081f80e806f03601a80d006502a013809804801c00c0052004e046af0b0038010007d02d015004001d00bcd80ce05701f00e006e032013007ef817008003e41ec0b804001f40e206e03580ec061a1c1e40cc04e01a80cc06402600735883c80d406603201680a974814409e04e0078039e40a204f02600d40660320078031abc2fc0f203f81f40e206402f01680a804101f00ec06f7e07f02000fe07d03701800b405402700f807603700f004aaa82b814409804900b80318007d030816c0a004101f00c004001ff005e82ec0e002c00e6af0780350126070be03c01c008003e81cc0e003c00ed5507903c014409c04901c00395541e40f0070028812407003055507903c014409e04901c003d5541e40f0051026012407000c5d22aa83c014409c04901c0039748aaa0f0051026012407000c76a35781f40e206d0334a0070030014808c011c80c005f02d01580a804e00f004a3005801c0080032013f207801c80e005a02b015002400a0030013a001c80b405602a00480140060025f810007f03e81b80b604f01f58010007d03081540a002000cf40376808f880fc06002000fa055020808003bcf8ddbf20f207883841a80cf0648280125f80f907903c41c20cf066028013a092fc07c83801980bb05c02c815a0a205002741280920435f810007f03e81b80bc03b017fe02000fe07d03a01b80d805e01d80dfab1c0c2fc0fe04001fc0fa06402f013c07c03b,0x1a5019d2196c192018bc185617c9176616cc164f162a15d11585150714cb147513d0138412fa1294124811bb116f1126110110cf10850fac0f1f0eae0e090d960d3d0cf10c810bcd0b0e0ab50a3809ef09b0093f08d90873080d07a7074106db068f064505d6058c0502048f042b03c703a20331031902a9022c017b0117009a0000) else (0x3880f204f8274124091fc07c83c81980c004f0274124091038018009c04000f5f010007d038816c09a03bbf02000fe07d038816c09e03ee0617e0be03c810007f03e81c40cc05b01f00ef880fe07e03e41e40e0060027c1220600200063811abcaa811803081680a8037010006401e00aeac7030e2050410007f03e810407002d014f101f20f2078833c1920ad04c82481237403880af04e824404401900beae0e203e41e409d0488130031d042f80f207802000fe07d02e00ec05bac0ba21c407c83c81e20920488130059c0c38817c07902f01600ad04602000fe07d02e0137819ac0d0e17e07c83c81e20b004882000fe07d036819809a03ef206b03341760a004e8248123c407c83c81e20cd0568248123a2438817c07c83c81e20ad049024410007f03e81d358071025c0ec060029012206e026010007c02ce204d823007601f00a404a02000c8058029e40ec07303701a00cf066832414408ceac7030be02000fe07d03a01c40cc03bcd04c024411a02c00e00635707101b80920488130038018eac7030e205041e008003f81f40e98d8ba20ec06682ec12202e0167c83c81e20e106e027c124091eac1c40bf05f026c0f907903c41c20dd04c024410007f03e81680a804100c70234383380fe05f02a75638185041f20f006c02e010007f03e81c40cc03e01d80c3ab18d8ba21c4078030416209104001fc0fbf20f207883841bc0a004e8248123d58e061c409701fc0fa071037019807003001780980292e03881b807c03701780a80537483880f9079038413e09204880700318d8ba20ae05400dc04fd583880e005c028013009104001fc0fa06002000638185f82f80f204001fc0fa07102f00f8077ac0d0e17c05e028013a09104001fc0fa03b00af101f20e10608244081d58e061c40be047013808003e819809a02000efc83c81e20e106e028013e092048d5408e00ec05a02b0100074034006f206e03581760a004e8248119b00b70500264122087f207083741ac0cd04963405702b007602bbe047010007d02d80ec04001de205f826c07f03e815c082026e806ed0be02000fa06f03301840b603be820f207803000e0040e407003681a80cc06402600b0045e40e004e02480d40660320180039e40f006601f40e006d03501980c804cf207803380e006a033019009de40f006401c00d406603201235819741e80f207083701400990490138098048e046af32e83d81c20de05b828013204e0260123811abc38817e0be02000fe07d03701b00c10007f03d01c40ce03e01b80c0052008ba40a204e0260038018f907282e01600a90537902b814409803501980c802e00c4001fc0fa073037017007c03c,0x1e5e1e141d631d0c1ca81c0e1b761adc1a4f19d1196b190518851805175e1690162d15c91522148813fd1380130012aa124411d1116b110810130fc70f060e790e090d550cf10c710c250b7e0af10a570a0d097309030890082d07e4079b075c06f80694061405c8055904e9046c040903a6030c027201e50168011c00d300630000))) else (if page < 21 then (0xdd85540e202600fa04101800bc05202000e80640297c04001f40f406102a80f2820dc05e027411806102b80f806e02000f8066c008003081700ae02000f80678807d03c01c40c205b02080c005e02000fdd00e203c813a09200f0043880fe07c83c815c09904901f805c01e0085c025c12805e02b815a08c04001c40ce03e01b80c005e029b802000e206702800c005e029e046af0e204781c009e03081680a802000f803b880fe07903801820ae056024410007e03e81c40c004001c00c3880f90790274132092048df00fa07a03a01b00c203ce203e41e409f04c8248123c08d5e118030816806e02000f806402955038812c094047823009e01f00f007003001680a404001f00cf6a357871028207d038810406002d014d540e204b823c04101800bc04001f00c8013880f9079038412207d0104a007003701800a4048019003f102820fe054026010007e03e81c406002d00c7102820fe05602a013c09204001f80fa071018007bf81580a804c01f808203100c4b01fc0cc05602a014409c04c01f80fa03c0180063880fe07902bc15a092048f101f80f9079038415e09c04902440fc07000f00638812e08f010406002f014808003e0190075f010007d036015409a03cf207083581760a004e8248119d0038814107f03e415c0a004e826012207e03e81c408203000f8063b51abc38814104001f40e203e01800bc05bc40a0815c0820260100064029da8d5e1c40a082000fa06601800b7880fe07e03e41e40f10708270132092048f02357871018009c03e81c40ac0410100077880ff07c83c81c209203f7102000f907903c41c20af04f8270130092048f1026c06702b80f804c019e8070235787102f813a09b02000fa07a038816805e01d00d0067401600a9051028013e09204882338807f03e8083c41d60bb0568290123c408e84001f20f2078838415a0aa04902440fe07d03001700b604001c0078029c407c83c81e20af056827c1257e03f81e80dc05702780f806ff40f406c02a813407803801900900330007c83c81e20e8068033c15a0a2048e870e205f82000f907903c419c07f03e81d40bc05a02b00be000fe07c83c41c20ce06482dc14009e048c001f20f2070837019e0a00490246000f9079038419a0bb04e82481230007c83c81e20ee06802b41440918003e41e40e106682e0132092048c001f20f2070833413e09204881835803301800ac03e81b4081d58e061c407c83c81e20c004f024812207d036819808001ee061c407c83c81e20c004c024812207d0368198080018eac65e0e2027012208003f81f408001e00e75631b07101e00c104e024410007f03e810003c01ccbc1c4060027008001cbf03e41e40f1070836817009f049024410007f03d00fafc17c07c83c81e20e106d02e013a09204882000fe07d03d00f8079f20f207883841bc0da04f8248123d58dda0f907a03c81e20da05c02480fe07703501900c0037,0x2134208d20361f9e1f3a1eaf1e561dcb1d0c1ca81c0e1b421aeb1a941a3d19bd18ef186f17e2178b1727168f15ea158714e2148b13e6135b130412a111c6113910d510620fd70f4a0ef30e5b0e040d360cc60c960c4d0b4d0ae90a850a09098b08ca083f07ce075d06ec067b060a05b104f0043c03af030802bc020a013100c10000) else (if page < 22 then (0x1b68d5e1c407c83c81e20e106702bc13a09103d01b00d605e02a013c09a049016f101f20f207082a81400990488206aa071014009d04881f40f407403600c005a02a014807c033c407c83c81c20cd0578274124091fa07a03a01b007803801900c005a02401080778807f033813c09203e014805b8810007c83c81e20e1057828013a09204881f40f406c03280a7380fe07a03601ac0a004f02680f807803b016808403f9c0c806002600fe07a03b019c08003e014809803e018fe07a03601ac09e04d01e00ec05a02400667032018009803f81e80ec06702f010007c0290130063880f2078839015e09d049024411bd58e066b107f033810007d03601980c805e02a013c09a04901f00ef5783e41e40f1050027412409103f81800be05400ff101e20cf0578280124091d5e0e003f81800be05400ff1010007f03d01c40ce03e014805bab1c0c38808003f81e80e206701f00b4053d58e065540e202a010007f03e81c40cc02d014808403ff40f407403601700780380190090029c407c83c812207d0308102e807101f20f204e0248122061010807b58871010007d03881980b803e01780a758871010007d03881980a002f014809b880f907882a4140099048f5638187101fc0ae04001fc0fa02f01680a78812c050027412806c01e00b404801bf106682bc1440a004c8248123c407903c015e0ad0490247880f907902440fa0400105540148064014009e203e41e40c004e824812204001600a0031d5cd63ac4047ac40e7ac4027c407903b01cc0b005682335807101f20f2060024409804001600a3880f90790300130092048813008002c0140063880f90790300138091026010005802800e71026c12e03380e006002f015005b880f9079030013a092048810005802800f6b10e205f00fa071030817009a02000c8052c008003881840b805b0278083b01760ad05502a4123800bb055027812208c02000b005001ee202000fa07402e009004001d00cf5638185f010007d03881980b803beac7032aa071013008003e81c4060029012808003201600a002bab1ac4aa81c403e81c40c203001700a404001f00c805758871023c06102a008003e01a00b7c83701aa0d006783341920a20490244111c407002000fa06102b80f80700260100074033d58e0607d03881b40cdc407f83e41e40f10497101fc0f907901f404155038814103e810406002d014806402e009e205041fc0f204f027413009204001f80fa03e01c00c005a02900f00435807102820f9079027412409104001f40c205701680a404001e0087102820e003e81a80c806102b810405202000e8028009c409704b025007d03c01c007c03801800bc05a02900c00438817c09704b025008003f01f40e003e01800bc05a02900e006402155038814105702000fa06102a80e006002f014808003fc407c83c81e20ad0548248122028,0x20911f8f1f1e1e5d1dec1d561cf21c261b751ac41a3b198a1919183e1797174016e7167615e9153514b9146213e2136212e2128b11fe1180111d10c6106f10300fa50f8d0f750f5d0f450eee0e6e0dd60d4b0cda0c4f0bc20b5e0b150a980a2709b408e6083207bf0735069d0651060705bd0530044a036f02bd01fe012500710000) else (0xe203e41e40e0060024812208003f01f40f407103701b40a804001d80dc06002f014809003bc407e03e41e40f0060028012409104001f80e2060026010005e02c00e7101f20f2078030012409103e81b008155027412e03d01b809e03e01e00ec05e02a0130013880f9079038415a0a40500264124091040f100fe07a02b813c05e02900cf102000f907903c01c20c0050026412409103d01c00dc04001e00bc0540290120077f810007f03d015c07c03801b80c804c01fd006002c015a0a2050024812208e02000a00317e03880f9079024812202c0147101f20e106002c015809102000b0050018bf01c407c83c815a09204880a3880f907903841800ac050024812208003f81e80dc04001e00c005e02c014007403197c3880f0070830014009103f81f40e206901780a7880f207803841800ac05002440fe07d03881a408002f014f101e40f007083001580a004f02440fe07d038810005e02900cf101f20f2070030015a0920488180080028eac6af2aa07101c007f03e81c40d806001780a404201d00cdf80e203e41e40e105002641240910147101fe0f6079033c19a0ad050027c123f80f907a83801980bb0500274119c407c83c818009204881f408002eeac7030e203e41e40f1070837413e09203f81f40d804f02681240520240108064029fc0ec06702781240700370148090011c407e03e41ec0f207803841bc0cd06002b81500a004f82481220608003f01c20cf06602f817609f04e02478817d036017007802d012007402800cfe07e03c81e00e106783341800be05b828013e092048f5635795503880e005402000fa07a038818007c02d014808403a019bf01c407c83c81e20d0067032015c0a004f02741240910167101f80f907903c01c20cd06002a414009d0490247880fc07c83c81e00e1066830015a0a004e8248123c407f83e41e40e10497d03601940a004d02480f00700320148090042019,0x15f414cd13e7136912c2123711d310c6103c0fa50f3f0eb40e4e0d410c9a0bdb0b0f0a8409c3094308c5085507e406d5065905800502048403d302f80237019200ed00a30000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1442 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8500 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000204000100000001000000000006000164026000001000010881821020000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8501 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8501 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8501 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8501 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8501 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8501 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8501 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8501 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8501 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8501 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8501 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8501 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8501 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8501 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8501 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8501 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8501 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8501 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8501 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8501 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8501 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8501 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 34, refAt (1408+i.val)<8501 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1442) : refAt i<8501 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8501, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1442) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8501, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1442
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55f004ec2b5c013b0ac5004ec09c4013b0493004ec0aac013b0263004ec18e4013b00dd004ec1d2c013b0793004ec09bc013b0017004ec2c94013b05ef004ec1304013b0575004ec2a54013b0673004ec1594013b0587004ec1584013b0b050504400fe1632003f8042800fe0ada003f802d800fe091e003f859f800fe007a003f8048800fe028e003f82b8800fe02d2003f8156800fe0266003f809d800fe0146003f8430800fe0abe003f82b1800fe15ae003f8562800fe04e2003f8249800fe0556003f8131800fe113a003f831c800fe0ae6003f82b7800fe01be003f804e800fe12de003f8082800fe08fa003f8037800fe007e015d82ba805760292015d854a8057612f2015d8025805760ce6015d846080576108a015d82b2805760b0e015d82b0805760b3a015d82ab805760aa6015d82cb805761152015d82a8805760416015d8586805760b0a015d82c9805761586015d84fc80576031e0762801fc12fc007f060d001fc2604007f003f02d4405260ae2014980828052600de014982b980526012a0149823e80526010a014982b68052600b60149824780526028e014980b480526055a0149809980526025a0149809880526027601498051805260c72014982ba805260b8a014982e480526152a014983c78052612be0149859a805260a96014984228052603260149807b805260eee014983fb80526002a07308082c0214020b056d0082c016c020b01470082c15c4020b01690082c0ab4020b013b0082c028c020b04930082c26f4020b05e90082c064c020b046d0082c00bc020b00330082c152c020b060d0082c24e4020b05750082c2a541149009d82b6802761632009d82b8802760146009d859f802760276009d801e8027602d2009d806f8027600b6009d8247802760122009d80a3802760266009d8096802760262009d8430802760abe009d856b80276158a009d8138802760926009d81558027604c6009d831c80276013a0105823e8041601ba010583a5804160f260105813780416002e01058592804160bde01058260804160aea0105854a804160ce6010582b2804160b0e010582b080416160a0a08806ec041401bb00dd02e24037e010a00df81568037e0d9a00df80c7820ca01bb0499006ec127401bb077904c0402761632009d8042802760ada009d802d80276091e009d859f80276007a009d804880276028e009d82b88027602d2009d8156802760266009d809d802760146009d8430802760abe009d85628027604e2009d8249802760556009d84de802760bd2009d836d802760326009d803e802760a96009d8306802760ed6009d8022802760aea009d80ad80276164e009d859480276141a009d856880276160a05868048c15c4012301690048c0ab40123013b0048c15b401230b190048c028c012308610048c157c012305630048c180401230ad70048c25b4012304370048c1654012305750048c2a5401230091004ec063c0d99003d859f800f60266003d809d800f6026a003d858c800f604fa003d8430800f60abe003d82b1800f615ae003d8562800f604e2003d82b7800f60136003d82b2800f6156a003d82c3800f60ac2003d8042800f60b3a003d82ab800f610ca003d801e80276028a009d80a4802761242009d82c9802760ad6009d851c80276049e009d858e8259a007b0861001ec157c007b0b3f001ec04cc007b0ad7001ec026c007b0587001ec04d4007b0565001ec1584007b059d001ec155c007b0865001ec06d4007b0573001ec13b4007b0b19001ec2ad4007b0085001ec15b4007b005b001ec04ec007b029d001ec15c4007b00a3001ec158c007b0ac5001ec09c4007b056f001ec13a4007b089d001ec1a4c007b003d004ec130c013b0097004ec15d4013b09bd004ec057c013b007d004ec0244013b0b03004ec0884013b056b004ec2484013b0297004ec047c013b0833004ec1c6c013b0273004ec0974013b06f5004ec1c34013b01e5004ec13ec013b0509004ec2594013b04e7004ec15e4013b0005004ec14a4013b0325004ec10cc013b04d702ef4024610c2009182af802460266009182c380246026a009182b2802460ac2009182ce802460aae0091843280246036a009182b98024609da0091858c80246156a00918042802460ada0091802d8024602760091814e8024604fa009182b1802460c020091856b80246113a009182ca8024612ce0091854a8024614ca0091814b80246023e0091841980246063e0091838d8024604e600918002802460dea0091820e8024603ca009184b2813ea007b0861001ec157c007b0b3f001ec04cc007b0ad7001ec026c007b0587001ec04d4007b0565001ec1584007b059d001ec155c007b0865001ec06d4007b0573001ec13b4007b0ab5001ec0aac007b0ac5001ec09c4007b0b19001ec04ec007b0b41001ec0a74007b056d001ec15c4007b00a3001ec124c007b0091001ec09cc007b0489001ec276c007b009d001ec05fc007b077f001ec1bd4007b003d006ec09e40a79009b83398026e12da009b845e8026e1606056a8048c0aac01230ac50048c09c401230ad70048c2c6401230b3f0048c04d40123013b0048c04cc01230b410048c0a740123056d0048c15c4012300a30048c21840123055f0048c158c012305730048c15bc012302770048c016c012300850048c2d0c01230b030048c15ac0123043d0048c0ff40123042b0048c22f4012305770048c2484012302210048c06d4012306730048c0a5c012308330048c05740123007d0048c02440137009b006ec05ec01bb0a6f006ec26f401bb0777006ec276c01bb0095006ec098401bb04e1006ec138c01bb04df006ec1c3401bb01ad006ec0c9401bb004b006ec28cc01bb03b7006ec03dc01bb020b006ec2c3401bb0433006ec037c01bb00dd03fd406b60ade01ad8274806b60ada01ad8117806b6035a06fb834f81bee0df60b4580fd81ca2168702ab05a1c18e41687057105a1c124c1687013b05a1c15b41687048f05a1c25bc16870b1905a1c02141685) (ReplayFast.packedGroup 4 0x3f858c800fe007a003f80a3800fe0ae2003f80b4800fe167e003f8099800fe025a003f8098800fe0276003f809a800fe053a003f82b6800fe0146003f8430800fe0abe003f82b1800fe15ae003f8562800fe0556003f8131800fe00b6003f801f8027604e6009d82438027608f2009d8244802760902009d806480276013a00dd806e8041600de010580a4804160aea0105846d80416020a015d854a8057608a2015d84bc805760096015d83398057613b6015d80c98057602fe015d82a5805761056015d83d080576114a091c80a4c2aec0293060d00a4c064c13b5010582b8804160276010580b48041601920105806e8041600de0105809980416025a0105809880416026a01058249804160556010582e2804160b86010580a4804160f1e010582ee804160202010584158041602f2081c806ec051c01bb0571006ec05a401bb013b006ec15b401bb00a3006ec0aac01bb09bd006ec041401bb017f041540326010a00c982b68032600b600c980a380326055a00c982b880326014600c980b1803260d9a00c9808f803260db600c9856f80326131200c980cd803260eaa00c983fc8032600de00c982358032608c200c9801380326019200dd82d98179a013b003f004ec11e4013b056d004ec2c64013b005b004ec123c013b0b3f004ec00f4013b0091004ec051c013b0571004ec05a4013b0133004ec04b4013b0131004ec04ec013b00a3004ec2184013b))
def a0 : List (Nat × Nat) := [(30,0x7101f20f2078030012409103f01f40e2040), (31,0x7101f20f2078030012409103e81c4080029), (72,0xe203e41e40e0060024812207f03e81c40da040), (77,0x1ac43880f907902480fc060), (100,0xe202000fe07a038819c05e0290110084020004), (111,0x10007f03d01c40ce03e01b80bc052024), (214,0x1c407c83d01e00e607203841500a004c8250122089)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb82c18002e15ae000b821a8002e1606000b82b58002e167e000b858c8002e158a000b81388002e0556000b82b98002e0ade000b80058009e0296002780a98009e029e0027833a8009e085e002784aa8009e026e002781fc8009e084e002785828009e141200278013800fe0642003f8025800fe0766003f810582c32004f02ab0013c18e4004f05710013c124c004f056d0013c123c004f08610013c157c004f05630013c1804004f090d0013c00f4004f043b0013c160c004f0ad70013c10d4004f0b030013c15ac004f01690013c2cfc004f0b190013c002c004f014f0013c266c004f014b0013c19d4004f04b50013c1b5c004f06730013c1594004f05610013c2b14004f02710013c2554004f03f90013c04dc004f04270013c2c14004f0a090013c25bc004f01b50013c12cc004f04c50013c016c004f029d0013c028c004f089d0013c15cc004f056f0013c2994004f022f0013c269c004f03b30013c19ac004f0b350013c09fc004f08450013c208c004f017b03d04002e0ada000b858c8002e00b6000b801e8002e1336000b836b8002e0ce6000b82b28002e0ac2000b82ce8002e0ae2000b84308002e0abe000b82b18002e0c02000b84868002e0876000b82c18002e15ae000b821a8002e1606000b82b58002e02d2000b859f8002e053a000b80518002e04fa000b85628002e0926000b81558002e0c72000b801f8002e1412000b80488002e052e000b82568002e0d9a000b83098002e0316000b80cb8002e033a000b84158002e0016002781908009e12f2002782378009e004e009d8422802760066009d807b802760f42009d829e802760ef6009d84b8802761346009d812f8027604fe0ab68005c099c001701970005c064c001708610005c157c001705630005c18040017090d0005c00f40017043b0005c160c00170ad70005c10d400170b030005c15ac0017099b0005c1b5c001706730005c22740017095b0005c2cfc0017029d0005c15b4001705710005c2c64001700a30005c2b14001702710005c124c0017056f0005c13a400170a650005c08bc001709a70005c1c440017069f0005c1f04001703b30005c0974001701a90005c1384001702650005c107c0017001d0005c17640017054f0005c276c001700c30005c12040017000b03fa40246007a009184cd802460dae00918339802460aca009182b080246007e00918504802460ada0091858c8024600b600918247802460ae200918430802460abe009182b1802460c0200918486802460876009182c18024615ae0091821a802461606009182b58024602d20091859f802460146009185628024604e200918048802760642009d84bc8027608de009d8025802760766009d804e80376025e00dd809b819d2013b056f004ec15cc013b020b004ec2184013b055f004ec158c013b0601004ec266c013b0955004ec0fe4013b04ed004ec15c4013b090d004ec10ec013b0583004ec15ac013b0169004ec1b5c013b0673004ec0a74013b0493004ec0aac013b0427004ec06d4013b0b0d004ec10bc013b009d006ec09cc01bb0489006ec1bd401bb09db006ec09e401bb017f006ec1b5401bb082b0422402760ae2009d80b4802760dae009d82b1802760c02009d8249802760556009d831c8027612de009d842280276138e009d80198027601ee009d848a802760fee009d82d4802760976009d8262819d20123003d0048c2cfc012308610048c157c012305630048c18040123099b0048c2554012303f90048c1b5c012306730048c1594012305610048c00fc01230a090048c15b401230b190048c016c0123048f0048c15c40123090d0048c10ec012305830048c2b5c012304350048c2c0c0123056b0048c05a40123029d0048c028c01230ac50048c09c4012304930048c0aac0123089d0048c18e4012305730048c15bc01230a650048c08bc012309a70048c0ecc012306690048c00bc0123066b0048c09fc0123061b0048c19d4012304b30048c12d4012308230048c25bc0123018f0048c257c1209003f801e800fe1336003f836b800fe0ce6003f82b2800fe0ac2003f82ce800fe0aae003f82a9800fe0ae2003f8430800fe0abe003f82b1800fe0c02003f8486800fe0876003f82c1800fe15ae003f821a800fe1606003f82b5800fe02d2003f859f800fe0ada003f858c800fe0146003f8562800fe04e2003f8155800fe04c6003f831c800fe14d2003f853a800fe0642003f800b800fe0c26003f84aa800fe07f2003f8582800fe084e003f8097800fe026e0674801ec2cfc007b029d001ec15b4007b0571001ec2c64007b00a3001ec2b5c007b0ac5001ec09c4007b0493001ec0aac007b0263001ec2274007b0639001ec15cc007b056f001ec04d4007b013b001ec04cc007b003d001fc0ab4007f0169001fc051c007f0091001fc00fc013b0b31004ec2ad4013b0557004ec19cc013b0ab9004ec2af4013b0abf004ec1674013b0a95004ec1584013b0297004ec058c013b0061004ec1b34013b0867004ec062c013b0193004ec0654013b019d004ec0884013b009d006ec2ac401bb082b006ec0374020b04910082c25e4020b046f0082c012c020b05ef0082c22b4020b02670082c0064020b00330082c03dc020b05ed0082c1dec020b02790082c01bc020b025f0082c17d4020b0aa50082c0964020b020b0082c2854020b06890082c1c04020b02910082c08fc020b07f70082c0a040e5900dd8598803760aae00dd82ce803760ac200dd843380376113a00dd82b9803760ade00dd855980376045e00dd84d38037601ba0105813f80416165e01058334819aa01bb0221006ec0374020b02790082c15bc020b022f0082c269c020b056d0082c15c4020b00a30082c2274020b05730082c1ddc020b0b2b0082c0984020b04ed0082c2a9c020b06690082c1f2c020b070d0082c1bd4020b04e10082c138c035900dd82b6803760ae200dd805180376113a00dd828e803760eb200dd813f8037604c200dd859982cba013b0ac1004ec183c1559) (ReplayFast.packedGroup 3 0x2af0013c15b4004f0b190013c016c004f003d0013c266c004f06d70013c19cc004f05650013c1584004f059d0013c155c004f05530013c15c4004f08610013c157c004f05630013c1804004f090d0013c10ec004f05830013c2b5c004f04350013c2c0c004f056b0013c05a4004f0b3f0013c0a74004f00a30013c2b14004f02630013c15cc004f0a690013c29d4004f0a1b0013c0c84004f04270013c284c004f012f0013c04dc004f01b10013c19d4004f02970013c058c004f014f0013c183c004f0ab70013c0654004f00930013c09fc004f051b0013c01240eed000b801e8002e1336000b836b8002e0ce6000b82b28002e0ac2000b84308002e0abe000b82b18002e0c02000b84868002e0876))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f8013800fe1412003f8005800fe055e003f82b8800fe10c2003f82af800fe0ac6003f8300800fe121a003f821d800fe0b06003f856b800fe086a003f8581800fe0ad6003f80b4800fe167e003f858c800fe158a003f8138800fe0926003f82b7800fe09d2003f857e800fe142e003f813c800fe1426003f859b800fe04e60b3a8013c002c004f) (ReplayFast.packedGroup 0 0x3f801e800fe1336003f836b800fe0ce6003f82b2800fe0ac2))))
def a1 : List (Nat × Nat) := [(5,0x7101f20f2078030012409104001f4080029), (19,0x7101f20f2078030013a09204881f4080029), (30,0x3880f907903c018009204881f40e2040), (31,0xe203e41e40f0060026412409103e81b8080029)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170061c15c4018700910061c05a401870b190061c016c0187048f0061c002c018700a30061c21840187055f0061c158c01870ac50061c09c4018704930061c0aac0187056f0061c13a4018706390061c15cc018700270061c2194018709df0061c07c4018701b10061c109401870b1b0061c030c020b02af0082c0374020b072b0082c0a94020b02530082c023c020b00d50082c26a4020b01810082c2b84020b028f0082c131c0ef900dd844e80376048200dd845d8037604920ab6806ac18e401ab056d006ac023c01ab0195028d4030e036200c380f88030e0ae600c382778030e0ae200c380b48030e15ae00c385628030e04e200c382498030e055600c3831c8030e0ada00c384bc8030e013a00c382638030e0dbe00c385248030e120600c381398030e030600c380228030e0c7e00c3813c814f2013b08d5004ec2b940d2d009182b68024616320091802d802460016009185498024604fa00918430802460abe009182b1802460c020091856b80246158a00918138802460ae200918249802460556009182b78024609d20091844e802460ae60091804d802460ad60091821c80246087a009182b2802460aee0091812b80246044a00918048802760126009d81bb80276147a009d81928027608de009d802580276076e009d810580276142a009d847a80276135a009d8588802760856009d8509802760af2009d814780276025e009d809b8027603e2009d850c80276000a009d803a819d2012705650049c15840127059d0049c155c0127000b0049c095c01270b190049c09f401270ac50049c09c4012702ab0049c15cc01270a1b0049c00f40127027b05094024615ae0091804d802460aca009182b0802460b3a009182ab80246001600918549802460872009181128024604ae009182b68024616320091802d80246091e009182b88024601460091813e80246158a00918138802460926009182b78024609d20091844e8024601220093814f8024e1432009384328024e1346009380408024e08fe009383b48024e00ee0093803f8024e1032009384098024e116e009384618024e04ba009382108024e0532009382198024e045a009383898024e0dda090a8048c2b5c0123009b0048c1594012305610048c1674012305570048c002c01230a930048c10e4012302250048c095c0123043d0048c15ac012305770048c15b401230b190048c016c0123048f0048c09f4012308610048c157c012305630048c180401230ac50048c09c4012305710048c124c012302ab0048c15bc012304e90048c2274012306390048c15cc012300270048c2194012309df0048c07c401230a190048c10ac0123003d0048c0ddc01230a3d0048c040c012303250048c11bc0123004b0048c0edc0123020b0048c23d401230b110048c15e4012304330048c0014012300e30048c01d40123003f0048c05ac012308af0048c120c1601007582b6801d6091e007582b9801d6052e00758090801d60e7e007580f2801d60d4200758124801d60a0a00758139801d60cf20075855b801d60eda00758135801d604be0075803481dea007f056d001fc016c007f048f001fc09f4007f0571001fc124c007f056f001fc13a4007f089d001fc00fc00eb077d003ac0a8c00eb04c5003ac19d400eb029b003ac22ec00eb073f003ac09440e55003f80bd800fe0a8e003f833a800fe00e2003f806781fca007b0865001ec277c007b0225001ec095c007b0a93001ec15bc007b09ff001ec2424007b0a1f05844009e0ae2002782b68009e010208948005c15b4001705710005c2c64001700a30005c21840017055f0005c158c001706010005c243400170ad70005c2b14001702710005c124c001702ab0005c18e400170b3f0005c00f40017099b0005c10ec001704350005c1b5c001705830005c2c0c001706730005c15ac001705650005c05a4001705610005c1674001705570005c002c004f0b310013c0f84004f0b1f0013c2cb4004f006b0013c2554004f03210013c284c004f01630013c0184004f014f0013c1244004f0b070013c2824004f004b0013c0ecc004f0a150013c0abc004f09750013c25e4004f05ed0013c01d4004f00330013c25bc1089000b84308002e0abe000b82b18002e0c02000b84868002e007a000b821d8002e0b06000b856b8002e086a000b85818002e0ad6000b84cd8002e167e000b858c8002e158a000b81388002e0016002781578009e004e003f80a5800fe02a6003f80a7800fe085e003f833a800fe0436003f850e800fe026e003f8213800fe0d3a003f811c82692004f003d0013c266c004f06d70013c19cc004f05650013c1584004f0027001fc2824007f0b3f001fc002c007f0173001fc05d4007f02af001fc15b4007f048f001fc15c4007f0861001fc157c007f0563001fc1804007f090d001fc10ec007f0583001fc2b5c007f0435001fc2c0c007f056b001fc05a4007f029d001fc2c64007f00a3001fc111c007f0ac5001fc09c4007f0493001fc0aac007f0573001fc15bc007f003f0048c0c840123004b0048c0ecc0123020b0048c285401230b110048c109c01230a130048c10bc0123012f0048c04dc01230b390048c19d4012301630048c0244012702730049c024c013b0291004ec1a2c013b051b004ec210c013b0033004ec03340fed009382b98024e09da0093804e8024e04fe009380dc8024e012600c3813c81bd2013b0573004ec13b4013b056f004ec082c013b089d004ec15c4013b06f7004ec1bcc013b0669004ec07fc013b01cf02884024e0ade009382b98024e0416009382b68024e00b6009382478024e0ae2009380518024e0bd20093828e8024e04d600938049802760a22009d81338182a0123056d0048c058c0123056f0048c15cc0123020b0048c11bc012305710048c028c012304470048c09c4012306390048c16bc012305a50048c16a40123060b0048c146c012307a90048c099c012300290048c0a44012308a50048c210c012305b10048c1444012300d50048c09ac0ef5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2710061c0aac0187056f0061c13a40187089d0061c1a4c018705730061c25b4018702d10061c10dc018703d10061c1654018703730061c1594018705750061c29a4018709ff0061c15840187031f0061c0ec40187059d0061c155c018705530061c165c018705510061c1614018700c30082c052c020b01530082c053c020b06250082c10b4020b04c50082c0874020b0105009dc277c027701f1009dc06c402770709009dc1c2c027704cd009dc177c027704d904834041612da010582b2804160ac2010582ce8041604fa010582b88041607ee010584d18041601020afa8061c2b5c0187096d0061c1594018705610061c1674018705570061c15b401870a690061c0c7c018709ff0061c0ec40187) (ReplayFast.packedGroup 2 0x2770225009dc095c02770a93009dc15bc02770a69009dc2424027702fb009dc287c027701f1009dc06c40277063d009dc1c2c027704c9009dc132c0e750105812b804160ae6010584ef80416143603508061c15c4018700910061c05a40187000b0061c2c64018708610061c157c018705630061c180401870ad70061c2b140187))))
def a2 : List (Nat × Nat) := [(5,0x1c407c83c81e00c004902440fa040), (19,0x38806e03600bc05a029), (30,0x5f80e203f01f20f2078838415c0a004e824812202c), (31,0xe806ed0e204001fc0f907903c41de0ce03e81e80dc06c033017009e04d02480bc052008), (58,0x7101fc0f207883bc19c0b005702b413e06702e01240780290130074028008), (72,0x3880f9079030012409103f01f4080029), (73,0x35807101f20f2070830013a09204881f40da040), (78,0x35783e41e40f1070028013a09204882000fe07d03701b00c005602a013407c01f), (97,0xe203e41e40e0060024812207d036010005201c), (106,0x38807f03d01d80dc05e01f00e004c016), (110,0xe203e41e40f107482c015a08c), (130,0xe203e41e40f10708334180092048810005801c), (157,0x3880fc07c83c81e20e1066030015c0a8050027813a0920488100058018)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81057b4043615ae010d81688043607a2010d844e8043612da010d82b2804360ac2010d82ce804360aae010d82a9804360b2e010d82a8804360b0a010d821b804360aea010d8061804360ae2010d80488043602d2010d82b6804361632010d802d80436091e010d8005804361526010d80518043610c2010d82af804360ac6010d85628043604e2010d8249804360c72010d82b980436004e010d81fb8043609da010d84ef80436084a010d808180436021a017f8025805fe0762017f80c3805fe055e017f80be805fe085a017f859c805fe0336017f814b805fe02c6017f80d4805fe098e017f8512805fe0efa017f8139805fe0902017f80bf806b6030601ad8516806b6167a01ad827d806b604f207c280d4c25a4035308d500d4c146c0353003300d4c03340fed019b82378066e0206019b83008066e0b2a019b82b68066e00b6019b82478066e0ae2019b80518066e0926019b831c8066e0292019b85128066e15b2019b846a8066e098a019b80198066e031e062480c3c15bc030f057300c3c082c030f002700c3c0fdc030f02d100c3c0f44030f089d00c3c25b4030f056500c3c1584030f059d00c3c155c030f055300c3c165c030f055100c3c1614030f086100c3c157c030f056300c3c1804030f059500c3c15c4030f016900c3c15b4030f005b00c3c123c030f00a300c3c124c030f02ab00c3c18e4030f087b00c3c0674030f090500c3c1b34030f029100c3c061c0337042d00cdc25a403370149036f4061e03e20187810e8061e0382018783858061e0e1e018783808061e099e06688086c030c021b0ad70086c002c021b0b190086c009c021b03f70086c277c021b04250086c040c021b02d10086c0f44021b089d0086c25b4021b05650086c1584021b059d0086c155c021b05530086c165c021b05510086c1614021b04370086c15d4021b08610086c157c021b05630086c1804021b05950086c15c4021b00910086c05a4021b056d0086c016c021b0a930086c028c021b0ac50086c09c4021b04930086c0aac021b031f0086c27d4021b03b10086c00bc021b010d00c3c0abc030f017d00c3c10b4030f010f00c3c061c0337041d00cdc063c0337019700cdc058c0337012100cdc0314033707f9028d4065e0926019780a48065e0c4a019782628065e0182019780928065e0fde077c80c7c01c4031f00cf00c7c200c0a79018781228061e0a2608d080bec087402bf0a2300afc286402bf024302f2404360ae2010d8017804360c02010d82ca8043602d2010d82b680436091e010d8051804360926010d8155804360c72010d843d80436033a010d80c180436120a010d8366804360a7a010d85708043600e2010d84b780436090606248061c15c4018700910061c05a40187000b0061c2c6401870ad70061c2b14018702710061c124c0187089d0061c15cc018700c30086c095c021b02250086c043402bf029f00afc052c02bf015300afc053c02bf0a1900afc057402bf015f00bec282402fb037500bec0d4402fb037100bec158402fb057500bec020402fb006b00bec11fc02fb0a1d00bec159402fb076900bec0a3c02fb067300bec05f4030f062500c3c13140ef9015f844e8057e0016015f81128057e04ae015f814f8057e1432015f80488057e1632015f80a78057e02a6015f80a58057e0ada015f802d8057e04ee015f85498057e0542015f82b88057e0146015f813e8057e10c2015f82af8057e15ae015f85628057e04e2015f81558057e0c72015f82b78057e14d2015f84ff8057e1212015f84fe8057e063a015f850f8057e0862015f82c98057e07ea015f800b8057e0836015f82ba8057e0ce6015f85668057e0102015f823f8057e0c4a015f80c38057e024a05f880aec286c02bb069d00aec233c02bb069901b8404360016010d806180436044a010d812b804360122010d82b680436091e010d813b804361526010d858c8043604fa010d85628043604e2010d8155804360ade010d827480436113a010d82b980436004e010d8082804360276010d80af804361412010d81ba8043606de010d81a88043611c2010d82b0804360aea010d80f8804361432010d82b28043602f2010d81b88043602ba010d847a80436135a010d81b680436000a010d801180436052e010d80b180436162a010d839f8043604e606a08011c0a3c004705710011c05a400470b390011c19cc0047056d0011c016c0047048f0011c028c004704930011c18e4004701490011c2894004700230086c043411590149824980526091201498240805260906014983be805260c4a014980bf8052603060149803882cf2004700e30011c19cc004705710011c05a40047056d0011c123c004704930011c15bc004704e90011c18e4004701490011c2c5c004702a50011c008c01a9015d81b8805761412015d82b0805760aca015d812b8057610da015d82ac805760aaa015d813880576113a015d82b780576127e015d850f80576021e015d80ae80db202f3022500bcc095c02f30a1900bcc179402f3024305114057e04d2015f858c8057e004e015f80058057e044a015f812b8057e0122015f813b8057e1526015f813e8057e158a015f81388057e0556015f82b78057e13fe015f84e08057e007a015f84848057e0522015f82ab8057e143e015f82ce8057e10d6015f82b08057e0aca015f84338057e10d2015f80ae8057e0722015f80f88057e0362015f83848057e0e16015f831e8057e099a015f826581cea02bb00e300aec15c402bb016900aec2ce402bb0abf00aec19cc02bb056d00aec016c02bb048f00aec028c02bb049300aec15bc02bb04e900aec18e402bb001700aec005402bb00d500aec2bd402bb02a500aec052402bb048300aec189402bb007100aec033c02bb063503ac4052604ae0149847b805260a6e0149855f805260ad20149833980526144a014985808052610ba014982c680526044e0149812081c9a02770105009dc2a4c0277086d009dc156402770555009dc26ec0277013b00a4c28f405b1) (ReplayFast.packedGroup 3 0x5650011c219c00470b110011c0fc40047028f0011c19cc004708690011c2c5c00470023003cc122400f30163003cc048400f300c5003cc1fc40ef900398061800e60ae200398048800e602d2003982b6800e6091e00398005800e6163200398051800e610c2003982af800e60ac600398300800e615ae00398562800e609260039844e800e60c720039821b800e60b2a003982ba800e6021a003980a5800e602a6003980a7800e60c4a00398216800e6098a00398241800e602fe003981fb800e613be003980be800e6084a00398157800e602060039843d800e615b2003980bd800e6030600398237800e600720079829e801e6063e0079803c8061e13de018784738107202ff048300bfc131402ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56d0011c016c0047086d0011c156400470ad70011c2b14004702710011c124c0047056f0011c13a40047089d0011c15cc004708650011c0f1c004703fb0011c0b04004705a10011c0bec004705570011c15d4004705970011c11bc0047004b0011c1674004705510011c22a4004705610011c16140047020b0011c2854004708f50011c26b40047) (ReplayFast.packedGroup 1 0x11c2c64004700270011c0aac0047000b0011c2a4c004700c30011c09b4004700390011c28f4004702570011c15c4004700910011c05a40047))))
def a3 : List (Nat × Nat) := [(17,0xe203e41e40c0056024812207d03701b0080029), (28,0x7101f20f2070030012409103e81b0080029), (97,0x7101f20f2060024812207d036010005201c), (157,0xe203f01f20f207883841800ae054028012409102000b0038018), (164,0x3ab1c0caa807d03d01b80d806602e013c07c03b01780a404c025), (174,0x4001f20f2070834019a0c005d8280124091030013808001c), (175,0x10007c83c81e20d006782b4144091), (188,0x7c83c81e20e106782b4144091), (190,0x8003e41e40f106782b4144091), (191,0x3e81e80d806501e00e006402f01680a404201d), (199,0x1e80dc06c035813c09a03e01e00ec05e01a), (203,0xeac7032aa01f40f406e03601a80cc05c027813409203e01d80bc052026)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f00c1c19cc03070abf0312400ce158a00338061800ce04c60033856b800ce1632003382b8800ce0122003380b4800ce055600338005800ce152600338136800ce00720033851e800ce0046003380a5800ce029e0033844e800ce04ae00338112800ce053e0033850c800ce0066018380258060e0ada0183802d8060e091e0183813b8060e0542018381388060e0926018381538060e0c720183850e8060e00b2018380c08060e0722018381da8060e0716018381d68060e0102018380358060e08fe018380bf8060e0b96018383cf8060e001e0183803b8060e0bee0183840981b0a0303057300c0c15bc0303020b0588401660d3a0059811c826920067056d0019c123c006705710019c028c006704930019c18e4006702fb0019c0c8c006702f50019c02040067006b0019c11fc0067017f0019c1844006705c50019c00bc0f1d002380058008e0072002381128008e04ae002380618008e0ae2002380488008e02d2002382b68008e16320023802d8008e091e002385498008e04fa002384308008e15ae002385628008e09260023844e8008e0c72002382b98008e0046003384ef800ce03e2003380bc800ce14320033802c800ce08de00338025800ce00660181814b806060e7e018180f2806060d4201818124806060a0a01818139806060e0a0181855b80606048a0181812f80606021a0181808180606144a018180a4806061672018180bb806060af2018181d5806060aca0181833c80606115a01818135806061456077a80bbc058c02ef048f00bbc001416290149823780526075e0149820d80526000a00748086c058c021b048f0086c108c021b04190086c0014162900338562800ce01860033802c800ce00960033801c800ce0ae200338048800ce02d2003382b6800ce16320033802d800ce091e00338005800ce014600338138800ce09260033831c800ce0ae6003382b7800ce030600338081800ce0066010d82ba80436097e010d826080436076a010d83be804360416010d80ce804360302010d828d80436011e010d81488043604ce010d85018043603b205108019c030c006701830019c040c0067010d0019c2b14006700590019c012c0067046f0019c22740067000b0019c00e4006702570019c0894006700230019c2864006701790019c07c4006705710019c0244006701690019c15b40067048f0019c2a4c00670b190019c09f4006708610019c2b5c006702710019c124c0067056f0019c13a4006706930019c15cc006701490019c082c006709ad0019c00cc02ef027300bbc122402ef0a2d00bbc1df402ef08bb00bbc1cfc02ef017700c3c1eb4030f025100c3c13f4030f028b00c3c07f4030f026700c3c073c030f079700c3c19a4030f025d0384400ce04e2003382b7800ce09d20033847a800ce0206003382b8800ce02d20033859c800ce08de0033812b800ce0ada00338247800ce152600338051800ce04fa003382af800ce0ac600338300800ce09260033831c800ce144a0033856c800ce054600338262800ce00f2003382b2800ce0af20033858b800ce138e00338422800ce051a003380198061e019a018780c78061e0fee018785008146a0293056d00a4c016c0293048f00a4c2a4c0293057100a4c028c0293027d00a4c124c0293089d00a4c18e4029308a900a4c237c0293055300a4c155c0293059d00a4c15840293056500a4c19cc0293007900a4c052415b1018380868060e158a018380618060e00b2018380258060e08de0183844e8060e00160183801c8060e04ae018381128060e00460183850c8060e02f2018384ef8060e0ae2018380488060e02d2018382b68060e16320183802d8060e091e018385498060e01460183813e8060e10c2018382af8060e04e2018382498060e0c72018382c38060e11f2018381d68060e0ce60183855f8060e00f2018384d68060e051e018380a482b62021b0ac50086c030c021b00590086c012c021b046f0086c2274021b000b0086c00e4021b02570086c0894021b00230086c2864021b01790086c07c4021b09df0086c15c4021b00910086c05a4021b056d0086c123c021b0a930086c2c64021b027d0086c2184021b055f0086c09c4021b04930086c15bc021b04e90086c1a4c021b06390086c15cc021b05930086c0ebc021b04230086c082c021b08f50086c040c021b041b0086c0014021b00790086c1df4021b0ad90086c05dc021b02730086c28b4021b08bb0086c1cfc021b07ad0086c0944021b04fd0086c0a2c021b01fd0086c099c0f2d0079855f801e60ce6007982b7801e609d20079844e801e6054600798262801e60c4a0079814d801e611760079839f801e604a2072a802cc227400b3000b002cc00e400b30257002cc089400b30023002cc286400b30179002cc07c400b302ab002cc2a4c00b300c3002cc09b400b30a3d002cc15c400b30091002cc05a400b3056d002cc2c6400b3005b002cc028c00b3027d002cc2b5c00b30ac5002cc098c00b3031d002cc01e400b30297002cc058c00b3073f002cc092400b30705002cc2adc00b30245002cc19a400b30319002cc2bac00b30aef002cc096c00b30af5002cc129c00b3078f002cc01640e890079844e801e6055600798005801e6152600798061801e604da0079801c801e6147a007984a7801e60aa6007982ab801e60b3a007982b0801e60aca00798339801e60046007984ef801e6063600798081801e60646007982ba801e602f20079818e801e611c6007982b8801e60122007980b4801e60ada0079858c801e600b600798051801e6158a00798138801e60926007982b7801e609d20079803c8043605ce010d847a804360632010d807180436032e010d803880436019e010d80c780436100a010d801d81d7a00f3089d003cc253c00f30553003cc155c00f3059d003cc158400f30565003cc19cc00f30103003cc0c7400f30257003cc15b400f3005b003cc15c400f300a3003cc124c00f3056f003cc09bc00f3002f003cc287c00f3018f003cc065c0631) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x338051800ce04fa00338562800ce04e200338249800ce05560033844e800ce0c72003382b9800ce0ade00338566800ce07ee003384ef800ce03e200338212800ce01b20033847f800ce052e003380a7800ce0d9a00338309800ce156e003380c5800ce033a00338133800ce04be003380d8800ce0cd200338450800ce06e600338245800ce103a003383bd800ce076200338135800ce0416003380de81bfa004705710011c0244004701690011c15b40047048f0011c002c00470b190011c21840047055f0011c2b14004704930011c2274004706390011c030c004700390011c095c004702250011c008c0067029f0019c052c006701530019c053c00670a190019c00cc02ff03f500bfc164c02ff) (ReplayFast.packedGroup 2 0x730ad7001cc10dc00730575001cc21840073055f001cc158c00730601001cc16540073000b001cc1b64007308ff001cc0fdc007309df0212400ce15ae0033821b800ce0aea00338430800ce0abe003382b1800ce0c02003382ca800ce00460033814e800ce0ae200338048800ce02d200338005800ce1526003382b6800ce1632))))
def a4 : List (Nat × Nat) := [(17,0x3880f9079030012409103e81b0080029), (25,0x7101f20f2070030012409104001f4080029), (28,0x7101f20f2070030012409103e81b40cc040), (44,0x4001f20f207083741a00cf0668280124060), (60,0x6b10e204001fc0f907903c41de0ce05701f40ea066), (134,0x6703301900c003f819c09804001b80a4048019), (164,0x1c407f03c81e20ef06703201800b005702b40ce05c0270100078029013007803a019), (187,0x3f819c09e04901b80a4048019), (192,0x1c408003f01c20cf066027c138091)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1630061c15cc0187056f0061c2bbc01870aeb0061c0b9c018702910061c082c018701bd0061c073c0e010081808680c6a00d3000b0034c00a400d301f10034c15cc00d3089d0034c008c00d3029d0034c00cc00d302250034c095c00d307050034c22ec00d306a10034c09cc00d300dd0034c097c00d30a190034c141400d3029b0034c090c00d306f10034c091400d302990034c05e400d309df0034c09ec00d302ab0034c2a4c00d301050034c09b400d30a3d0034c15b400d30b190034c016c00d3048f0034c09f400d308610034c2b1400d305710034c124c00d300810034c036400d300c30034c11bc00d3004b0034c04ec00d305650034c158400d305790034c167400d300050034c155c00d3076d0034c154c00d3006900b9c22a402e7077b00b9c09ac0cf1013b8339804ee157e08fe8061c0aac0187000b0061c2a4c018700330061c04140187026d0061c28f4018700230061c227401870a0f0061c253c018706730061c154c018705650061c155c0187056102ce402060ada0081824780206054200818430802060abe008182b88020609260081831c80206079e008182c38020608520081818d8020608320081803c8020613320081823780206000a008182d58151a005302ab0014c002c00530a930014c00cc005301050014c09b400530a3d0014c095c005305710014c0244005301690014c15b400530b190014c016c005300a30014c21b4005305590014c2b5c00530ac50014c09c4005304930014c15bc005304e90014c2274005305730014c0204005301630014c053c0053003b0014c2194005305a10014c0bec005305570014c012c0053059d0014c22a4005305610014c082c00530a150014c23d4005308670014c2c44005303f10014c0fd4005300050014c038c005301210014c031400530af50014c202c0053002903c4402060556008180058020615260081801980206020a0081813680206147a0081812b802060046008182b8802060122008180b480206163200818436802060ab20081856b80206158a0081824980206113a0081809d802060186008180a9802060076008184328020607f6008182d08020605f6008182ab802060aea00818025802060b3a00818454802060ac20081850a802060aca008184338020611fe0672801dc15b40077005b001dc15c4007700a3001dc02040077006b001dc19b4007705e9001dc01fc0077003b03de404ee0556013b8005804ee1526013b8019804ee020a013b8136804ee147a013b8112804ee04ae013b8011804ee15ae013b8562804ee04e2013b850e804ee00b2013b8509804ee0302013b8339804ee157e013b8508804ee00960a0e8082c002c020b00330082c0894020b02570082c008c020b029d0082c0244020b056d0082c123c020b02770082c2a4c020b0b190082c09f4020b0ac50082c09c4020b02ab0082c2274020b05730082c05cc020b02970082c058c020b0105009dc09ec027701f1009dc05e402770a19009dc2adc0277013b00bac1c1402eb073f00bac06c402eb024500bac1a8402eb037100bac0db402eb027300bac0014162901058048804161632010580b980416029e010582b68041602c601058005804160066010581128041604ae01058011804160ae2010580b48041604ee010585498041601460105813e8041610da010582ac8041615ae010585628041604e2010581558041604c6010582b98041602ea010580bf80416020a018380c18061e0272018781a88061e0b420187809d8061e13820187853a8061e0c1e018781488061e032a051a80c1c15b40307005b00c1c15c4030700a300c1c0dbc030703f300c1c27fc0307008100c1c18ec075901058048804161632010580b980416029e010582b68041602c6010580058041600660105812b8041600b601058549804160ae2010580518041610da010582ac804160aaa0105856b80416113a010582b98041614360105850a80416020a0183849f8060e0102063a80bfc0fd402ff015d00bfc04e4084501758005805d6006601758112805d604ae01758011805d615ae01758562805d604e201758155805d60ae6017582b8805d60ade017582b6805d60562017580ae805d61212017581a8805d60272036e80b9c05fc02e7000b00b9c00cc02e7022500b9c095c02e7002300b9c0a7402e7017300bac05d4030701f100c1c1c14030700dd00c1c06c403070a0900c1c0dbc0307056100c1c23fc0307067302b2405fe0066017f8011805fe157e017f82ba805fe0126037480bac008c02eb017300bac284c02eb067300bac1b6402eb08ff01f9405ce001601738019805ce04ae01738011805ce0ae60173850d805ce020a01738504805ce0db2017382b0805ce0ce605648061c21840187055f0061c164c018703f50061c19cc01870abf036c400ce00460033814e800ce0ae200338048800ce02d2003382b6800ce16320033802d800ce091e00338005800ce152600338051800ce15ae00338562800ce04e200338249800ce0556003382b7800ce09d20033844e800ce0c72003382b9800ce006600c381578030e02ea00c380b98030e007200c3814b8030e02c600c380a78030e013e00c381b98030e0186017f8276805fe03e2017f80be805fe156e017f8216805fe04be017f8334805fe02fe018381d88060e0416018384fa8060e037a018380e78060e08de0183837f8060e04d6018380ff8060e12c2077a80bfc09c402ff004b00bfc043c02ff031f00bfc146c02ff01a500bfc073402ff018b00bfc1c7c02ff0265040e4030e12da00c382b28030e0ac200c382ce8030e0ada00c382478030e0ae200c380518030e04fa00c3831c8030e07ee00c384d18030e010200c382f9819b2013f014f004fc15b4013f0163004fc25b4013f0565004fc1584013f059d004fc155c013f0553004fc15c4013f00a3004fc09f4013f0263004fc2274013f0a69004fc29d4013f031f004fc005c013f060f004fc0354013f009f0061c01140187010f0061c14f40187042d0061c05f41345) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ab03844008e0016002385498008e0ada002382b88008e1632002380518008e04fa002385628008e04e2002382498008e05560023844e8008e0ae6002382b78008e00b6002380488008e02d200238011800a6053a00298019800a604ae00298112800a6020a00298136800a6147a00298014801a613be006980f8801a602f20069850c801a60e0a0069814f801a6048a00698121801a611760069806e801a60de200698350801a60a0a0069812f801a60cd200698139801a600d2008180b180206010200c3806c8030e0186010d8237804360096010d80a48043602ee010d81d5804360416010d833c80436037a010d80e78043604d6010d8380804360ef6010d8148804360316051a8061c15b40187) (ReplayFast.packedGroup 2 0x34c15c400d301690034c2b5c00d30ac50034c09c400d304930034c0aac00d3056d0034c027400d304c70034c240c00d3004502f8400ce113a003382b9800ce0dfa0033839c800ce09c20033826e800ce034e003383e2814320053021d0014c07cc005301b30014c17840053))))
def a5 : List (Nat × Nat) := [(17,0x1c407c83c818009204881f4080029), (20,0xf106783341520a20500274124091), (25,0x3880e805c02c01520a60500274124091), (29,0x1c403d01b807802f01680a404201d), (52,0x35787101f20f2078838013a09204882000fe07d03701b00ac04d02000f805401f), (79,0xe204001f20f2078838018009d04902440fe07a033818008003c01c00bc04c021), (157,0x6b103e81b40cc04d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22b007ac217401eb00bf03f6402760556009d8005802761526009d80148027604da009d801c80276147a009d8011802761632009d813e8027610da009d82ac8027615ae009d8562802760ae2009d82b7802760ada009d80668027601b2009d803d8027610c6009d842d8027607ca009d81f18027607b6009d81ee8027605ee009d82ab8027600d6009d82ba80276001e009d80818027602a6009d82488027608de009d82ce802760ac2009d82b2802760ce6009d809c802760ae2009d80b4802760926009d804e803d6091200f58242803d60efa00f58312803d6019e07f2806cc089401b30257006cc13a401b30a15006cc030c01b30247006cc07cc01b3082f006cc1c1401b30703006cc092c01b3073f006cc18c401b30251006cc14b40e5500cd85498033604da00cd851e80336044a00cd812b8033604e200cd82b78033609d200cd82b680336143a00cd802c80336030200cd806180336048e00cd80f980336105e00cd8382803360df200cd84c28033603f205368061c0bdc0187004b01c7400e6005200398011800e6001600398549800e6163200398430800e60abe003982b1800e60c020039856b800e6158a00398138800e60ae200398249800e6113a003982b6800e6086e003982ca800e60872003981ef800e616460039801c8030e07ee00c382ba8030e02d200c385678030e00d600c3818f8030e092200c382378030e009600c381d88030e010200c382168030e02a600c380488030e084a00c380078030e020600c3804e8030e091200c382428030e0efa00c383128030e019e07f2804ec15c4013b0169004ec124c013b0639004ec2b64013b0aed004ec13140c49009383828024e0e060093829d8024e09fe073e8048c07cc012302230048c1ebc01230a310048c06bc0d11008182b7802060ae60081856b80206158a00818138802060016008180118020607be0081856780206063e00818025802060762008181058020608de008180f980206048e008185918020607ee00818549802060872008182b88020609260081827480206113a008182b680206043a008180e0802061462008183d7802060e1e0081812f80206084a008180d380206035600818081802060a4e0081837f802060d22008180fd8020603ee00818285802060dfa008183958020604e60081815780206161e087a8014c008c0053000b0014c2b5c00530ac50014c09c40053056f0014c13a40053089d0014c15cc005300290040c07c401030b230040c2a04010302570040c08940103034d0040c06c401030a470040c03740103022703d6400a6004600298005800a615ae00298562800a604e200298155800a600520081814e8020600720081812b80206044a00818034802060102009181a680246048e009180f981c120103000b0040c00e4010302570040c008c01030a930040c2c640103027d0040c0aac010305730040c024c01030a1b0040c19cc01030abf0040c04ec0103007b0040c1b6407a500298011800a6001600298549800a616320029813e800a615ae00298562800a604e200298155800a60ade00298274800a600520081812b80206044a00818034802060102009181a680246048e009180f98024600f600918417802460e0a009183818024604960091839f802460c6200918128802460a5a072a8040c002c010302570040c008c01030a930040c15b4010305710040c2c64010300a30040c09f40103086d0040c156401030ac50040c09c4010304930040c0aac010306390040c15cc0103056f0040c29a4010309ff0040c270401030a1b0040c287c010302910040c01ec010308630040c216c010303e50040c0f8c010303db0040c0f74010302f70040c0e3c010303d90040c155c0103006b0040c05a4010305750040c054c010300150040c1244010300170040c038c0103059d0040c2bc4010305610040c1594010306730040c1894010304c50040c121401030a250040c020401230a270048c146c012308ad0048c0234012300370048c03d4012300cd0048c1ff40eb10081831c80206031a008180c8802060b52008183ae8020604ca0aca803dc089400f70257003dc091c00f701f3003dc20bc00f70705003dc1c0c00f7053b039f401a6044a0069812b801a60ade00698274801a60ae6006982b8801a60ada00698158801a602ba00698484801a6069a00698123801a603e600698417801a60e0a0069837c801a6130a006980fc814da005300230014c002c00530a930014c15b4005305710014c2c64005300a30014c21840053055f0014c158c005306010014c2b5c00530ac50014c09c4005304930014c15bc005304e90014c18e4005304370014c1654005304390014c0f7c005303730014c0fdc005305750014c05a400530acf0014c091c005301f30014c27fc0053006b0014c15a40053031f0014c0ec4005304910014c005c005300330014c09d4005301f90014c0774005300290034c10b400d301530034c043c00d300150034c035400d307590034c059400d3007b0034c064c00d3075d0034c241400d300370034c0abc00d30a210034c235400d305370034c11cc00d3058d0034c12140b590029856b800a610c2002982af800a60ac600298300800a60b2a00298224800a60ade00298011800a607be00298274800a6158a00298138800a6001600298123800a603e600298019800a603ba002982c5800a60ada002980fa800a603f20029813a800a6159e0029818f800a60922002984ff800a60762002982b8800a61632002981fb800a600d60029821b800a60aea00298549800a6087200298155800a6113a0029810e800a6005200698212801a600d200818157802060e0a00818381802060a6e0081827f81be200d305730034c13bc00d305710034c05a400d30ad70034c180400d305950034c2a4c00d3056d0034c028c00d304930034c0aac00d306930034c18e400d30b350034c01a40103029f0040c052c010305e30040c18940103057f0040c1404010304c50040c140c010302050040c09ac0be1) (ReplayFast.packedGroup 4 0x3982b7800e609d20039844e800e60c72003982b9800e612da0039821c800e607be00398591800e607ee003980b4800e602c6003980a7800e6159e00398123800e603e600398035800e6063e00398248800e60072008181b9802060096008181d88020604160081804880206084a0081850980206001e00818081802060102009d8216802760cc2009d8157802760126009d804e8027e04e6009f837e8027e0e6e009f83e98027e03ee009f80d58027e0392009f829381bfa013b0a25004ec1d9c013b0969004ec06440a35003984b6800e60aca003982b0800e60b3a003982ab800e60aa6003982b6800e6092200398549800e60872003980a7800e602c600398030800e60ae200398051800e604c60039831c800e6013e0039853a800e6055e0039800b817ba005300230014c002c00530a930014c15b4005305710014c2c64005300a30014c09f400530ac50014c09c4005304930014c0aac0053056f0014c13a40053089d0014c18e4005305730014c00a40073026d001cc00e4013b0257004ec0894013b0a3d004ec027401eb09df007ac07c401eb0b2d007ac05e401eb0a81007ac286401eb0557007ac0f9401eb03db007ac0f7401eb02f7007ac030c01eb029f007ac167401eb0169007ac040c01eb0491007ac11bc01eb08f5007ac158401eb086b007ac159401eb013b007ac01e401eb077d007ac2b6401eb019d007ac09cc01eb0a27007ac28b401eb08bb007ac1eb401eb028b007ac089c01eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x398011800e6001600398549800e60ada003982b8800e6163200398051800e604fa00398430800e60abe003982b1800e615ae00398562800e604e200398249800e60556) (ReplayFast.packedGroup 0 0xe60052))))
def a6 : List (Nat × Nat) := [(20,0x1c407c83c818009204881f40cc040), (28,0x1c407c83c81c00c004902440fa040), (52,0xe203f01f20f2078838419e0c00560280124091030010005001c), (61,0x3f81f80f9078838419c0cc05702b0152091), (72,0x7883341520a2050027c124091), (73,0x4001fc0fc07883a01a00ce06602c015c0ac), (97,0x6002a013c09802000a004201d), (102,0xe203f01f20f2078838419e0c0056024812206002000a004201d), (108,0x1fc0f907903c41c20ce066830016e0ae04c024812206002000a004201d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b844c8012e1362004b85628012e04e2004b82b98012e09d6004b82b78012e040e004b82748012e0bfa004b82fd8012e055e004b81078012e04fe004b80f58012e03de004b82b68012e091e004b80148012e02d2004b80528012e12da004b82b28012e0ac2004b82ae8012e102a004b81538012e113a004b82918012e10be004b81e68012e12ee004b82d18012e082a004b81f58012e0ab6004b82a98012e0aea004b82af8012e0ac6004b83008012e1616004b82ca8012e0c06004b856e8012e14ca004b856d80e8a00730571001cc2b5c0073000b001cc2264007309b1001cc2b1400730271001cc15cc007304eb001cc15bc00730207001cc13a4007305fd001cc17ec007302af001cc083c0073027f001cc07ac007301ef001cc15b40073048f001cc00a400730169001cc02940073096d001cc159400730561001cc157400730815001cc098c007302a7001cc227400730639001cc012c007300390030c12bc00c305750030c270c00c308eb0030c22a400c30a690030c26dc00c300170030c2b7c00c306130030c053c0825003982b8800e602d200398157800e60926003982b6800e600720061802d801860086006180a38018602960061822080186080e006182ba8018600d6006182c08018612e608728025c25b4009705650025c15840097055d0025c09bc009709ff0025c282c0097038102ba4010e055e004380218012e080e004b831b80e62008705710021c05a40087056d0021c0294008702af0021c124c0087006b0021c1f44008705e90021c1494008700430025c011411b9003984b6800e60aca003982b0800e60aba00398157800e6113a00398291800e610be003981e6800e612ee003982d1800e6082a003981f5800e606ca003982ad800e60aa6003982ba800e614ea003982af800e615b6003982b1800e60b2a06008014c29ac0885000b856b8002e158a000b81388002e0ade000b82748002e0d26000b82b98002e10c2000b82af8002e0ac6000b8005800a609e200298269800a6107200298370800a60576002983dc800a6056a00298025800a6057a00298105800a60a5e002983eb800a60dde002980df800a6005200398498800e604ae00398112800e600720061829c80186048e006180f980186105e00618381801860e7e006181288018603ba01fc801cc21840073055f001cc158c00730ad7001cc002c00730839001cc13c400730029001cc24c400730225001cc095c00730ac5001cc1b84007302bb001cc1ee4007302b5001cc012c007302bd001cc1b7400730565001cc15840073059d001cc155c00730553001cc1b2400730291001cc1ba400730193001cc1b8c00730271001cc15bc00730573001cc082c0073052f001cc06fc007302cb001cc1bbc007302cf001cc054c00730571001cc15b4007300a5001cc0984007307d7001cc0b4c00730575001cc254400730681001cc1354007302ab001cc227400730693001cc016c00730acd001cc1d64007302c3001cc09e4007304ed001cc2864007305d50102400a610c2002982af800a60ac60029856b800a600160029841c800a6158a00298370800a60576002983dc800a6056a00298025800a6057a0029836e800a60aca002982b0800a60b3a002982ab800a60aa600298364800a6052200298374800a6033a002980c9800a60dc600298138800a60ade002982b9800a6041600298297800a6037e00298165800a60dde00298167800a602a6002982b8800a60ada00298052800a604c200298340800a60556002983e8800a6058600298276800a600460029829c800a6156a0029841b800a6054608a08011c016c0047008503bb4002e15ae000b85628002e04e2000b82b88002e0926000b81558002e0ade000b82748002e113a000b82b98002e0ada000b858c8002e04fa000b80058008e152600238011800a600520039814b800e600c20039801c801a604ae00698112801a600d20081813680206147a008180408027e01b2009f804f8028e03e200a385968028e150200a3850c8028e0aae00a381f28028e07b600a381ee8028e05ee00a380618028e053e00a3839f8028e0a0e00a3827f8028e0a0a00a382ce8028e02c600a380818028e08de00a3847a8028e0d4200a383828028e156e00a3833c8028e10d600a3814c8028e04be00a381358028e018a00a383f581dea013f056f004fc2b14013f0ad7004fc2c64013f027d004fc002c013f0a93004fc008c013f0069004fc00e4013f02ab004fc09b4013f0a3d004fc0204013f00d9004fc0894013f0257004fc15b4013f0029004fc0184013f0571004fc028c013f086d004fc1564013f0271004fc124c013f04e9004fc01ec013f085b004fc0f94013f03db004fc0f74013f00c3004fc01ac013f0169004fc058c013f014f004fc04e4013f000f004fc040c013f08f5004fc0f64013f00c5004fc0274013f027f004fc024c013f0299004fc1fc4013f0809004fc1df4013f048903b3402760a3a009d803f81c520103089d0040c05e401990069801c801a6004600698005801a615260069858c801a604fa0069856b801a6158a00698138801a6055600698034802060102009d804e8027e1502007a804ec0aac013b0ac5004ec09c4013b0ad7004ec002c013b0023004ec00e4013b0069004ec15b4013b0b19004ec00a4013b0061004ec12c4013b0a93004ec15c4013b00a3004ec21b4013b0559004ec098c013b089d004ec0f94013b059f004ec0d34013b03dd004ec05a4013b0163004ec053c013b0597004ec29a4013b0a75004ec043c013b0665004ec005c013b0491006a4020600160081801c80206044a0081812b802060ada0081858c80206005200818030802061526008182b880206014600818436802060ab2008182aa8020615ae008185628020604e2008182b78020609d20081844e802060ae60081850b8020614360081850a8020602ba0081816c8020606ee0081849f8020602a200818087802060922008180b48020602c60081800b8035200d3089d0034c05e400d1) (ReplayFast.packedGroup 3 0x3982b6800e6091e00398014800e602d200398249800e60072003b80a3800ee0296003b8220800ee080e003b82ba800ee00d6003b82c0800ee12e60872801cc15b40073004b001cc016c00730039001dc15c400770ad7001dc002c00770899001dc26c400770ac5001dc09c400770573001dc13ac0077056f001dc081c007704e9001dc17f4007705fb001dc0abc0077020f001dc09fc007701eb001dc07bc0077048f001dc00a400770169001dc124c007702a7001dc22740077003b0021c010c00c304070030c0f2400c304090030c25f400c30a650030c216400c305750030c26dc00c3055b0030c157c00c305630030c180400c30b210030c2a540b29004b801c8012e0ae2004b856b8012e0016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48f001cc00a4007300a5001cc05a40073004b001cc00e4007704b1001dc235c00770407001dc2624007700df001dc116c019100398025800e60ae20039856b800e600160039844c800e6136200398562800e604e2003982b9800e609d6003982b7800e6040e00398274800e60bfa003982fd800e6055e00398107800e604fe003980f5800e603de) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x207001cc2b1400730271001cc083c007301ef001cc07ac0073027f001cc17ec007302af001cc17f4007309b1001cc226400730ad7001cc098c00730571001cc15b40073) (ReplayFast.packedGroup 0 0x1cc002c0073056f001cc13a400730573001cc13ac0073))))))
def a7 : List (Nat × Nat) := [(5,0x7101f20f206002440fa040), (17,0x9701c40dc03e01b80bc05200e), (20,0xe203f81e40f0070030415c0ac04882000fc07d0300100070030), (28,0xe203e41e409204881f4080029), (78,0x6e03600f806002f01680a804c00c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d0051c0a04014704670051c1c74014707430051c16f4014704db0051c0a24014707a30051c13d4014703010051c09540147023b03914027e0ade009f81278027e04e2009f82b98027e0412009f82748027e0d26009f82b68027e04ea009f80458027e03fa009f83a78027e09ee009f80e98027e05fa009f81808027e114e009f81268027e0a7e009f827a8027e04aa07208021c002c008701a30021c15b4008705710021c02840087048d0021c124c008705730021c143c008702710021c02a4008701850021c05840087011d0021c02dc0087056f0021c2a440087024f0021c0aac008702630021c13a4008700870021c11fc008708ab0021c1acc00870043004fc04d4013f0029004fc1da4013f07cf004fc191c013f0829004fc2534013f07b3004fc1d84013f0623004fc0384013f0097004fc01b4013f05c3004fc0a8c013f07a5004fc1c94013f0299004fc03ec013f0729004fc1dd4013f028b004fc1134013f0773004fc041c0ba5004380058010e0346004382b68010e0ae2004380508010e091a004382498010e0ae6004382878010e04e2004380548010e010e004383598010e016e004380c28010e11560043823f8010e016a004382b78010e1522004381278010e04ee004383678010e09d2004381538010e113a004380308010e010a004380db8010e0072004380e38010e0a56004380e58010e03860043812c8010e09b2004384c98010e0076004383658010e10260043814c8010e0d86004384c88010e00d2004384538010e0272004384ca8010e12a6004381088010e09ea0043811481c4a0077000b001dc068c0077056d001dc15c4007700a1001dc123400770493001dc15cc0077050f001dc02a4007700bd001dc11fc00770087001dc02dc00770085001dc1aec00770185001dc29f4007706cf001dc27fc00770a69001dc02cc0077089d001dc01740077003b0021c193400870043004fc24a4013f0927004fc0254101d00858005802160346008582b6802160ae20085805080216091a00858249802160ae60085828780216015200858043802160d660085805b80216030a008584558021608fe0085808e802160d9e00858131802160c720085826180216012e008580b6802160aea00858351802160ed2008582c0802160c4a008580b88021602de0085833a802160ce6008582d3802160c02008584f58021608e60085843b8021614f20a8a801cc002c007306cf001cc227400730571001cc068c0073056d001cc02840073048d001cc124c00730573001cc143c007300a9001cc02dc00730185001cc021c007308ab001cc1acc00730061001cc27fc00730a69001cc11fc007300bd001cc02ec007300b5001cc09dc00730263001cc0a9c00730639001cc1aec007300390042c1b2c010b08130042c1b0c010b01290042c01a4010b01390042c0204010b05cb0042c1304010b03c30042c0cd4010b0017004740206089e0081823e802060eea07648034c061400d300b70034c1f3c00d3094d02e54018611d6006181c2801860aa6006182ba801860aae006182c0801860ab60061833a801860abe006183008158a0073056d001cc01740073056f001cc022c00730275001cc002c007301a3001cc15c4007300a1001cc123400730493001cc15cc0073050f001cc02a4007300bd001cc11fc00730087001cc02dc007306bb001cc061400730a7d001cc1acc007308ab001cc02cc007300af001cc2a440073024f001cc1b3c0073089d001cc29a4007300390030c264c00c3003b0030c010c00c300950030c14d400c302ed0030c24a400c3064d0030c2b0c00c3047103a64010e0ae6004382778010e0016004383678010e14d2004382b68010e0ade004380458010e0346004382b88010e0142004382468010e0926004382878010e01520043805e8010e08fe004380438010e016e0043835d8010e0d66004380c28010e1156004380578010e0c720043829e8010e0eca004381358010e08da004380258010e0d6e004380218018608ba0061822b80186006e006183a680bb2009701850025c12fc009706bd0025c169c0097028f0025c09940e85004382b88010e0926004380058010e0346004382b68010e0142004382468010e0ae6004382878010e01520043805e8010e0a7a004382368010e016e004380438010e08fe004383b28010e02720043823d8010e0d76004380c28010e14fa004383598010e1156004380578010e0aea0043835b8010e0ba6004382c08010e08ba004383d18010e12aa00438300827aa0077056d001dc15bc0077008b001dc11ec0077000b001dc068c00770571001dc02840077048d001dc124c00770573001dc143c007700a9001dc021c007706b3001dc02dc00770185001dc22ac0077047f001dc02cc007706cf001dc0aac00770263001dc1da400770647001dc253400770095001dc250400770535001dc0afc00770a8b02e9400e60ae600398277800e60ade00398104800e60ae200398249800e6049a0039832f800e604f2003980ff800e6040200398351800e60ed200398390800e6132a0039829f800e609b60039811a81d0a005305710014c124c005301a30014c021c005306b30014c02dc005301850014c22ac0053047f0014c02d40053056d0014c02840053048d0014c15cc0053050f0014c0aac0053056f0014c04d4005306450014c1da4005307cf0014c191c005308290014c2534005307610014c039c005300e90014c0394005300970014c01b4005305c30014c171c005307750014c1c940053044b0014c1134005304570014c0464005301150014c1cbc005305d30014c1d8c0053008b0014c02340fc1000b82b78002e09d2000b82b98002e0ada000b85628002e04e2000b856b8002e001600298275800a6040e002982fd800a61132002984d8800a60bfa0029840a800a6041e00298157800a604fe002980f5800a603de0029801d800a6091e0029801c800a600520043816a8010e059a004383e880b1a007703e7001dc0f5c007703e9001dc1f4407a9) (ReplayFast.packedGroup 3 0x489004fc0a8c013f028f004fc1ca4013f009f0066c1d8c019b00cd006cc0d4c01b30355006cc0d5c01b30231006cc229c01b3024d006cc070c01b308b1039e403360ade00cd812780336054600cd8274803360e5200cd824580336015e00cd813880336054e00cd82b9803360ae200cd82b68033614d200cd84ff80336036e00cd806680366123600d98001803660c1200d98418803660cb600d981c4803660ba600d983298036600e600a28066c0bfc019b02fd0066c0c04019b08a70066c08a4019b04f50066c14fc019b02550066c075c019b0215039140296054e00a58001802960ca606088051c15cc014704ef0051c02f4014700af0051c15c40147056d0051c14f4014707e70051c09ac0147))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1004fc1234013f0573004fc143c013f0271004fc02a4013f0185004fc185c013f0a7d004fc0224013f0161004fc02d4013f00af004fc15bc013f0a91004fc093c013f06cf004fc0aac013f04e9004fc1d5c013f0753004fc191c013f094d004fc1e04013f0725004fc0a64013f0127004fc0a14013f00e7004fc0394013f0119004fc122c013f) (ReplayFast.packedGroup 0 0x4fc15c4013f0493004fc002c013f01a3004fc15b4013f))))
def a8 : List (Nat × Nat) := [(5,0x3880f907902440fa040), (20,0x1c40a083c00fa07103701980c204101680a4038010), (28,0x1c407c83c81e00af048823811807d03d01c00cc06101680a404001c), (29,0x1c407c83c81e009d04882300fa070033018409e02d014809c040004), (33,0x7101f20f207802bc14209103f01f40cc06101700b405201c), (37,0xa082f013a09a04602000fa07301e00e0064024), (48,0x1e40f0051027012407003501980c801c), (52,0x5a428208003e81b00d406603200f006002d), (64,0x4b021804c01e00c005a024011807002000a), (66,0x3880f907903c013a09103e81ec0e006603080b4052020), (79,0x3880f9079038015e0ac05082440fa07a03881b80d806603080b005201c), (81,0x38814107f83c81b80ac04e826012408c03d01c80dc06c03581840b4054027013007c03c01600a8040014), (82,0x2300f907b03a017009803a81c80b405401c00dc0520220100064014009)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d855080436052a010d8262804360246010d843c804360036010d83d2804360c0a010d80028043601f6094a806cc022401b3056d006cc15c401b300a1006cc123401b3056f006cc0acc01b302f3006cc0b8c01b30849006cc148401b305d3006cc022c10410063804f8018e0016006380448018e0346006382b68018e0ae2006380508018e091a006382498018e0ae6006382878018e04e2006380548018e030a006383678018e113a0063830b8018e021a0063814e8018e025a006380998018e02aa006380318036611d600d981ae8036606aa00d984e6803660aea00d982ae80366152a00d982b0803660ce605648031c15c400c704930031c002c00c701a30031c15b400c700a10031c123400c705730031c143c00c702710031c02a400c701850031c29f400c708650031c155c00c7055b0031c157c00c700bb0031c02d400c700b30031c02bc00c70a910031c09dc00c706cf0031c18e400c7056f0031c29a400c709ff0031c13bc00c701b70031c041400c706250031c15d400c704c10031c0c1c00c7039d0031c1ed400c700170031c023c00c700d90031c018c025305350094c09ac0095010d82b8804360926010d8005804360346010d82b6804360142010d8246804360ae6010d82878043604e2010d805480436030a010d830b8043614fa010d814f804360112010d843880436023a010d805e804360176010d8057804360ade010d854880436049e010d813b804360d9e010d81558043609d2010d844e804360c8e010d84a6804360f02010d8392804360aea010d8245804360912010d81478043601f6010d8086804a6056e01298475804a6068a012982d0804a60b32012982ac804a60b22012982ae804a60b0a012982b0804a60aca01298339804a6128201298456804a60c3e0129825e804a60f46012981ab804a60a7a01298331804a6038601298532804a606760129801a804a6021201298087804a60d5e01298365804a602b207728087c15cc021f056f0087c0824021f06930087c15b4021f02750087c0174021f01fd0087c197c021f01cd0087c079c0af5010d8432804360aae010d82ad804360abe010d82b1804360ade010d81278043604e2010d844e804360ada010d853480436036e010d80868043e1282010f83128043e0aca010f84228043e0ac2010f83d18043e0aba010f84a78043e0ab205a08086c15cc021b04ef0086c0a7c021b08650086c155c021b055b0086c157c021b056f0086c0824021b089d0086c15c4021b056d0086c0504021b04bd0086c14f4021b026b0086c1d0c021b04db0086c1364021b052b0086c0434021f07a30087c22b4021f05870087c164c021f02190087c14fc021f089b0087c1c84021f02170087c0804021f050d0087c077c0cbd010d844e804360a56010d82b9804360ade010d8104804360ae2010d817f804360602010d810c804360a7e010d844d804360e42010d810b804360402010d82868043603be065e804fc002c013f0089004fc2194013f0557004fc156c013f055f004fc068c013f056d004fc15c4013f00a1004fc1234013f0493004fc15cc013f050f004fc09c4013f00a9004fc0614013f0161004fc02bc013f0a91004fc1b3c013f0263004fc2274013f009f0086c130c021b02a90086c05ac021b016d0086c15d4021b01070086c0a74021b01330086c2a54021b06730086c1594021b05870086c1584021b055d0086c2734021b08eb0086c29d4021b0a690086c06dc021b094f0086c221c0209010782af8041e0ade010781278041e0ae2010782498041e09d2010783ab8041e0ea6010784148041e0532010780938041e0246010780728041e1282010782b28041e0b26010782bc8041e049a010784538041e0a7e07c8804fc002c013f06cf004fc2274013f0573004fc027c020f029d0083c04b4020f01330083c041c021b08eb0086c0d74021b03550086c2734021b05750086c1574021b0a950086c1584021b067302b24041e0ae2010782498041e0016010780d18041e0ada010780508041e091a010782b98041e0a1e010781388041e0152010780c28041e0c2e0107853e8041e10ca010782ab8041e0ab6010782af8041e0176010785488041e0d9e0107831c8041e14d2010784ff8041e036e0107807a8041e020a010783128041e0aea010782608041e060e010781ce8041e002e008e8082c15cc020b04ef0082c158c020b011d0082c02cc020b02630082c2274020b05710082c15b4020b06730082c1594020b05870082c1584020b055d0082c2734020b0a750082c253c020b00170082c2214020b08450082c29e4020b028f053d403d60ae600f58277803d60d9e00f584ff803d60ae200f58249803d6034600f582b6803d6014200f58246803d60a1e00f58054803d6030a00f5830b803d614fa00f58044803d610ca00f582ab803d60ab600f582af803d602c200f5808e803d6016600f58057803d60c7200f5806c803d601ca00f583aa803d600ca00f58033803d601ea01058312804160aea0105818380416073a010580258041604d6080e807ac158c01eb089d007ac15cc01eb056d007ac19cc01eb08a3007ac159401eb0587007ac147c01eb0561007ac03cc01eb055d007ac215c01eb09cd04a7403660ade00d982b680366011a00d980458036604ea00d982b98036609de00d982b880366092600d980c28036614fa00d98432803660aae00d982ad803660abe00d9805e80366017600d9805980366015e00d98104803660c7200d98066803660c4a00d9855f803660aea00d982c980366060e00d9812680366038600d9832f8036603fe00d9802580366090e09d88066c15b4019b056f0066c022c019b047b0066c09d4019b09ff0066c158c019b05730066c0824019b02630066c2274019b05710066c19cc019b08c10066c1594019b05870066c164c019b05610066c0934019b01c30066c1574019b065f0066c2734019b02790066c165c019b0a750066c253c019b053d0066c1544019b08850066c29b4019b00350066c161413e5) (ReplayFast.packedGroup 3 0x5730086c143c021b02710086c02a4021b01850086c02d4021b00b30086c15bc021b0a910086c093c021b06cf0086c13a4021b089d0086c1a4c021b08290086c0364021b08eb0086c199c021b03450086c1684021b05590086c1574021b05610086c1594021b09410086c22b4021b08210086c2124021b02750086c166c021b01db00fe403660ae200d9824980366001600d980d1803660ada00d9805080366091a00d982b9803660a1e00d9805480366030a00d98414803660aea00d980448036602c200d9805a80366016600d9836780366113a00d9831c8036614d200d984ff8036601b2010d830e804361152010d82d0804360ab2010d82ae804360ac2010d82b2804360ce6010d84a080436115a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6382b98018e0a1e006381388018e01520063808e8018e1522006382b78018e04120063804f8018e053e00638031804360986010d8154804360132010d80b58043602da010d83e4804360522010d8086804a602e2012980ab8147a021b02910086c002c021b00890086c21c4021b01a30086c15b4021b05710086c0284021b048d0086c124c021b) (ReplayFast.packedGroup 0 0x18e0016006380d18018e0ada006382b88018e0142006382468018e0926))))
def a9 : List (Nat × Nat) := [(49,0x1c407c83c81c00af056028412207e03e81c40cc06101700b005201c), (102,0xe046870e204e823c11807f83c81d80e0057827413009204881e80c2054027013007c03c01700b004e020), (108,0x1c407c83c815809d04881f80fa07203881bc0d806a03301840bc05a01600a404001a), (122,0x1c407f83c81d80e005782b013a09804882300fa07a03881b80d4066030813008202e01600a404e020), (130,0x1c08d0e1c40a083c81d809d04c024812208c04001840a804c01f00b8058020), (131,0x65d0e205f02e00ff07d03e41e40af04902000fa07103701b00d40660308168060029), (135,0x15503880f607702e015e09904700a404e00a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cf0021c098c0087089d0021c11fc008708ab0021c04d4008700290021c1acc008707690021c1f3c0087094d0021c1d840087029f0021c170c008702790021c025c0087006d0021c1c94008700fb0021c1dd4008702590021c115c0087052b0021c1d8c00870275032f400860016002180d1800860d9e002182b6800860ae20021805080086091a002182b9800860a1e002182498008604e20021805480086015e002180598008601760021802180086095e0021802f800860aea002180108043610ca010d82ab804360ab6010d82af804360ac6010d8086804a606b6012982c0804a614d2012984ff804a60dae01298182804a607360129851a804a6002e01298443804a6110a08448086c15b4021b005f0086c002c021b01a30086c15c4021b00a10086c1234021b04930086c15cc021b050f0086c09c4021b00a90086c0614021b01610086c0474021b00bb0086c02d4021b00b30086c02bc021b0a910086c1b3c021b02ab0086c2274021b00890086c047c021b08330086c1c6c021b04890086c0974021b06510086c03ac021b01290086c0aa4021b00990086c039c021b029d0086c04cc021b01710086c0434028708eb00a1c0d540287035700a1c27340287024d00a1c1574028707c900a1c15840287029100a1c14fc0287023d00a1c15940287077100a1c0a1c0287033b00a1c2a6c028704a50456404360ada010d802f804360ade010d81278043604e2010d82b9804360412010d83678043613fe010d80a080436021a014380788050e110e014383b88050e072e014381488050e049a07208086c15b4021b005f0086c15c4021b00a10086c0504021b0a350086c2194021b05570086c156c021b055f0086c1b3c021b010d00a1c22b40287058700a1c164c0287023500a1c09340287053f03e4405060d9e014184ff8050614d2014180128050606020141814380506049a0141829f81f2201cf000b0073c068c01cf056d0073c15c401cf00a10073c123401cf04930073c15cc01cf050f0073c02a401cf01850073c058401cf00b30073c2a4401cf06cf0073c227401cf07570073c145401cf062b0073c0a7c01cf02850073c039c028300e900a0c04540283028f00a0c1f240283014100a1c0d540287035700a1c0d4c02870a99029f405060ada014185348050613fe014180a08050e0f56014381ca8050e072e014381c98050e118a053e80a0c0bfc0283030100a0c0bf4028308c5029f404a60016012980d1804a60ada012982b8804a6014201298246804a60926012982b9804a60a1e01298138804a60152012980b0804a601120129808f804a601d601298155804a6030a0129805a804a6106601298244804a60ca20129802f804a60e360129844e804a6096201298438804a60b320129805d804a60d9e0129831c804a614fa01298533804a60efe0129814e804a6026601298147804a6021a01298475804a60cce012981aa804a6139a012982ae804a60ac2012982b2804a6115a012984a3804a6146a012982cd804a614ca06628086c2194021b05570086c156c021b055f0086c15b4021b005f0086c0a5c021b06cf0086c15c4021b00a10086c2274021b0a690086c27fc021b01b70086c0094021b0a350086c0014021b08ad0086c1594021b05870086c164c021b05790086c086413ad00eb8072803ae028607548012c15b4004b05710012c0284004b048d0012c2274004b06390012c15cc004b02ff0012c253c004b02e30012c2734004b09470012c1574004b08ad0012c15940ac100218257800860aea002182b68008600be00218258800860016002180d1800860ae20021805080086091a00218249800860ae6002182878008604e20021805480086023a0021805d80086016e0021805a8008604c60021831c80086010e0021823f80086103200218419800860ed600218409800860b020021814c8008609720021836b80086011e0021823080086021a0021804b800860ed2002183b2800860d46002180b88008602de0021822b800860b4e0021813280086004a002182f380086004200eb8075804a60fd20129824b804a6116601298251804a60e8a01298085804a60f1a076e8086c2274021b06730086c1594021b05610086c1574021b05590086c1554021b05990086c1184021b046b0086c11fc021b000b0086c021c021b01a30086c15b4021b05710086c0284021b048d0086c124c021b05730086c143c021b02710086c02a4021b01850086c02f4021b00b70086c15bc021b0a910086c093c021b06cf0086c098c021b04e90086c18e4021b06bb0086c018c021b01390086c04340253092d0094c0de402530a8f0094c1934025306630094c1164025302310094c169c025302a30394404360016010d80d1804360ada010d82b8804360142010d8246804360926010d82b9804360a1e010d8138804360152010d805e8043608fe010d804380436016e010d835d804360ade010d854880436049e010d83498043609d2010d81048043604ce010d80fe8043603be010d8230804360d9e010d844e8043613fe010d80db80436013e010d800b8043612520a8e804fc002c013f06cf004fc27fc013f0a69004fc15c4013f0493004fc0614013f01a3004fc29f4013f0673004fc1594013f0561004fc1574013f0559004fc1554013f089d004fc15cc013f056d004fc0bb4013f09eb004fc248c013f001f004fc223c013f057b004fc2114013f01e7004fc0754013f01bb004fc1cd4013f00f3004fc00dc013f028103f14018e0e4a006383b08018e01f60063822b8018e0b6a07748021c002c008701a30021c15b4008705710021c02840087048d0021c124c008705730021c143c008702710021c02a40087011d0021c02cc008700af0021c1b3c008700430031c219400c705570031c156c00c7055f0031c158c00c70063004fc0d6c013f0933004fc1034013f0a69004fc27fc013f01b7004fc15d4013f0305004fc0e6c013f0581004fc221c013f0017004fc1b5c013f0885004fc2114013f0a79004fc0a3c14f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x890045c02ac011701610045c02d4011700af0045c15bc011704e90045c2a440117024f0045c022c0253076b0094c204c025302990094c1ca40253028b0094c04a40287084b00a1c0e540287039300a1c08a413c10129817f804a605fa01298114827820117028f0045c1a4c0117056f0045c15b4011702750045c022c025301fd0094c04340253074d0094c1d3c025300670094c04640a29010d82b98043609de010d844e804360ade010d817f8043613a6010d84f0804360e82010d83248043603a2010d826c8043603aa050c8021c15b4008705710021c02840087048d0021c124c008701a30021c15cc0087050f0021c0224008700ab0021c0614008700b70021c02d40087056f0021c08240087) (ReplayFast.packedGroup 2 0x94c0a7c0253024d0094c1d4c025300e501ab4022e0016008b83678022e14d2008b84ff8022e011601298028804a600ae02e28045c002c011706cf0045c27fc01170a690045c03ec0117056d0045c15c4011700a10045c1234011704930045c068c011705730045c143c0117))))
def a10 : List (Nat × Nat) := [(16,0x7101f20f2078038015e0ac05082440fc07d03080b805201c), (18,0xe204d81d80ac04f026012206702d015009804101700b004c018), (33,0xe203c015e09103e81c40cc06102080b405201c), (49,0x2f812c04001f40f406c03080f006002d01200880380120080028012006), (69,0x7101f20f407902f81580a004e82440fa07103601840ba02c0148090038014), (79,0x7020e205041f20f2078038015e09d048823010c07d03d01c00c204c00c005c014006), (115,0x7101f40f907902b012208803e81d00e206c034018409c030016008003801a), (117,0xb802000e2068033818409e030), (134,0x3880f206e02b014009d04c025c12409102600b0038018), (148,0x17007f83bc15e0ac04e02000e206c03080c005801c), (160,0xe204d81fe0fa07c83c81d80af056027412206702d013809804101700b004c018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4890012c1944004b01610012c03ac004b00bb0012c0a5c004b056f0012c13a4004b089d0012c29f4004b008b0012c1dfc004b029d0012c04cc004b028f0012c0094019b00570066c28d4019b00050066c2a44019b08ad0066c093c019b05650066c164c019b05870066c15e4019b01c30066c0864019b0a990066c14fc019b09e10066c08a4019b074704ae4021600420085800580216034600858367802160ada008582b8802160142008582b9802160a1e0085824980216019a0085801c8021610ca008581ad80216081a008582ab8021614d2008584ff802160aea008582ad80216060a008581cd802160076008582c0802160abe0085800b802160bae0085836b802160ac6008580578021601660085808e80216110e0085844280216108a008584208021614f2008584f08021601f60402801cc002c007301a3001cc1b3c0073056d001cc15c4007300a1001cc123400730573001cc143c00730493001cc227400730087001cc11fc007300ab001cc02dc007306b3001cc1ac400730061001cc29a4007309ff001cc00ec00730085001c400ee00a2003b802b80bb20073089d001cc002c007306cf001cc11fc00730571001cc124c00730087001cc15b4007300a1001cc1234007301a3001cc15cc0073050f001cc02ac007300b7001cc1ac4007306b3001cc018400730185001cc036400730139001cc2654007301b3001cc02d400730039001dc14ac007701c5001dc070c00770259001dc264c0077003b007ac206401eb0813007ac097401eb0991007ac087c0e1100d982b880366092600d9835880366055600d982b9803660ed200d9832380366105200d984a6803660ec200d9804b803660aea00d9812f803660e4a00d982c080366051e00d9833a80366135200d98144821da019b00210066c002c019b01a30066c1b3c019b056d0066c15c4019b00a10066c1234019b05730066c143c019b04930066c098c019b089d0066c0224019b00ab0066c02bc019b00430066c2194019b05570066c156c019b055f0066c158c019b00cd006cc130c01b302a9006cc026401b3016b006cc05b401b30575006cc036401eb029d007ac04cc01eb0a95007ac19cc01eb0565007ac161c01eb0561007ac157401eb09cd007ac23ac01eb0a75007ac29a401eb09e1007ac014401eb094f007ac221c108100d982ba80366001600d982b6803660ae200d9805080366091a00d9824980366034600d982b9803660a1e00d9804480366015600d980c28036602c200d9805a803660d9e00d9844e80366105200d9806c803d611d600f582d0803d60ab200f582ae803d60ac200f582b2803d60ce600f584a0803d6154200f58262803d6024600f5843c803d60a2a00f583d2803d604ba00f5808d8039a01b3000b006cc1b3c01b30a69006cc27fc01b300d9007ac014401eb005701714036610ca00d982ab803660ab600d98005803660ada00d982b880366014200d9824680366092600d980d1803660ae600d9828780366011200d9805580366030a00d980b0803660ade00d98104803660d9e00d9854880366049e00d9808380366053e00d9806c803d6052207208066c2194019b05570066c156c019b055f0066c158c019b000b0066c1b3c019b089d0066c15cc019b008b0066c0a74019b09210066c04cc019b056b0066c033401eb08eb007ac0d7401eb0355007ac273401eb0575007ac157401eb0a95007ac158401eb067302b2403360ade00cd812780336001600cd83678033609d200cd85348033613fe00cd8066803d600a200f5802b80b8a019b01330066c04b4019b029d0066c15c4019b04930066c068c019b056d0066c0284019b048d0066c15cc019b050f0066c0224019b00ab0066c0614019b06170066c29f4019b08650066c155c019b055b0066c157c019b00bb0066c1b3c019b01290066c033401eb00f50082c1274020b05750082c2a54020b06730082c0414028701b302c3403d60ac600f5831c803d60ae600f582b6803d6128200f582b2803d60b0e00f582b0803d613c200f582ae803d6108200f584e6803d60dca00f58312803d613da00f582ba803d60982008e8066c04cc019b012d0066c0a74019b05710066c124c019b056d0066c0284019b048d0066c068c019b05730066c143c019b00890066c02ac019b01850066c29f4019b08650066c155c019b055b0066c157c019b05630066c0474019b00bd0066c02cc019b00af0066c15bc019b02090066c1b3c019b06930066c09d4019b01fd0066c03d4019b077f0066c1af4019b048b0066c15d4019b07a30066c2a54019b08450066c2aa4019900f582b9803d609de00f582b8803d6092600f580d1803d60ada00f58050803d6091a00f58287803d6011200f58055803d6030a00f5830b803d614fa00f58432803d60aae00f582ad803d60abe00f582b7803d6041200f58367803d6051e00f58079803d6128200f582c3803d613c200f580d9803d609f200f5807a8050e0c920143814f8050e040607208094c04cc0253029d0094c2194025305570094c156c0253055f0094c0bfc025303070094c274c025305750094c2a540209008b82b88022e0926008b80058022e0ada008b80508022e091a008b80d18022e0ae6008b82878022e0112008b80558022e030a008b853e8022e10e2008b80b08022e016a008b80598022e015e008b82b78022e0412008b83678022e0556008b844e8022e0c8e008b85338022e0e4a008b82458022e0912008b81518022e011601298475804a60cce012981af804a6068a012982d0804a6049e012982cc804a60ab2012982ae804a60ac2012982b2804a6115a012980948050e0286014980288052600ae014982cd8052614ca066280a1c0adc0287089d00a1c21c40287034500a1c16640287059100a1c16140287056f00a1c13a40287057100a1c15b4028707a300a1c198c02870a6500a1c0cec0287084900a1c04240287001f00a1c00d4028706eb00a1c09840287010f00a1c1dac0287081300a1c0a640287035300a1c08c40e51) (ReplayFast.packedGroup 3 0x2ab0066c124c019b056d0066c0284019b048d0066c15cc019b050f0066c02ac019b01850066c1944019b01610066c03ac019b011d0066c02ec019b00af0066c2a44019b00e70066c0a74019b01330066c0504019b0a350066c022c019b08ad0066c221c019b09130066c0e5c019b03950066c0a14019b01c30066c06cc0e19008b82c98022e0b0e008b80e18022e0432008b80d981c32004b000b0012c1b3c004b09ff0012c29a4004b056d0012c15c4004b00a10012c068c004b00890012c1234004b005f0012c09dc004b04930012c15cc004b050f0012c047c004b06cb0012c11fc004b08650012c155c004b055b0012c157c004b00ab0012c02d4004b071b0012c0974004b02ab0012c0614004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x258246800960926002580d1800960ae6002582878009601560025805a800960e360025812e8009604ee002583658009608fe00258244800960d9e002585348009613fe0025801280336055200cd804c80336019a00d980288036600ae02e28066c002c019b06cf0066c27fc019b08650066c155c019b055b0066c157c019b01a30066c15c4019b) (ReplayFast.packedGroup 0 0x96023e002582b68009600be00258005800960112002582b8800960142))))
def a11 : List (Nat × Nat) := [(18,0xe203e41e40af056028013a09103f01f40e206703080b805201c), (28,0x3880f907903c015e0a004881f40e006603080b405201c), (29,0x3c013c0980380184082021), (66,0x7101f20f2078038015e0ac04881f80fa06603080b805201c), (69,0x6b034382bc14009d048822009c04c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6382b88018e0346006382b68018e0142006382468018e0926006382b98018e0a1e006380548018e0162006380c28018e1342006384488018e016e006381368018e05560063843f8018e010e006383598018e1156006380038018e00120063833a8018e151208768014c03f4005305710014c124c0053000b0014c068c0053056d0014c02840053048d0014c15cc0053050f0014c0154005300a90014c0614005306bd0014c15d4005300b10014c26840053011d0014c02cc005300af0014c09b4005302ab0014c21fc005306cf0014c2274005300890014c2a84005306730014c1594005305610014c1574005305590014c0094005308650014c1684005305570014c156c0053055f0014c158c005309490014c222c0053094f0014c2994005308a90014c220c1101002582b6800960ae20025805080096091a00258249800960ae600258287800960152002580c280096016e00258058800960d720025835a81d220043000b0010c068c004302770010c1b3c0043056d0010c15c4004300a10010c1234004305730010c143c004304930010c18e4004300210012c00940053005f0014c00a400c703670031c0fb400c70a690031c27fc00c700870031c11fc00c703130031c0e9400c700ab0031c1b2c00c700170031c02ec00c704b90047400a60ada0029802f800a610de00298005800a603460029813b800a60d9e002982b8800a6014200298246800a60ae600298287800a6092600298155800a604c60029844e800a60c7200298044800a6023e00298055800a60d9600298057800a60176002980c2800a609120029823f800a60ca200298432800a6069e002982d0800a60b4600298534800a614ea002984a7800a60aba00298028800a6128e00298443800a60ac20029845681592004b085f0012c156c004b055f0012c158c004b06010012c002c004b01a30012c15b4004b05710012c0284004b048d0012c15cc004b050f0012c124c004b00250014c20f4005303ed0014c021c0053047f0014c02ac005300b70014c1acc005306b1033a4009610de0025800580096034600258367800960ada002582b880096014200258246800960ae6002582878009609260025813180096113a002580448009601560025805780096016600258012800a612d600298432800a6069e002982d0800a607de002982d1800a614d20029853a800a6129e002982ba800a60aba00298028800a6002e00298443800a60ac200298442800a60aca0029854e800a60f4608ac8012c15b4004b05710012c0284004b048d0012c124c004b01a30012c15cc004b050f0012c0224004b00ab0012c0614004b01610012c0474004b00b70012c217c004b055b0012c157c004b05630012c0aac004b056f0012c13a4004b089d0012c11fc004b01350012c00a4004b0a5f0012c1acc004b08ab0012c1f3c004b06470012c20a4004b094d0012c1ecc004b06230012c0384004b056b0012c2504004b05750012c0a8c004b07a50012c187c004b024f0012c1594004b02990012c049c004b08a30012c1ca4004b05790012c0a2c004b02310012c1dcc004b005704c1400860016002180d1800860d9e002182b6800860ae20021805080086091a002182b9800860a1e002182498008604c60021844e800860c720021801080096010a002582578009600be002582ba80096004a006382c08018e0dae006383398018e0aca006382b08018e0aba006382ac8018e00c6009f84328027e06b6009f82d08027e0aae009f85348027e13fe009f853a8027e129e009f82ad8027e0076009f82eb8027e002e009f82af8027e015e009f80598027e0176009f84428027e0ac6009f84438027e128e08448031c227400c704b10031c12bc00c705750031c160400c706d70031c19cc00c705650031c158400c7055d0031c156400c705550031c166400c7056d0031c017c00c7000b0031c068c00c702770031c1b3c00c705710031c028400c7048d0031c15cc00c7050f0031c124c00c7056f0031c13a400c706390031c021c00c7047f0031c02ac00c706cb0031c02d400c700bb0031c048400c704b90031c206400c7008f0031c097400c702670031c018c013f092d004fc0de4013f0a8f004fc198c013f023103884018e0ada0063802f8018e0016006380438018e0ae2006380508018e091a006382498018e0346006382b98018e0a1e006380558018e016a0063840c8018e04ba0063805d8018e0c720063813b8018e08fe006383658018e0972006380478018e016e006382578018e0aea006382c08018e0dae006383398018e0aca006382b08018e0aba006382ac8018e0aaa006382588018e0d9e0063844e8018e14d2006384ff8018e00760063806c8018e129e006384bd8018e0aa6006384a38018e0aae006382ad8018e0abe006382b18018e00c6009f804b8027e02da009f83518027e108a009f80458027e021608b28031c118400c7046b0031c002c00c7056d0031c15c400c700a10031c123400c704930031c068c00c705730031c143c00c700ab0031c061400c700bd0031c02dc00c702630031c1aec00c70063004fc04e4013d00d98043803660d9e00d9844e803660ada00d9854780366002e0928804fc15bc013f0267004fc1a4c013f04e9004fc15cc013f0209004fc002c013f06cf004fc29a4013f09ff004fc00ec013f0a91004fc093c013f01fd004fc077c013f0329004fc06cc013d002582b68009600be002580058009603460025813b800960d9e002582b880096014200258246800960ae6002582878009609260025815580096113a0025804480096023e00258055800960d960025805d8009602c2002580c28009609120025823f8009601d60025832880096004a00d984758036606be00d981ab803660b4200d98126803660ab200d982ae803660ac200d982b280366019a00d9845680366050e00d9853e803660a7e00d9815481f22019b089d0066c12c4019b08710066c1664019b06390066c15b4019b09470066c28d4019b033b0066c29940cc5) (ReplayFast.packedGroup 3 0x26d0003c0aac000f01850003c1aac000f06bd0003c2684000f08910003c02ec000f00b50003c21fc000f02770003c18e4000f00870003c001c010b00090042c2064010b06cb0042c2a24010b04b90042c023c010b046b0042c1184122d00638044820ca005300fd0014c15c4005304930014c002c005301a30014c15b4005300a10014c1234005305730014c143c005300550014c02a4005301850014c1af4005305750014c02c4005309a10014c0474005300b30014c02bc0053026d0014c0aac0053087f0014c1b3c005300290031c160400c706d70031c018c010b08650042c155c010b055b0042c157c010b05630042c2524010b088b0042c0c14010b0a650042c0e6c010b088304404018e00aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x783558001e0aea000780148001e00be000780318001e0b020007836b8001e000e00858432802160aae008582ad802160abe008582b1802161292008584228021602ce008e8003c15b4000f005f0003c12b4000f04ab0003c068c000f05710003c0284000f048d0003c124c000f05730003c143c000f00550003c02a4000f00b10003c03f4000f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x782878001e0926000781558001e0c72000781368001e01fa0007802a8001e01520007843f8001e01620007805a8001e01760007808e8001e030a000784d08001e0d7a) (ReplayFast.packedGroup 0 0x1e0016000780d18001e0ada000782b88001e0142000782468001e0ae6))))))
def a12 : List (Nat × Nat) := [(3,0x7101f20f2078038015809103e818405201d), (16,0x1c407c83c81e00e005602440fc07d03080b805201c), (18,0x38808003e81c40b804101800b404001d), (49,0x4a00e206702080dc052024), (102,0x71026c0f907902b0138092048819c0ae03e01c00b004c01c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e90070c227401c30a950070c2a8401c3028f0070c040401c301030070c03dc01c304010070c235401c300e1007ac0e6401eb0a65007ac0c0c01eb046f007ac014c01eb001b007ac1d3c01eb07a7007ac1d3401eb0a41007ac0a2c01eb03ff007ac097401eb0067007ac1d1c01eb021f007ac1e9401eb068d007ac101401eb0a990463403860ae600e182b780386041200e182b6803860ae200e1805080386091a00e1801780386009a00e1800f803860c2a00e1829a803860ea200e182908038604ea00e182028038604c200e1814880386049a00e18390803860402065e806cc002401b30865006cc155c01b3055b006cc157c01b30563006cc180401b30595006cc102401b30575006cc15bc01b3024f006cc25b401b30565006cc158401b3055d006cc156401b305a1006cc227401b3000b006cc1b3c01b303c9006cc25f401b3056d006cc15c401b300a1006cc123401b30493006cc068401b30573006cc143c01b30089006cc02ac01b30161006cc02ec01b300b5006cc02cc01b30277006cc098c01b304e9006cc18e401b30a69006cc29d401b30303006cc005c01b3004f006cc036401c302970070c017c01c300630070c047c01c306210070c121c01c307b70070c18b401c307550070c2a7c01c3084b0070c0ffc01c304010070c0a1401c300350070c19bc01c3028b0070c187401c3080f0070c098401c307470070c0a4401c3095d020240366009e00d982b680366002e00d98300803660b2a00d982b880366014200d9824680366092600d980d0803660ae600d9828780366011200d9805580366030a00d9805e80366016600d980578036601b200e1824580386098a00e18263803860e9a00e18066803860c4a00e1846a80386109a0ac2806cc2a5401b30573006cc15bc01b30209006cc068401b30571006cc124c01b3089d006cc205c01b30781006cc189401b302a9006cc026401b30295006cc187401b3068d006cc0a440e4100cd8027803360ada00cd800b803360ae200cd805080336091a00cd82b9803360a1e00cd8425803360e9a00cd829980336006a0ac28004c002c0013056d0004c15c4001300a10004c1234001304930004c0684001305730004c143c001300890004c02ac001301850004c02ec001300b70004c02d4001300b30004c02bc001300b10004c1b3c0013089d0004c11fc001301350004c1ad4001306b30004c22ac001308330004c1f3c0013094d0004c1ecc001307690004c1d84001305750004c131c001300970004c01b4001308b90004c1c94001305950004c18040013083f0004c158c0013055f0004c156c001305570004c154c001305970004c1544001305850004c00b4001307bb0004c0024019b00410066c03dc019b09ab0066c1adc019b05d30066c2964019b06150066c180c019b0a650454400b60d9e002d82b6800b60ae2002d8050800b6091a002d8131800b614d2002d84ff800b614ea002d8301800b6009e0a608010c09dc0043000b0010c1b3c0043056d0010c15c4004300a10010c1234004305730010c143c004304930010c098c004302a70010c068c004300070010c0084005b027d0016c016c005b00830016c1ccc005b00ab0016c02bc005b00b30016c02e4005b011d0016c00b4019b00cd006cc219401b3035b006cc0b2401b303cb006cc103401b30557006cc29a401b309ff006cc15d401b3055b006cc0c1401b3039b006cc00ec01b30581006cc157c01b30a4b006cc214401b30017006cc221c01b30011006cc1b5c01b30563006cc005401b30885006cc18a401b305c1006cc220c01b30857006cc181c01b30a79006cc03bc01b30005006cc03ec01b3078d03b9403360ada00cd82b880336014200cd824680336092600cd82b9803360a1e00cd804180336015600cd80c280336017200cd805b80336016a00cd854282a1a005b000b0016c15b4005b05710016c0284005b048d0016c124c005b01a30016c15cc005b050f0016c020c005b00ab0016c0614005b01610016c02ec005b00b90016c02dc005b00b50016c016c005b027d0016c1b3c005b02ab0016c206c005b002d0066c12c4019b04af0066c018c019b01450066c047c019b06d10066c29bc019b04890066c1204019b079d0066c1a1c019b071b0066c025c019b02850066c1944019b02610066c1f54019b025d0066c29f4019b07190066c1c3c019b01b70066c033401b302b702e0400b60016002d8041800b60ada002d82b8800b60142002d8246800b60926002d80d1800b60ae6002d8287800b60156002d805a800b600b6002d8410800b60172002d8363800b6016e002d840d800b60d9e002d844e800b6013e002d8534800b6005a00d9802b800a2013f08eb004fc0d74013f05a1004fc15d4013f0559004fc1894013f055d004fc19cc013f056502b0400b60016002d8041800b60ada002d82b8800b60142002d8246800b60926002d80d1800b60ae6002d8287800b60156002d805a800b600b6002d8410800b60172002d8363800b6016e002d840d800b6030a002d808e800b60176002d8059800b6015e002d8367800b604c6002d8153800b6113a002d8534800b613fe002d8014800b6010a002d80168027e01e6009f853b8027e15a6009f84548027e0aca009f82d08027e0ac2009f82ae81562010b05710042c124c010b05730042c15b4010b0a7d0042c20a4010b09130042c025c010b015704de400b6113a002d82b6800b60ae2002d8050800b60106002d8363800b6091a002d802d800b61042002d8014800b610ca002d82ab800b60ab6002d82af800b60ac6002d813b800b60d9e002d831c800b61282002d82b2800b60ac2002d82ae800b60ab2002d82d0800b614ea002d8525800b610a2002d800b800b60022002d8047800b60c52002d8260800b60aea002d846d800b60c4a002d823c800b60c32002d848f800b614c6002d8441800b6116e002d80168021602b207728014c0c1c0053094f0014c15d4005305a10014c1894005305590014c19cc0053055d0014c15940ac1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd98367803660ada00d982b880366014200d98246803660ae600d9828780366092600d9844e80366011200d980d080366015600d9805a80366017200d9800480366081600d9843280366079200d982048036612fa00d982ab803660aea00d982ad803660abe00d982b1803660c0200d982ca8036601b200e181f58038600b600e1831b803860d8e00e1841080386073200e18312803860c5e00e1853280386023e00e183ce80386060600e1856181c6a01b30009006cc219401b30557006cc156c01b3055f006cc158c01b3096d006cc159401b30561006cc157401b30559006cc168401b3000b006cc15b401b30571006cc028401b3048d006cc124c01b301a1006cc15cc01b3050f006cc022401b300ab006cc061401b300bb006cc02d401b306cf006cc0aac01b300d90070c1eec01c300e1007ac017c01eb0063007ac122401eb07a1007ac03d401ef08d5007bc21fc01ef004d007bc014c01ef0399007bc2994060500f5831c803d60ada00f584a3803d6146a00f581cc803d614ca03028070c25b401c305650070c158401c3055d0070c156401c300090070c168401c300d90070c1eec01c308650070c155c01c3055b0070c157c01c305630070c180401c305950070c102401c305750070c15bc01c3024f0070c002c01c3056d0070c15c401c300a10070c123401c304930070c068401c305730070c143c01c300890070c02ac01c301850070c058401c300bb0070c02cc01c300af0070c1b3c01c3) (ReplayFast.packedGroup 0 0x3660016))))
def a13 : List (Nat × Nat) := [(4,0x3880f9079038012207d038818005a029), (16,0x7101f20f2078038015809103f01f40c2029), (20,0xf2056028813006a0330190058018), (22,0xba05540e204b025011e08c03e41e40e004e82440c004101e00c005a029), (66,0x38817c0b004b810007d03881840aa03e01780a4040019), (79,0x1e40ac051027012406a033019005801c), (102,0x2aa071023c118040015c08203c014807c032014), (108,0x7101f20f207002b012207e03e81c40c0029)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d0063c19cc018f056502b040086152200218005800860ada002182b880086014200218246800860926002180d0800860ae6002182878008601120021805580086030a0021805c80086016a0021836780086000e002185638008604c60021815380086113a002185348008613fe002180d880086129e002182a9800860aae002182ad800860abe002180108031e00b600c783638031e104200c7849e8031e14ee00c7806380366050e00d9807c8036614fa00d9856980366055200d9804b80366137a00d9841280366053e00d982c9803660a7e07c88063c0224018f056d0063c15c4018f00a10063c1234018f04930063c0684018f05730063c143c018f00ab0063c02d4018f005b0063c2084018f00b90063c1b1c018f089d0063c253c018f05530063c155c018f055b0063c157c018f05630063c0614018f00bb0063c13b4018f06cf0063c18e4018f09410063c1594018f05610063c1574018f05590063c1554018f002d0063c1b94018f06250063c1664018f05750063c163c018f049f0063c12fc018f04c10063c2534018f05850063c023c018f029d0063c0074018f00390063c09cc018f04810063c1bd4018f069b0063c09e40cfd003982b6800e600b60039805c800e6016a00398044800e60ae200398050800e6091a0039831c800e6116e003983b1800e60b4e003980aa800e604ca0039822c800e60f3a05b68016c15b4005b005b0016c15c4005b00a10016c1234005b04930016c0684005b05730016c143c005b00890016c02ac005b01850016c0474005b00bb0016c02e4005b00b50016c02cc005b08450016c223c005b08490016c1abc005b00990016c0254005b07730016c26f4005b01570016c0564005b07810016c1224116d0021844e80086129e002182a9800860ae6002182b78008615220021810680086049e002182b6800860ae20021805080086091a00218249800860342002182878008601120021805580086030a0021808e8008601760021805a800860166002182768008604ee002183678008605560021834980086126e0021817280086062a002182d1800860aea002182ae800860ad2002182b0800860aca0021833980086152a00218550800860c8e0021841480086051e0021807d80086115a0021843a80086061a002180848008610920021800f800860eb6002181358008601320021801a800860bb6002183a1800860c2e002183c08008609ca0021826d800861306002182448008609ea0021814d8008604aa002181028008603c6002182be800860a1a00218225800860042002d8365800b61026002d8357800b60532002d8185800b60ee6002d84b2800b601ca002d8352800b60b12002d8187800b60426002d80f0800b60a8a06948010c15cc0043056f0010c08340043024f0010c0584004304e90010c1a4c0043056d0010c09d40043008d0010c07f4004304d10010c0024004305150010c1e94004307570010c0a140043030f0010c0a7c0bfd0009808e80026053200098093800260e5200098145800260ee6000983f08002601ca0009839780026018e07948003c002c000f06cf0003c0084000f0a2f0003c0024000f002d0003c101c000f0007001cc015c0073035b001cc29a40609002d8004800b60016002d8010800b6033e002d813b800b60ada002d82b8800b60142002d8246800b60ae6002d8287800b60926002d8043800b608fe002d8055800b6016e002d80cc800b60d66002d8358800b611ca002d8016800e6088200398439800e60aea05808016c15c4005b05730016c002c005b050f0016c09dc005b047f0016c021c005b00210016c15b4005b00a10016c1234005b04930016c067c005b00ab0016c0664005b08e50016c02dc005b06b10016c1acc005b00b90016c02d4005b00090016c28bc005b02710016c1b3c005b02630016c0a9c005b089d0016c001c005b00570016c00e4005b00610016c2a1c005b0a6901894002600160009801080026033e000982b88002602d200098156800260ada0009805080026091a000982b9800260a1e000982498002601120009805580026030a000980cc800260f9a00098313800260012002d8432800b60aae002d82ad800b60abe002d82b1800b60c02002d801680366058a00d98204803660b2a00d982ba8036613aa00d984da8036613ee00d984ac80366098e00d985708036612d209388016c002c005b019f0016c28bc005b06cf0016c0aac005b02630016c0144005b08d90016c1594005b05610016c1574005b05590016c1684005b0a75056a400260ae200098010800260016000982b680026014200098246800260926000980cf800260ae6000982878002601120009805580026030a000983e680026033200098517800260d9e0009815580026026a00098004800b611f6002d843d800b60c8e002d8414800b6000e002d802b800b6051e002d808b800b6127609d08010c002c004306cf0010c15b4004305710010c02840043048d0010c15cc0043050f0010c124c0043089d0010c18e4004300210016c0364005b04410016c101c005b092b0016c15d4005b00870016c11fc005b05810016c1b5c005b05950016c1804005b05630016c157c005b055b0016c155c005b05530016c0384005b032f0016c00b401eb07bb007ac014c01eb00ad007ac20b401eb0655007ac02d401eb0a590326400b6010e002d8367800b60ada002d82b8800b60142002d8246800b60ae6002d8287800b604c6002d853a800b6009e002d8056800b6015e002d8059800b6016a002d805b800b201c304410070c15d401c305810070c1b5c01c305950070c180401c305630070c157c01c3055b0070c155c01c305530070c002c01c300870070c227401c306cf0070c24ac01c3056d0070c15c401c300a10070c123401c305730070c143c01c304930070c18e401c30a650070c29a401c303bd0070c1eec01c3002f0070c013401c300ad0070c20b401c306550070c02cc01c300b50070c193401c3005d0070c007401c308190070c117c0ea1) (ReplayFast.packedGroup 3 0x5550004c1574001305750004c1664001305610004c1644001305650004c1614001306730004c2a5400130aa10004c191c001308290004c03ec001308ad0004c23b4001301090004c21240013001f0004c06d40013075b0004c09ac001300990004c00d4001307810004c1224001302a30004c002401b306cb006cc204c01b30299006cc21ac01b3023103944002604c2000980b0800260ade00098274800260d26000982b9800260ada0009813a80026011a0009802e8002603fa0009800480366039a00d983d2803660af600d981b18036603c600d9810b81cd2018f089d0063c15b4018f09870063c0b5c018f02df0063c1554018f005b0063c1b1c018f05750063c1564018f08210063c1894018f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa650004c2274001308eb0004c154c001306670004c15cc0013056f0004c2a440013020d0004c093c0013056d0004c15c4001300a10004c1234001304930004c06840013050f0004c0224001300ab0004c0614001300b50004c02cc001302770004c0aac001302630004c13a40013086f0004c168c001302b90004c0d1c001303690004c0cf40013) (ReplayFast.packedGroup 0 0x13000b0004c1b3c0013))))
def a14 : List (Nat × Nat) := [(3,0x1c407c83c81e00e005602440fa029), (4,0xe203e41e40ae056827013209103e81c40cc06101700a404001c), (16,0x7101f20f2078038013a09103e81c40cc0610148080038018), (22,0xe046af0e203800fa07103081680a804101780a404001f), (28,0xe205040e8071036815008203c01780a404802200e0060024006), (99,0x71025c12807902b8138098038819807c03801800a4038018)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8127800b60ada002d82b8800b60142002d8246800b60926002d80d0800b60ae6002d8287800b60112002d8055800b60176002d805a800b60166002d8057800b604ee002d8367800b6113a002d831c800b6002e002d8443800b6110a002d8070800b6115a002d8422800b60aca002d8016801960ac2006582ba801960aba0065824f801960986006582d18019600ce00658372801960982006582a980196011e006582cb8019600ca00e582a8803960f6a00e582c282b0a00cf00bd0033c02cc00cf05710033c00d400cf066f0033c11940a79006582b6801960ae20065805080196091a00658249801960342006582b9801960a1e00658044801960156006580c2801960d7a0065802b80196016a0065805980196015e0065831c8019600ca0067803380396009600e584298039604d600e5808981eaa01c3011d0070c29e401c3028f053d400b600ae002d82b6800b60ae2002d8050800b6091a002d8249800b60342002d82b9800b60a1e002d8044800b60156002d80c2800b602c2002d8059800b6015e002d82b7800b609d2002d854a800b61542002d8010800b6102e002d8533800b60c4a002d804c800b60246002d83d5800b6022a05148010c005c004300570010c09a40043048d0010c0a9c0043048b0010c18240043084b0010c0a6400430119028a400260016000982b6800260ae20009805080026091a00098249800260342000982b9800260a1e00098044800260156000980c280026023a0009805d80026016a000980598002601620009836780026000e000985638002604f60009813b8002605560009813180026113a000980048008604da0021807e8008600aa002183278008610fe0021835e80086111a00218355800861122002182ba80086106600218550800860042002d84a7800b614ca002d8454800b6005e002d83ee800b61092002d8234800b60916002d823a800b60b76002d8315800b60262002d8099800b60ba6002d822981772004306730010c1594004305610010c1574004300550010c09b4004301a10010c15c4004305730010c143c0043056d0010c154c004309b90010c155c0043055b0010c157c004305630010c28ec0043065d0010c1abc0cb100098005800260ada000982b880026014200098246800260926000980d0800260ae600098287800260112000980558002602c20009805c80026016a0009836780026000e000985638002609da000980048008600a20021806c80086023e00218010800b6005a00e1853280386067a00e180a28038614e200e1831680386036a033e8010c002c004306cf0010c29a4004309ff0010c008405e100d9844e803660ada00d9801c80366018e00d9853280366127e00d9819e80366068600d982aa8036600b600d98363803660aea00d982ac80366104200d982ae803660c4a00d982b0803660ce60564801cc22740073056d001cc29a4007309ff001cc0b940073005b001cc1b1c00730821049e400260016000982b6800260ae20009805080026091a00098249800260342000982b9800260a1e00098044800260156000980c28002602c20009805d8002601720009805a800260d9e0009800380026158e00098276800260556000985488002600120039802f800e600c60039808f800e604e600398244800e60ca200398010800e6005a00398532800e6007200d980a2803660da200d98538803660eae00d9813c80366037200d9814e81bca0073089d001cc23ac00730553001cc199c007300eb001cc15cc0073056f001cc08340073024f001cc15c400730493001cc18e40073056d001cc168c0073033d001cc0d8c0073055d001cc251c00730561001cc1594007308ad001cc0a1c00730a7d001cc20a40073053f001cc0aa400730133001cc1c84007308ed001cc0a7c00730545001cc1d5400730965001cc03a406c1002d808f800b605ae002d80a2800b614e2002d8316800b6036a02da8010c002c004301a10010c15c4004302ab0010c124c0043056d0010c02840043048d0010c15cc0043050f0010c0224004300ab0010c0614004300b50010c018c004304890010c1944004301610010c047c004300eb0010c017c0043056f0010c08340043024f0010c02ec004300b90010c13b4004306cf0010c2274004306390010c29a4004309ff0010c06c40043094f0010c29c4004305530010c0b94004305a30010c0c3c004309470010c1574004305610010c1594004308ad0010c0a1c00430a7d0010c20a40043053f0010c0aa4004301330010c1c840043030d0010c0a7c004305450010c1d54004309650010c03a4061500098548800260016000982b6800260ae20009805080026091a00098249800260342000982b9800260a1e00098044800260156000980c28002601720009805a800260d9e0009800380026158e0009815380026113a000980108002611d6000982a9800260aae000982ad800260abe000980638002614ca00098004800b600b6002d8363800b61042002d801c800b6005a00d9849f80366068600d982aa803660aea00d982ac803660c4a00d982ae803660ce600d982b281582005b00890016c29dc0059003982b6800e600b6003982b8800e60926003982b9800e6050e0039807c800e614fa00398569800e605520039804b800e6137a00398412800e6053e003982c9800e60a7e07c88016c0224005b056d0016c15c4005b00a10016c1234005b04930016c0684005b05730016c143c005b00ab0016c02d4005b005b0016c2084005b00b90016c1b1c005b089d0016c1b3c005b08eb0016c154c005b05570016c156c005b055f0016c158c005b01850016c02ec005b04ed0016c18e4005b002d001cc2504007306e5001cc189400730565001cc15d400730561001cc127c007304bf001cc1304007306bd001cc25340073055d001cc023c007300fb001cc0a7400730559001cc007400730587001cc155400730039006cc06d401b30599006cc09cc01b30481006cc164401b306f5006cc161401b30279006cc1a6c0d1d) (ReplayFast.packedGroup 3 0x658249801960342006582b9801960a1e006580558019601760065831c8019614ee0065800b8019601c200658047801960982006583df801960b7e0065822a8173a005b00570016c15b4005b05710016c0284005b048d0016c124c005b01a10016c15cc005b050f0016c0224005b00ab0016c0614005b00af0016c1b3c005b02ab0016c2274005b002d0032c22a400cb03a70032c154c00cb05750032c168c00cb055d0032c158400cb05650032c19cc00cb0a950032c2a8400cb06470032c20a400cb00fb0032c22b400cb08750032c0e8400cb07a30032c1b9c00cb02650032c001400cb09530032c0e7c00cb08c5027a400b610be002d82ad800b60abe002d82b1800b60ade002d802b800b61522))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5630072c015c01cb056d0072c15c401cb00a10072c123401cb04930072c068401cb05730072c143c01cb00890072c02ac01cb00bb0072c02bc01cb08570072c211401cb08410072c001401cb07a30072c197401cb05790072c122c01cb02650072c1ec401cb05870072c231401cb0953033b4019600ae006582b6801960ae20065805080196091a) (ReplayFast.packedGroup 0 0x72c19cc01cb05650072c157c01cb))))
def a15 : List (Nat × Nat) := [(4,0xe203e41e40f007002440fc07d0388184052018), (16,0x2e011807c83d81800b804001d40e206c030817408203c01b80c003e019), (22,0xe203e41e40bc057027813a08c03e81c40cc06102080b8052019), (28,0x1c409704a01f20f20570274124091038819807c03801800a403c018), (50,0x71017809d04601f80fa07803881a80cc0640308150082030017809803e019), (51,0x1c40a081e807c03c010007c03200b), (108,0x1c409704a01f20f2057024812207103300f80700300148078038018), (112,0xa082f013a08c04001840ae03e01b808003e019), (114,0x1c08cba1c407c827411807d03881840b405402080a404c019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5630039c180400e708d50039c165400e7049b0039c15d40c490039844e800e60c0600398532822a2003f0a91000fc15b4003f000b000fc1234003f0571000fc0284003f06cf000fc0224003f01a1000fc124c003f0573000fc143c003f00ab000fc02d4003f00b9000fc0024003f0185000fc0584003f00bd000fc02ec003f00b3000fc02c4003f02ab000fc098c003f089d000fc217c003f0365000fc1054003f0311000fc156c003f064f000fc243c003f0575000fc2994003f055f000fc0e8c003f0563000fc00bc003f0601000fc2354003f0595000fc1854003f001f001cc2a5400730aa1001cc26bc0073005d001cc220400730535001cc1d4400730291001cc1044007300390039c189400e702950039c185c00e705450039c0aa40f9100398249800e602d60039840b800e60a7a0039825e800e600e6003983ab800e60a32003983ca800e6024e0039807681e2a00130a690004c25fc0071000380058000e0ada000382b88000e0142000382468000e0926000380d08000e0ae6000382878000e0112000380558000e03320003805c8000e016a000383678000e000e000385638000e0006000985178002602d2000983138002600a20009802a8002600ae00d88001c002c0007056d0001c15c4000700a10001c1234000704930001c0684000705730001c143c000700890001c02ac000701850001c0584000700bb0001c02e4000700b50001c02c4000706cf0001c001c00070ac70001c13b40007089d0001c0024000700570001c2a4400070003007bc12ac01ef005f007bc018c01ef011f007bc28d401ef0487007bc122401ef0481007bc1c6c01ef00eb007bc001401ef00f70082c1594020b05610082c1574020b002d0082c0404020b08eb0082c154c020b05570082c168c020b055b0082c0514020b0a710082c157c020b062d0082c06d40b0d010182b880406092601018155804060ae60101807e81aaa005b056d0016c15c4005b00a10016c1234005b05730016c143c005b00890016c02ac005b00b50016c017c005b011f0016c1c6c005b00050016c018c005b04870016c0584005b00b90016c13b4005b02630016c06c4005b0a710016403de0ae200f78155803de092600f780c2803de0ca200f7808e803de015e00f782b6803de115a00f7807c803de110e00f78078803de155600f783b8803de0fbe00f783cc803de0ce200f7808881252005b085f0016c156c005b055f0016c0a5c005b056f0016c093c005b056d0016c15c4005b00a10016c1234005b05730016c143c005b00ab0016c0584005b00bb0016c1b3c005b04e90016c2274005b06390016c1594005b083b0016c1584005b05790016c1574005b05a30016c154c005b0a750016c005c005b084b0016c1884005b028b0016c18b4005b07470016c161c005b07c7027d4000e0ade000380058000e00ae000385488000e049e000382b68000e0ae2000380508000e091a000382498000e0342000382b98000e0a1e000380448000e0156000380c28000e023a0003805e8000e01760003805c8000e016a000380578000e0d9e0003844e8000e0c72000380168000e01ee0003802d8000e0d8e000380428000e0056000384108000e1282000382b28000e0ac2000382ae8000e0ab2000382aa8000e0202000384758000e0aa6000382ab8000e0ab6000382af8000e0ac600038001804160dca01058312804160b32010582ba804160b220105824f80416098201058261804160b0a01058047804160032010580748041600de0105829e8041608c6068e8001c22fc00050101802b804060ada010182b880406014201018246804060926010180d0804060ae6010182878040601120101805580406030a0101805c80406016a010180588040605560101807e80406112e010183558040610220101845b80406012a010180aa826f2000700890001c15b40007048d0001c016c000708210001c15c4000700a10001c1b1c000700570001c2304000708570001c2114000700010001c000c020307a30080c03bc0203065d0080c121c020307730080c22dc020301590080c18640203079d02e8403de00ae00f782b6803de0ae200f78050803de091a00f78249803de034200f782b9803de0a1e00f78044803de015600f780c2803de015e00f78367803de113a00f7842f803de01ea00f782ad803de0aea00f782af803de0ac600f7807b804060ce6010182b2804060ac2010182ae804060b46010182a98040611d601018237804060f460a3a807bc015c01ef056d007bc15c401ef00a1007bc123401ef0493007bc068401ef0573007bc143c01ef0089007bc02ac01ef0185007bc058401ef00af007bc02c401ef06cf007bc0aac01ef089d007bc2a5401ef0aa1007bc191c01ef0829007bc225c01ef00fb007bc23ac01ef0553007bc168c01ef055d007bc158401ef0565007bc22b401ef07a3007bc1b9c01ef048b007bc11c401ef0005007bc205c01ef0625007bc048c01ef07a5007bc252c0ead00f581b4803d601fa06bc8016c15bc005b000b0016c015c005b0a910016c093c005b056d0016c15c4005b00a10016c1234005b04930016c0684005b05730016c143c005b00890016c02ac005b01850016c0474005b00bd0016c02ec005b00b90016c02d4005b00af0016c13b4005b06cf0016c0a9c005b089d0016c18e4005b09ff0016c06c4005b002d007ac016c01eb06c7007ac021401eb0821007ac019401eb08a9007ac154c01eb0557007ac156c01eb002b007ac250401eb00e5007ac159401eb06e5007ac189401eb0561007ac15d401eb055d007ac127c01eb04c1007ac130c01eb0559007ac023c01eb0555007ac006401eb059b007ac154401eb0585007ac03a401eb006f007ac14f401eb04630347403a6158600e98326803a6090207628015c15b40057005b0015c09a4005705710015c124c005702ab0015c15bc005704e90015c0a9c005700f30015c191c005706510015c1224005708b70015c1d8c005702990015c056c005706090015c00ac0edd) (ReplayFast.packedGroup 3 0x5730004c143c001300890004c02ac001300b90004c02d4001306cf0004c0024003f001f0076c01cc01db005b0076c18dc01db06c70076c208401db00390076c154c01db05570076c156c01db055f0076c158c01db06010076c165401db06250076c15d401db04990076c126c01db049d046a401ce0d9e007381b2801ce062200738026801ce14ca03a2800fc15b4003f000b000fc1234003f0571000fc0284003f06cf000fc0224003f01a1000fc124c003f0573000fc143c003f00ab000fc02d4003f00b9000fc0024003f0185000fc02c4003f02ab000fc007c00e7005b0039c18dc00e706c70039c208400e700d90039c193c00e7090f0039c00e400e705530039c155c00e7055b0039c157c00e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6cf0076c15b401db05710076c028401db048d0076c15cc01db050f0076c124c01db02ab0076c18e401db085f0076c0d9401db05a30076c156c01db064f0076c243c01db05530076c157c01db00390076c158c01db0947046a4007e14d2001f84ff8007e12fe02ea8004c002c0013056d0004c15c4001300a10004c1234001304930004c06840013) (ReplayFast.packedGroup 0 0x76c25b401db05650076c158401db055d0076c002c01db))))
def a16 : List (Nat × Nat) := [(1,0x3880f907903c01c009103e81c40c2029), (4,0xe203e41e40e005702440fa0710330180052018), (15,0x1c407c83c81c00ae04e82481220800388180060018), (21,0x38817c0b004a02300f907b02000fa071030816c07003001780a4040019), (22,0x6b00e203fc1f20f205702b413a09104001c40ce04e02080f0052019), (28,0xba01c407c83c81c0092048818003c018), (57,0xe203e41e40e0057027012206002080b8042018), (116,0x55409400e00600290130064014006), (118,0x38817c09b04701f20f207002b813809104001f40ce0600170098040018), (122,0x17c057027010007d039818407802e), (128,0x38817c08e027010007d030809404001d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e70016c1d8c005b08490016c11a4005b04750016c16fc005b05b90016c1efc005b063300474006e04de001b83398006e0aca001b82b08006e0aba001b82ac8006e0aaa001b82b68006e00b6001b805a8006e0d9e001b82468006e0ade001b82748006e113a001b831c8006e130e001b84758006e124a001b82a98006e0aae001b82ad8006e0abe001b82b18006e111e001b82a68006e0d36001b82408006e116e001b84738006e0ec6001b814c8006e06f2001b822c8006e0462001b82d38006e05460728800cc24bc070900158005800560346001582b6800560ae20015805080056091a00158249800560ae600158287800560152001580c280056016600158058800560d9e0015815580056107a001581b38005610be00158189800560dae0015832780056121e001582ad8005614ca001582af80056074a001582b180056005e00158424821120013000b0004c068c001300030004c1b3c001300070004c2b1c0013056d0004c15c4001300a10004c1234001305730004c143c001304930004c098c0013056f0004c13a4001302a70004c2274001306390004c29a4001309ff0004c253c001303130004c0cd4001309270004c00ec001302ed0004c154c0013005b0004c020c001305750004c2a44001300a90004c155c001305810004c093c001300b50004c047400130a830004c156c001306d70004c157c001305630004c223c0013054d0004c00540013069b0004c1204001308b70004c239c001307630004c0a64001304590004c1ab4001305a70004c1b0c001302a30004c04ac001307290004c0a2c001307730004c1dc4001300d703c64000e0016000383678000e000e000385638000e0ae6000382768000e0ada000382b88000e0142000382468000e0a1e000382498000e05560003844e8000e0112000380d08000e0156000380588000e016a0003805c8000e0176000380b08000e030a000380018002612da00098004800660032001b82588006e095e001b802f8006e00c6001b808f8006e146a001b82ba8006e04e6001b82448006e0902001b838d8006e01ee001b80008006e10be001b84bb8006e0ab6001b83268006e0abe001b82b18006e0c02001b82ca8006e139e001b820b8006e0036002d81b2800b600a6002d8327800b6121e08d4800dc159400370561000dc15740037056d000dc15c4003700a1000dc15cc003704ed000dc02240037048d000dc143c003700ab000dc02d4003700b9000dc058400370063000dc09cc003700f7000dc168c00370553000dc02cc003706cf000dc098c0037002d000dc29d4003700350407400660012001980018006612da001982b2800660ac2001982ae800660016001982b6800660ae20019805080066091a00198249800660342001982b9800660a1e001980448006601560019805c80066016a0019836780066000e001985638006604ee0019844e8006601320019800c8006e00a6001b84758006e06ca001b84dc8006e0d8e001b84108265a0033000b000cc1b3c00330007000cc2b1c00330003000cc002400330099000cc15b400330571000cc02840033048d000cc124c003301a1000cc15cc0033050f000cc0224003300ab000cc0614003300bd000cc02ec003300b9000cc02d4003300b1000cc13b4003302ab000cc227400330639000cc006c0033005b000cc1b1c00330821000cc265c0033046f000cc193c0033090f000cc290400330877000cc235400330595000cc158c003306e5000cc18940033055f000cc15d40033055b000cc127c003304bf000cc1304003304c3000cc1af40033094d000cc155c0033067b000cc023c00330103000cc0a7400330553000cc09cc00330481000cc00640063043f0018c165c006301b50018c1544006306f50018c1614006302790018c193400630031029e4006e0ade001b85488006e049e001b81348006e030a001b805d8006e015e001b80588006e0ada001b82b88006e0142001b82468006e0ae6001b82878006e0926001b81558006e09d2001b831c8006e10be001b81b28006e082a001b82ad8006e08de001b83278006e121e001b82ba8006e0abe001b82b48006e0ac6001b83008006e11aa001b82ca8006e1482001b800d803b60cb600ed8046803b60f4e00ed8145803b613b200ed8207803b60e8e00ed82d3803b6054600ed8262803b612c6058c804cc15b401330571004cc02840133048d004cc124c013301a1004cc15cc0133050f004cc0224013300ab004cc02e4013300b5004cc1b3c01330263004cc27fc013300d3004cc0e8c0133004f004c4034e0ada00d3802d8034e0c6e00d383638034e104200d3853a8034e077e00d382a98034e0aea00d382ab8034e0c4a00d382ad8034e0b2a00d382af8034e0c020562804cc28bc0133056d004cc15c4013300a1004cc123401330493004cc068401330573004cc143c01330089004cc02ac01330185004cc02cc013300af004cc1b3c0133089d004cc217c013303cd004cc105401330977004cc0e8c0133055b004cc15d401330017004cc157c01330563004cc180401330595004cc2a84013300990069c033401a708d50069c1284108d00cd8254814c201330571004cc06840133056d004cc02840133048d004cc124c01330573004cc143c01330089004cc02ac01330185004cc2a8401330a95004cc0584013300b5004cc02cc013300af004cc125c013300cd004cc121c0133048b004cc11c401330817004cc1e0401330625004cc026401a701230069c21e401a707e50069c203c01a705150069c1d5c01a700050069c034c129500098001800260016000982b6800260ae20009805080026091a00098249800260342000982b9800260a1e00098044800260156000980c28002602c20009805d8002601720009805a8002601620009836780026000e000985638002609da00098004803b600be00ed8031803b604e600ed800f803b601ee00ed8039803b201ef011f007bc051401ef06d1007bc29c401ef0757007bc09e401ef01b9007bc0a740de5) (ReplayFast.packedGroup 3 0x3580d1800d60ada003582b8800d6014200358246800d60926003582b9800d60a1e00358054800d6023a0035805d800d60d5e0035832e819620063089d0018c261c00630a6501a0400b60ce6002d82b2800b60ac2002d82ae800b60ab2002d82aa800b60346002d82b6800b60ae2002d8050800b6091a002d8249800b60ae6002d8287800b60152002d8058800b60d9e002d844e800b6005a00318325800c6124a0a828016c15c4005b04930016c068c005b056d0016c0284005b048d0016c15cc005b050f0016c02a4005b01850016c0064005b005b0016c02ec005b00b50016c02cc005b00b10016c28bc005b02a70016c18e4005b001b0016c03f4005b064f0016c0404005b002f0016c1f74005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xed8246803b60ae600ed8287803b6015200ed80c2803b6003200ed82ba803b60b0200ed836b803b60ce600ed82b2803b60ac200ed82ae803b60ab200ed82aa803b6016200ed8367803b6055600ed8018803b60c9e00ed801a803b6013200ed8487803b6108a00ed82a9803b60ac600ed82ab803b60abe055a804cc22740133094f004cc29941151) (ReplayFast.packedGroup 0 0xed82b8803b6092600ed8005803b6034600ed82b6803b60142))))
def a17 : List (Nat × Nat) := [(1,0x1c407c83c81e00e004881f40e2029), (4,0xe203e41e40f0070027412207d0330184052018), (10,0x1c407c83c81e00ae04e02440fa07003080b8040018), (12,0x17c078038013808003e81cc0e003c), (13,0x7020e205041f20f6078038015c09c03801840a804101e00c005e029010007c038018), (22,0x38107101f20f6078038015c09c03e81c00cc06102080c005e029010007c030010), (24,0x2e907101f20f207802701240910380078038018), (26,0x1c407001f40c2057020809804001d), (76,0x2e807101f20f2049024403c018), (102,0x8f01740b603e01d808003e016), (105,0x71025c128079038015c09e04e8248100071033018007c03801800bc052010), (118,0x3880f907903c01c009c04881f40e0061013008003c018), (123,0xb804b82500bc05702b414809104001c40ce03e01b80c005e029)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24f0000c28bc000300030000c1b3c000300070000c2b1c000302ab0000c18e4000300310000c0064000305750000c1604000306d70000c00dc0003005b0000c020c000300010002c001400df04c70037c21fc00df04730037c29f400df08290037c169c00df03490037c025c00df016b0037c12d400df05cd0449400160106000582b68001600b6000580d1800160ae20005805080016091a00058249800160ae6000582878001600ae0005805480016030a0005805c80016016a0005805780016016200058134800160d9e000582b78001609d20005844e80016000a006f82b1801be0abe006f82ad801be0aae006f82a9801be11d6006f807e801be08de006f8327801be0202006f8551801be0f36006f843b801be116e006f83b1801be1222006f814c80292000b06d70002c1804000b00cb04224000601a200018041800060ada0001802d800060ae2000182498000603460001805080006091a000182b9800060a1e0001802b800060152000180c2800060032000182ba800060b020001836b800060ce6000182b2800060ac2000182ae800060ab2000182aa80006023a0001805d8000601720001805a80006015e000182b780006152200018127800060d9e0001827480006113a000183d1800060dce0001807780006152e0001832e80006090e0001823880006000a00018000801be0ee6006f8496801be127e006f83b8801be116e006f81bc801be0c9a006f8142801be01ae006f814c801be00de00f383ce803ce06f600f38453803ce0d1e00f38412803ce053e00f38130803ce1162037c8068c020c01a3056d0068c016c01a301a30068c15c401a300a10068c123401a304930068c15cc01a3050f0068c015c01a300a90068c02e401a300b30068c02c401a302690068c09dc01a306cf0068c227401a300170068c18a401a30a5d0068c24b401a300fd0342400de0346003782b6800de0ae200378050800de091a00378249800de0ae600378287800de00ae00378054800de030a00378057800de016200378155800de06ce0037842f800de08de00378327800de121e003782ad800de0f4600378422800de0ac6055e8018c002c006301a30018c15b4006305710018c02840063048d0018c124c006305730018c143c006300570018c02a4006301850018c0474006300bb0018c02e4006300b50018c02bc0063056f0018c2a440063024f0018c1b3c00630ac70018c13b4006302630018c18e4006309ff0018c06c40063001b0018c00c4006f0a75001bc0f0c006f0553001bc15d4006f0557001bc1604006f055b001bc1b5c006f055f001bc158c006f0601001bc00dc01a300cb0068c211401a304c70068c11cc01a30a7d0068c20a401a305a70068c05ac01a304b5033a4032e010600cb82b68032e00b600cb80d18032e04ee00cb82b88032e014200cb82468032e092600cb80b68032e133a00cb835f8032e0cda00cb8038819d2006f0563001bc19cc006f0083001bc15b4006f005b001bc015c006f048d001bc15bc006f04e9001bc15cc006f0289001bc1e8c006f06e7001bc03bc006f065d001bc121c006f0265001bc0014006f0773001bc1dc4006f08b7001bc0ee4006f00d7001bc0a64006f0587001bc229c006f0953033b400c60106003182b6800c600b6003180d1800c60ae200318050800c6091a00318249800c60ae600318287800c600ae00318054800c6017a0031805d800c6017200318059800c6015e00318134800c604ee0031831c800c6002e00318443800c610a200318070800c6149600318442800c60c5200318047800c600220031843b800c609820031848c800c60aea00318236800c61236003182c0800c6109e0031833a800c602d600318038814f2003700b3000dc02bc00370571000dc15b40037083d000dc217c003703a5000dc1b5c0037055b000dc005c00370887000dc03840037055f000dc22140037084502b140026000600098005800260d9e000980048006e095e001b82ba8006e0b02001b836b8006e0ce6001b82b28006e0ac2001b82ae8006e0ab2001b82aa8006e006e001b800d800c600a20031802a800c200370037000dc000c00370009000dc12bc00370575000dc1604003706d7000dc15b40037005f000dc002c003701a3000dc1b3c00370007000dc2b1c00370571000dc02840037048d000dc15cc0037050f000dc124c003702ab000dc098c00370639000dc02a400370015000dc03b4003700b1000dc02d4003700bb000dc061400370083000dc251c0037001b0065c03f40197064f0065c243c019701010065c1f74019708b70065c239c019707630065c11a4019704750065c12e4019705b90065c18cc011d001b80418006e0ade001b85488006e049e001b80d18006e0ada001b82b88006e0142001b82468006e0926001b82b98006e0a1e001b80548006e0d9e001b844e8006e125a001b85418006a006f0003001bc0024006f04af001bc15d4006f0581001bc1b5c006f056d001bc017c006f04ad001bc12ac006f000b001bc068c006f06cf001bc001c006f0ac7001bc09ec006f0571001bc0284006f048d001bc15cc006f050f001bc124c006f02ab001bc0a9c006f089d001bc18e4006f0a69001bc27fc006f094f001bc0c4c006f0927001bc00ec006f02ed001bc154c006f0083001bc02a4006f0557001bc02ec006f011d001bc0614006f0a83001bc156c006f0947001bc157c006f0563001bc223c006f0845001bc05b4006f00f3001bc191c006f00370065c24d4019707e30065c1dc4019700d10065c032c020b07850082c04f40bd50009800180026001600098367800260012010580828041e00a20107802a8041e05ba0107853280d02020b00090082c002c020b01a30082c000c020b06cf0082c001c020b0ac70082c15b4020b05710082c0284020b048d0082c15cc020b050f0082c124c020b02630082c15bc020b0a910082c02a4020b024f0082c0614020b00150082c016c020b00190082c15d4020b05810082c1b5c020b00ed0082c020c0059) (ReplayFast.packedGroup 4 0x58257800160aea000582c0800160dae00058005800160346000582b6800160ae20005805080016091a00058249800160ae6000582878001600ae000580548001601760005802f80016146a000580c280016023a0005805c80016016a000580578001615220005836780016158e000582768001605560005813180016113a000584ff8001603620005800d80016010600058002800c614ea00318494800c60aa6003182ab800c60ab6003182af800c60ac600318008800c6091200318328800c6108a0031842b800c601f20031853e800c601e200318561800c60552003183b8800c60f3a00318148800c6053e07c88008c017c002308b70008c1d8c002304b70008c1e74158500058041800160346000582b6800160ae20005805080016091a00058249800160ae6000582878001600ae000580548001601760005802f80016146a00058257800160962000580c28001601720005805a800160166000580578001604d2000582768001604ee0005831c80016002e000584438001610a20005852580016110a0005831480016011e000585578001600220005825c8001604f20005804a80016012e000582e080016116e000583d580016123600058089823f20003000b0000c068c0003056d0000c15c4000300a10000c1234000304930000c15cc0003050f0000c0024000300570000c02a4000301850000c02e40003056f0000c2a440003))
def a18 : List (Nat × Nat) := [(0,0x3880f907903c01c009103e81980c2029), (2,0x1c407c83c81e00ad04e82440fa0700338184052019), (4,0x3880f907903c01c009103e8184052018), (8,0x2aa04b825006701f00e006e03001780a4048019), (13,0xe205041e40f005e02b813c09d04602000e006101f00b8040019), (27,0x1c083880f005702700fa070030810405c019), (104,0xe203c81e009c03e81c00c204101780a403e019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56f000bc27fc002f0a75000bc0efc002f03c1000bc154c002f0575000bc05a4002f019f000bc155c002f055b000bc157c002f0563000bc1804002f0595000bc000c002f0399000bc293c002f05a3000bc26e4002f0083000bc1b14002f00ab000bc02d4002f0185000bc0664002f06bf000bc1b340c49000f80008003e000a000f80058003e0d9e000f85498003e1522000f81388003e0ae2000f82b98003e0a1e000f81558003e113a000f800b8003e14ca000f85348003e00aa000f80cf8003e00a2000f80398003e149e000f85648003e00ae000f80268003e0732000f81dd8003e010e000f8007823c200af019f002bc09dc00af06cf002bc15b400af0571002bc028400af048d002bc15cc00af050f002bc124c00af02ab002bc0d6400af0087002bc23340155005581c180156009a03c08028c002c00a300830028c15b400a3005b0028c1b3c00a300010028c2a4c00a300050028c005c00a30a690028c299400a3096d0028c2a4400a302a10028c09dc00a305710028c028400a3048d0028c15cc00a3050f0028c124c00a302ab0028c098c00a302a70028c15bc00a300ab0028c02d400a300b70028c02e400a301850028c066400a30a870028c00c400a3004d0028c0efc00a3038d0028c00e400a303c10028c279c00a301690028c1b1400a306cd0028c228400a306bf0028c172c00a304890028c22dc00a308e70361400c60ada003182b8800c6014200318246800c6092600318041800c60ae600318287800c60156003180cc800c6030a0031805a800c600b60031813b800c60d9e003182b7800c60706003180b4800c60d8a00318366800c60d7e0996800bc25b4002f0565000bc1584002f055d000bc1564002f0277000bc1b3c002f056d000bc15c4002f00a1000bc1234002f0573000bc143c002f0493000bc15bc002f0603000bc0cc4002f0333000bc154c002f0575000bc05a4002f019f000bc155c002f055b000bc157c002f0563000bc1804002f0595000bc000c002f05a1000bc293c002f0311000bc26e4002f0083000bc1b14002f00ab000bc02d4002f0185000bc0664002f06bf000bc1b340c4900058005800160d9e00058549800161522000580d18001600a20005802a8001600ae000580028005e005e001782aa8005e0ab2001782ae8005e0ac2001782b28005e0ce60017855f8005e117a001782b58005e0006001784388005e149e0017800b8001a005f089d0017c24fc005f0a6504c34005e03e2001780058005e0d9e001784ef8005e0ada001782b88005e0142001782468005e0926001780d18005e0ae6001782878005e0106001780558005e0332001780c28005e01760017805a8005e00b6001780028005e1526001785488005e00a20017802b8005e0132001782a98005e0aae001782ad8005e0abe0017802a8005e04ee001781558005e0ade0017845e8005e0ad6001780b48005e0d8a001784cf8005e10aa001783668005e0d7e001784748005e1286001784f1823ea000f02d70003c2994067900058005800160d9e000585498001615220005802b8001600a2000580d1800160ada000582b880016014200058246800160ae6000582878001609260005844e8001614d2000584ff8001609de000581778001612f600058178800160aea000582aa800160ab2000582ae800160ac2000582b2800160ce6000580018001610e2000585278001613be000580f8800160362000581728001605d2000580418001601f6000584f280016030a00aa8001c15b4000705710001c02840007048d0001c15cc0007050f0001c124c000700870001c27c4015500018005800060d9e000182b88000609260001813180006113a0001800380006158e000180018000600020005822080016125600058209800160aea00058041800160b020005836b800160b2a00058300800160ac6000582af800160ab6000582ab800160aa6000580028005e04d2001780048005e14ea001781bf8005e08de00178029829fa001302690004c020c0013056d0004c016c001302770004c15c4001300a10004c1234001305730004c143c001300170004c013c001306290004c02b40013069b0004c02cc001300b9052540016000200058001800160882000582ba800160b020005836b800160b2a00058300800160ac6000582af800160ab6000582ab800160aa600058005800160d9e0005800380016158e00058209800160106000582b68001600b6000582b880016014200058246800160ae600058287800160926000582b78001609d200058197800160072000585348001606fe0005802680016005e0005854880016015a000581278001601620005805980016016a0005805d80016030a00058413800160c2a0005843b80016051a000583ec800160c9e0005846980016090e0005815780016116e0005814c81c9a000300030000c002c000306cf0000c001c00030ac70000c15b4000305710000c02840003048d0000c15cc0003050f0000c124c000302ab0000c22740003056f0000c068c000300090000c015c00030a910000c02a40003024f0000c02c4000300b50000c02e4000300bb0000c0614000300010002c12c4000b04af0002c017c000b0a350002c15d4000b05810002c1b5c000b06730002c1594000b05610002c1574000b05590002c1554000b00050018c00dc006300830018c03440063006f0018c00c4012b0287004ac21fc012b0a7d004ac24fc012b02a9004ac025c012b0541004ac1474012b029f03e4401be0ae2006f8249801be0556006f844e801be0ada006f8444801be0ca2006f8496801be091200108018c020c006301a30018c15b4006305710018c02840063048d0018c124c006305730018c143c006300570018c02a4006301850018c02d4006300af0018c02c4006302690018c1b3c0063056f0018c13a40063089d0018c2114006305630018c157c0063055b0018c155c006305530018c23ac006300fd0018c11bc006301010018c2a8c0063079b0018c22dc006307630018c0a640149) (ReplayFast.packedGroup 3 0xa10002c1234000b05730002c143c000b04930002c0c4c000b02e50002c168c000b03150002c0c5c000b00890002c0684000b055d0002c15d4000b01690002c02ac000b05610002c0614000b01990002c1594000b06410002c189c000b06730002c2754000b09f70002c131c115900018005800060d9e0001844e80006000200058549800161522000580028003e12da000f82b28003e0ac2000f82ae8003e0ab2000f82aa8003e001e001780298005e009e0017800b800c607060031849f800c6033e0031802b800c614520031801880d92002f096d000bc1594002f0561000bc1574002f0277000bc1b3c002f056d000bc15c4002f00a1000bc1234002f0573000bc143c002f0493000bc098c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x639000bc26d4002f07cd000bc0114002f0047000bc14f4002f0279000bc003c002f008f000bc1304002f02a5000bc0624002f0575000bc2714002f0625000bc08cc1289000f82b98003e0ade000f81048003e0ada000f813a8003e011a000f83c18003e053e000f832f8003e038a07168002c2274000b094f0002c154c000b056d0002c15c4000b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x169000bc15b4002f00a1000bc1234002f0493000bc15cc002f050f000bc02ac002f0199000bc0614002f0161000bc02f4002f00bb000bc296c002f056f000bc13a4002f) (ReplayFast.packedGroup 0 0x2f0571000bc002c002f06cf000bc2c0c002f08bd000bc15ac002f))))))
def a19 : List (Nat × Nat) := [(0,0x7101f20f207002440fa029), (1,0x756381871010007f03e810405a029), (2,0xe203f81e40f0057027813007d02080b8052018), (3,0x7101f20f205702701240910170078038018), (4,0x2aa071008203c01780a403e019), (7,0x38817e05782a812208003f81e807c027), (11,0xe061c407c83c81e00e1057824410007d038819806001f), (23,0xba41c407c83c81380920488078038018), (42,0x7f038013c09c03f0180082021)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd84ff80036129e000d82a9800360aae000d82ad800360abe000d82b1800360c02000d8023800360542000d812b80036044a000d84e0800361436000d8148800361212000d850f80036011a000d80358003603da000d805280036033e000d8053800360ad6000d8178800361192000d819c800360612000d819580036065a000d819380036117a000d82bb8003608fe000d809c800360ace000d8057800360162000d833a8003600be000d8062800361026000d803b800360ed2000d83b08003600da000d812f80036001a001d8385800760e12001d83268007604c2001d812e80076003a080c8058c04e40163047f0058c002c016306cf0058c000401630a5b0058c09c40163008d0058c095c016305710058c124c016305730058c131401630af30058c0494016300c10058c025c016307ff0369402be01c600af809c802be055600af852d802be04e200af8005802be0d9e00af82b9802be04ae00af850d802be121200af84e0802be052200af82b8802be092600af80b5802be15fe00af8358802be019e00af807f802be017e00af806d81e1a00bb047f002ec15c400bb056d002ec02d400bb00b7002ec204c00bb0769002ec1d8400bb005d0057c01b4015f000d032640296054e00a5813180296001600a580008029614b600a5836780296160600a5853480296008e00a58150802960ae600a5812b80296143600a5813880296138200a5814880296055600a5848480296011a00a58035802960ade00a584ff80296143e00a5844e80296129e00a5813b802960ada00a582b880296014200a58052802be010e00af8529802be0b4200af8183802be05fe00af8180802be05fa00af82ac802be0aea00af82ae802be0ac200af82b2802be0ce600af8056802be095600af802f802be02c600af80a6802be024200af8062802be0ff209008056c19cc015b05710056c05a4015b02ab0056c0004015b0a5b0056c09c4015b000b0056c1b3c015b05730056c095c015b0a1b0056c2424015b09c10056c0a44015b0b030056c15b4015b00a10056c124c015b013b0056c2bcc015b09010056c2b9c015b019d0524402a6055600a980c2802a6033200a98450802a6098a09008052c0a9c014b02630052c002c014b00010052c296c014b06cf0052c2c0c014b0a690052c011c014b02a10052c15cc014b02570052c286c014b02710052c2704014b02910052c0aac014b09090052c0234014b006b0052c15bc014b09ff0052c287c014b056d0052c15c4014b00a10052c1234014b050f0052c124c014b04e90052c02ac014b01850052c0664014b00950052c05a4014b0a050052c145c014b04f30052c0a94014b0a470052c14dc15d10095805a80256113a009584a7802560aa6009582ab802560ab6009582af802560ac6009582b6802560ad60095818480256064e0095851f8025608fe0095802f8204a00d7056d0035c15c400d700a10035c124c00d700950035c067c00d700a70035c0c5c00d703090035c0cac00d7032d0035c016c00d7006b0052c230c014b007f041a402560ada009582b880256014200958246802560ae600958287802560926009580478025601060095805580256016a0095805b802560172009580cc80256150e00958184802560602009580a982412011f089d0047c253c011f05530047c168c011f03150047c0c5c011f02f90047c1574011f05750047c000c011f05610047c19cc0ac9008d81128023604ae008d82b78023609d2008d844e802360ae6008d80f8802360362008d806e80236148e008d811381eb2008f000b0023c1b3c008f09ff0023c29a4008f00010023c2c0c008f056d0023c15c4008f00a10023c1234008f05730023c143c008f04930023c2274008f00510023c011c011b00050046c016c011b00830046c02ac011b00b50046c02e4011b01990046c01bc011b06c70046c2084011b00570046c24f4011b06c10178401be0ada006f82b8801be0142006f8246801be0926006f8028801be0ae6006f8287801be0106006f8055801be0332006f80c2801be016a006f802d801be113a006f84a7801be0aa6006f82ab801be0ab6006f82af801be0ac6006f8300801be04ee006f82b7801be066a006f819b801be0aea006f80b4801be0d8a006f8366801be0b02006f835f819d200af000b002bc15b400af0571002bc028400af048d002bc124c00af0573002bc143c00af00ab002bc1b3c00af0a69002bc296c00af0271002bc2c0c00af0049002bc15ac00af0339002bc15dc1489004980cc801260ae6004982b8801260ade004982b68012602d2004980a3801260a960049802481a9a00a3019f0028c0684066d004780058011e0d9e004785348011e0002004785818011e149e004780228011e15f2004784ff8011e0ada004782b88011e0142004782468011e0ae6004782878011e09260047844e8011e01560047800b8011e016e004780c28011e0332004781768011e05e2004781718011e0f9a004780b48011e115600478313824f2008b00870022c02240609001780058005e0d9e001780008005e1606001785278005e113a001784a78005e04ee001782b68005e0ae2001780508005e091a001782b98005e0a1e001782498005e01560017805a8005e03320017800b80116095e004582ba80116006200458339801160aca004582b0801160aba004582ac801160b420045823f8011610660045847280cda006305710018c15b4006306d70018c22f4006305810018c15ac0063016903134005e0016001782b68005e0ae2001780508005e091a001782498005e0ae6001782878005e0156001780cc8005e030a0017805b8005e0d9e001780008005e1606001785278005e113a001784a78005e0aa6001782ab8005e0ab6001782af8005e0ac60017800b800c60ce6003182b2800c60b0e003182b0800c60aba003182ac800c60b420031823f800c6147e0031809c800c60d46003182b5800c6103e00318524800c6012e0031832082112002f06d7000bc005c006303350018c15d40b01) (ReplayFast.packedGroup 3 0x89f0023c1d4c008f028f0023c0a44008f028502a4400160ada000582b88001601420005844e800160ade000580028011e0d8a093c800ec15b4003b0571000ec0284003b048d000ec124c003b0573000ec143c003b00ab000ec0584003b00b9000ec02d4003b089d000ec253c003b0553000ec155c003b055b000ec157c003b0563000ec1804003b0277000ec15ac003b0317000ec0cdc003b0339000ec295c003b0577000ec016c003b06c7000ec2084003b0309000ec19d4003b04ed000ec018c003b0273007b400360002000d852d8003604e2000d8005800360d9e000d8581800360ada000d8246800360ae2000d8249800360556000d813180036054e000d844e800360ae6000d82b78003614d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x582af800160ac6000580068001614b6000581388001605260005813b800160556000583e6800160c4e0005806380016009a00058002801ae008e006b84c1801ae028e006b82a5801ae0c1a006b83c1801ae0522006b82ba801ae054a006b8312801ae1626006b8339801ae1316006b80998161a008f02ab0023c04b4008f013f0023c2234008f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5805080016091a00058249800160ae600058287800160156000580cc80016030a000580b08001601720005805a80016113a000584a7800160aa6000582ab800160ab6) (ReplayFast.packedGroup 0 0x582b8800160016000583678001600020005858180016003a000580b4800160ada))))))
def a20 : List (Nat × Nat) := [(2,0x1c407c83c81e00ae04c024410007d03880c0052018), (6,0xe203e41e409d04881f4052018), (11,0x3880f907903c01980af04c024410007d01800a403e018), (24,0xeac7030e205f81fc0f004001f40ce03e), (34,0x3c015809802080c4052018), (35,0xbf05f02e00fe07803841800a004001fc0fa0710358104076030), (36,0x1c40a083f815c08003f81f40e203e01800bc04201f), (40,0x3f81e009804081f4082018), (43,0x3880f9079038415c09d04882000fa07101800bc03e018), (46,0x1550388141036013409203c01c00c005a029), (55,0x7101fc0f207802600fa07002080bc052018), (70,0x3880f907903c41c20ad0500274124091), (71,0xe203f81e40ae056026010007d02080b8052018), (74,0x1c40a083f81900ac04c02000fc07d01c00c0052018), (84,0x3ab1c0c2820fe04001fc0fa05e027813407c03b), (86,0x75635887101f20f207882bc13a09104001fc0fa0660278134092029), (87,0xdb46af0e203e41e40f107082bc13a09103e81ac09e04d02480c005a024), (88,0x3880f907903c415e09d04881f40ca04d02480c005a029)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50037c05a400df00170037c0a7c00df0a190037c023c00df005b0037c1b1400df06c10037c2a1c00df06bf00144005e0ae2001780b48005e044a0017812b8005e14b6001781388005e0016001783678005e0ada001780508005e09260017844f8005e0c1a001781488005e0aea001783218005e0e0e001781478005e0a86001783bf8005e051a0017826382722000b000b0002c15b4000b05710002c0284000b048d0002c124c000b05730002c143c000b00ab0002c0614000b00b90002c02dc000b00b50002c0aac000b000d0002c1b3c000b00010002c2c0c000b00030002c28f4000b02a10002c296c000b001d0002c09c4000b02930002c098c000b056f0002c13a4000b02a70002c2274000b03170002c0b84000b009b0002c016c000b0a870002c0134000b09e70002c0c24000b02f10002c040c000b01790002c23d4000b032d0002c0c9c000b08250002c239c000b00970002c12240efd000380058000e00020003852d8000e001a0003800e8000e0aa6000382ab8000e0ab6000382af8000e0ac6000383008000e121a000383678000e16060003800180016033e000580d0801020007000b0001c000400070a5b0001c00340007001d0001c1b3c00070b030001c001400070a650001c005c00070a4f0001c000c00df00870037c022400d5000383678000e149e000382a98000e0aae000382ad8000e0abe000382b18000e0c02000384868000e04ee000382b68000e0ae2000380508000e091a000382b98000e0a1e000382498000e113a000380558000e016e000380c28000e033200038001801be0082006f8035801be08fe006f8359801be1156006f8472801ba00d7035b0035c01340735004182b580106088a05828001c15b4000705710001c02840007048d0001c124c000705730001c143c000700ab0001c0664000701850001c0584000700bb0001c02dc000700b50001c1b3c00070a4f0001c154c000705570001c156c0007055f0001c158c000706010001c09c4000702930001c0aac000702630001c18e40007006b0001c05a4000707cd0001c011c000706270001c19d4000700450001c1594000705610001c1574000705590001c16840007047f0001c04d4000706570001c27a4000707cf0001c2534000707610001c1aa4000702790001c0a3c000708b50001c1714000705750001c0104000702a30001c003c000707910001c000c00ef099f003bc204c00ef07db003bc211400ef09fb04c7401ae0ada006b82b8801ae0142006b8246801ae0926006b82b9801ae0a1e006b8055801ae04ee006b8367801ae0ad6006b852a801ae14be006b802680d7a002f000b000bc1b3c002f0005000bc2994002f000d000bc0004002f0a5b000bc005c00d700830035c022400d9001780058005e0d9e001780028005e14ca001780008005e14b6001780068005e003a001782a98005e0aae001782ad8005e0abe001782b18005e0c02001785818005e04ee001782b68005e0ae2001780508005e091a001782b98005e0a1e001782498005e113a001782b78005e01560017805a8005e030a001780cc8005e002e006b80b4801ae00d600778036801de00b600778362801de0d7e00778360801be00c2006f833a801be009a006f82c0801be078605748036c0e9400db004d01b3401ae0ae2006b800b801ae02d2006b8005801ae0ada006b8050801ae091a006b8249801ae0ae6006b8287801ae0156006b80cc801ae030a006b80b0801ae0176006b805c801ae016a006b8002801ae0002006b852d801ae001a006b800e801ae0aa6006b82ab801ae0ab6006b82af801ae0ac6006b8138801ae0d9e006b8581801ae04ee006b8155801ae0ade006b83e6801ae008e006b8313801ae008a006b82b2801ae0ac2006b82ae801ae1372006b82d1801ae133e006b80a3801ae0a96006b8024801ae0c1a006b83c1801ae0522006b806c801ae0aea006b8152801ae1056006b8312801ae108a006b8452801ae13f6006b83d0801ae131a006b82448239a008b06730022c2afc0c49001780058005e0ada001782b88005e0142001782468005e0926001782b98005e0a1e001780558005e02c20017805c8005e016a001782b78005e00020017852d8005e04e2001780028005e045e001784d38005e001a0017800e8005e0aa6001782ab8005e0ab6001782af8005e0ac6001783008005e121a001783678005e1606001781498005e04c60017844e8005e0ad60017804d8005e002e0045845e801160aca0045802d80116117e004582b0801160b06004582bb801160aba00458521801160d8e00458410801160cea004582ac801160b4200458276801160cd20a70800ec1b3c003b089d000ec0264003b004d04754005e0d9e001785398005e009a036a8002c002c000b06cf0002c0004000b0b030002c09dc000b056d0002c15c4000b00a10002c1234000b05730002c143c000b04930002c2274000b094f0002c154c000b05570002c156c000b055f0002c158c000b06010002c0014002f0a4f000bc0114002f00ab000bc02dc002f0185000bc0664002f001d000bc005c00d703350035c0c1400d705750035c11fc00d706b30035c22ac00d705810035c23940ce9001782b88005e04ee001780058005e0d9e001780008005e1606001780028005e149e001780228005e0ada001780508005e091a001782498005e0ae6001782878005e01560017800e8005e02d2001780cc8005e030a001780b08005e017a0017805b8005e016a0017844e8005e129e001782a98005e0aae001782ad8005e0abe001782b18005e0c020017852d8005e04e2001781498005e04c6001783e68005e008e001783138005e0cea001780148005e13d20017823f8005e026a0017832b8005e0d76001783e78005e129a001783b08005e04f2001782e18005e0b8a001780208005e001e001783c88005e10320017800b801ae08ae006b814181dd2003b0337000ec295c061100058005800160d9e000580008001616060005800e8001601120004800ec01bc0625) (ReplayFast.packedGroup 3 0x6f8383801be051607ec802fc159400bf0673002fc227400bf0001002fc095c00bf0225002fc286400bf029f002fc05e400bf0571002fc05a400bf000b002fc1b3c00bf0b03002fc15b400bf00a1002fc0aac00bf082b002fc277400bf0957002fc0a8c00bf04c5002fc01e400bf08ef002fc017c00df01210037c03140ff10017805d8005e030a001780cc8005a000b02ab0002c0034000b000b0002c1b3c000b00010002c2c0c000b00030002c28f4000b02250002c095c000b02a10002c09dc000b056d0002c15c4000b00a10002c1234000b05730002c143c000b04930002c098c000b02a70002c2274000b056f0002c02ac000b00b50002c02dc000b00b90002c02ec000b01850002c0664000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x580028017e0106005f816b8017e0b46005f818a8017e062e005f80478017e009a005f82ae8017e0aea005f80b48017e13be005f80bc8017e1432005f81728017e0ac2005f82b48017e11da005f81878017e053e005f847a8017e0aca005f80818017e0616005f802f801be033a006f8503801be12ae006f811b801be098e006f823b801be017e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x585818001600060005851e800160cca000581128001604ae0005852d80016003a000582a98001604e2000582b6800160ae200058050800160ade0005827480016113a) (ReplayFast.packedGroup 0 0x1605560005800680016001600058367800160002))))))
def a21 : List (Nat × Nat) := [(1,0xe203e41e40f004881f4052018), (2,0x1c407c83c815c09104001f4052018), (11,0x1c40a083e41e40f1070826012208003f81f40dc018), (14,0x5d00e203e41e409c0488104042018), (32,0xe7e0fe07903c00fc070), (34,0x35881a80cc064), (53,0x7802b013c09c0380104058021), (54,0x7802b813c09c038010405c021)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd81b580036070e000d81a5800360aa6000d84dc800361036000d8363800360b32000d82ab800361042000d82d0800361196000d82ad8003609da000d82af800360ac6000d8479800360022000d8139803da000b05590002c15ac000b01610002c02e4000b00b50002c09dc000b02630002c15cc000b056d0002c27fc000b04ef0002c29d4000b0a8d0002c0f14000b03a90002c154c000b09b90002c1684000b06c70002c155c000b08210002c06c4000b055b0002c29c4000b055f0002c23cc0ac5000380058000e0d9e000380008000e16060003852d8000e05260003813b8000e0ada000382b88000e0142000382498000e05560003844e8000e0ae6000382b78000e001a000380018001605420005812b80016147a0005800280136033e004d80538013605c2004d8026801de05e200778526801de04160077850a801de16220077818b801de065a0077802d801de00ee007f8184801fe14a2007f803f8230a00ef056d003bc002c00ef06cf003bc000400ef0b03003bc001400ef019f003bc0aac00ef000d003bc000c00ef0a3d003bc0a8400ef0a5b003bc0b8400ef004d003bc293400ef0317003bc016c00ef0573003bc095c00ef0293003bc0bc400ef0a15003bc15bc00ef020b003bc2c4400ef032d003bc0cac00ef09cb003bc0a3c00ef0271003bc13a400ef08f5003bc0c9c00ef056b003bc029c00ef0225003bc007400ef0553003bc155c00ef055b003bc157c00ef0563003bc15c400ef00a1003bc123400ef089d003bc07c400ef0a19003bc0a7c00ef0071003bc01f400ef005f003bc01dc010708f30041c05ec010704830473401f60ada007d802d801f60ae2007d8050801f6091a007d82b9801f6012e007d80b5801f60a3a007d8479801f600fa008382418239a00ef0493003bc017c00ef006f0479401c6053e007182b6801c600b600718581801c60ade00718274801c60ae60071814b801c6024200718062801c60e7e007180f2801c60d4200718282801c609c600718139801c60cf200718473801c603b200718403801c60a8600718152821f200df04c50037c04dc0ef9005f80388017e025e005f80678017e1002051c8009c016c002700b50009c02e4002708e70009c1e74002707770009c12040027001303264001605560005800680016001600058367800160002000585818001600060005851e8001604ae0005852d80016000a005f85278017e146e005f802f801be010e006f834180b8a00bf056f002fc002c00bf06cf002fc000400bf0b03002fc000c00bf0257002fc003400bf02ab002fc28f400bf0005002fc28dc00bf0a5b002fc09c400bf0ae3002fc287c00bf01ed002fc293c00bf0225002fc09dc00bf056d002fc15c400bf00a1002fc123400bf0573002fc143c00bf0493002fc227400bf00ab002fc025400bf0185002fc066400bf0017002fc05a400bf029f002fc19f400bf05e3002fc0a6400bf08bb002fc0a7400bf01e9002fc1aa400bf000f002fc12240d95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbb0006c02dc001b00010006c296c001b00030006c013c001b02710006c1b3c001b0b030006c09dc001b02ab0006c098c001b09ff0006c29d4001b05530006c155c001b055b0006c157c001b05630006c1804001b00110006c1f34001b00470006c189c001b00450006c1594001b05610006c1574001b05590006c26e4001b05a30006c267c001b081b0006c0034009b0b0502d0400460ae2001180b4800460ada0011805080046091a00118249800460ae600118287800460156001180cc80046030a0011805a8004604ee001182b780046074a001181e18004600b600118362800460d82001182ba800460d7e001182c0819d2001b05530006c155c001b055b0006c157c001b05630006c15cc001b04ef0006c15c4001b01690006c15b4001b00a10006c1234001b04930006c143c001b00ab0006c0664001b01850006c0584001b00b90006c1f34001b00470006c189c001b00450006c1594001b09b30006c161c001b05610006c04cc001b09fb0006c1574001b094d0006c2924001b09b90006c168c001b05750006c2114001b014704df400160016000582b6800160ae20005805080016091a00058249800160ae600058287800160156000580b08001601720005805b80016016a000580008001614b60005800180016009e000580298001604d200058367800161606000581498001604ee0005844e800160ad60005804d800160aca000582b0800160aba000582ac800160aaa000580028003611d6) (ReplayFast.packedGroup 0 0x1b00ab0006c0664001b01850006c0584001b))))
def a22 : List (Nat × Nat) := [(1,0x7101f20f204881f4052018), (2,0x7101f20f207802b812208003f01f4060029), (6,0xe203e41e40f006002b813a09104001fc0fa07a02080f807803b01c00dc060029), (9,0x155028206e027812407c03801b80c005e029), (47,0x1f40f406e035813c09a03e01d80c005e026), (55,0x5f00fa07a032817009a03c), (56,0x7101f20f207883bc1c20ce05802b815a09f049019c09e04901c00c005e029), (62,0x3b51abc38807d03d81b80cc04902080c005e029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1443 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1443 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1443 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1443 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1443 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1443 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1443 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1443 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1443 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1443 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1443 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1443 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1443 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1443 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1443 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1443 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1443 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1443 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1443 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1443 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1443 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1443 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1443 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1443 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1443 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1443 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1443 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1443 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1443 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1443 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1443 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1443 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1443 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1443 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1443 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1443 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1443 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1443 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1443 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1443 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1443 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1443 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1443 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1443 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1443 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1443 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1443 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1443 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1443 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1443 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1443 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1443 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1443 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1443 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1443 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1443 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1443 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1443 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1443 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1443 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1443 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1443 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1443 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1443 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1443 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1443 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1443 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1443 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1443 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1443 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1443 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1443 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1443 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1443 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1443 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1443 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1443 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1443 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1443 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1443 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1443 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1443 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1443 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1443 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1443 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1443 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1443 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1443 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1443 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1443 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1443 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1443 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1443 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1443 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1443 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1443 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1443 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1443 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1443 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1443 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1443 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1443 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1443 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1443 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1443 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1443 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1443 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1443 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1443 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1443 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1443 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1443 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1443 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1443 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1443 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1443 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1443 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1443 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1443 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1443 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1443 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1443 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1443 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1443 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1443 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1443 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1443 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1443 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1443 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1443 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1443 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1443 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 37, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1443 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8485) : outRef i%2≠0 → outRef i/2<1443 ∧ newAt (outRef i/2)=i := by
  by_cases he0_66 : i<4224
  · by_cases he0_33 : i<2112
    · by_cases he0_16 : i<1024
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
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
      · by_cases he16_24 : i<1536
        · by_cases he16_20 : i<1280
          · by_cases he16_18 : i<1152
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_28 : i<1792
          · by_cases he24_26 : i<1664
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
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
    · by_cases he33_49 : i<3136
      · by_cases he33_41 : i<2624
        · by_cases he33_37 : i<2368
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
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
        · by_cases he41_45 : i<2880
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
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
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
      · by_cases he49_57 : i<3648
        · by_cases he49_53 : i<3392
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
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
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
  · by_cases he66_99 : i<6336
    · by_cases he66_82 : i<5248
      · by_cases he66_74 : i<4736
        · by_cases he66_70 : i<4480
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
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
      · by_cases he82_90 : i<5760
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
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
        · by_cases he90_94 : i<6016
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
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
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
    · by_cases he99_116 : i<7424
      · by_cases he99_107 : i<6848
        · by_cases he99_103 : i<6592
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
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
          · by_cases he103_105 : i<6720
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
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
      · by_cases he116_124 : i<7936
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
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8485 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8485 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8485 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8485 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8485 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8485 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8485 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8485 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8485 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8485 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8485 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8485 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8485 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8485 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8485 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8485 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8485 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8485 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8485 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8485 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8485 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8485 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 35, newAt (1408+i.val)<8485 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1443) : newAt i<8485 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
