import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x28a44fc218085f1334b41141487121c0a09282084b7e85f8b7dc0b400dfdf8a7dbc90209988fe09908fb098df6e22506f91c1c14f1bec14d1bdc14c0e1813c04ec24e092c3770dc437004dc1360c082f903100c103002e60b940bd08f823d08e01fd07e81ee079c1e602d40b104c012b else (if page < 2 then 0x440dfb37e99f9038d890f3970908473490c7f35fb27e3c6c71c54d2c1c3071240f054f38285383c4054037d8df53f2c5433808e013c00eff37b1fde7f31fb17e91f8e7dccfca0e34e527f2dfb07e8df8d7dc82fe3950276393c274392dfaf7e89f8c7dc4159347c157347051b22484dd else 0x4fec3a052603074d683050c2027f4fc53f08021fd07e49f77082c20a4d442094d382084d2015e4de537803ad35903a13524d400e64d2d34a7ff9fec7f3dfb47e9df917dd8b852e190042e60b882f9cbd540c4bd14988bdd40dd14b4410b4f3f58b5b3f88b4c4450b513f611d82d54fde)) else (if page < 5 then (if page < 4 then 0x52dcff552cd4b53c94f2f5144f28574cf243cb544f5800e1d386ce2038893e1802dfd27ee1faa7e51f7a55acb632dcd4a8529154b5298a442930a432914a4a552144522b08aa22c48ab22cd3d9158455a15653d551053cc157c55e52645584f453d0156d43e50f53cb0e8c3a252ac39a else 0x6419902640577762e58ad62a18a65c4170f5c3982f60b182b60a97f15fad7045c0d76e5dad76a81113024c2530a56cd30f816e051803e0057ff5ff37fa5fd67ef1fae7e6205a8039f7d47b11f847dd1fb554111d448a04e8031ff07f99fd37ee5fab7e55f7b57c4feb52d14b63fa8ff9) else (if page < 6 then 0x437512b449512a67399d973e59d86721ca46771d1e6725ca9675dca17361c837341856735d8546145cce717180471edc59721579b71f57995e61c786641b8b667d9886ef19a86c6d98c666db026d89b8c6d6984c6d858486119b5861157f65fe5ad36a95aa46b757895e1dad05e19915 else 0x67a5e7e63ed47e51fd48453094c1533d4c953314cb79c54ce53358c96321e2f631de2d78b1e2b78a985c6161e6060318097885e277891be74b913304cd13384cb53394cb93334cddbce6f1dbd175b1bcc7481bd574a1bc975b5bcd76b9bd07495d6b6d491be46e91fd6d95ac643b90e3))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x784defe7c05f2d785df027ceddbe7721d997b6dd7175ddd7a7545eb27549d3074bdea97a95d347421d0d7a3dd077431d0f7439f1972fdcc5799dcc2798df067311c077ab1c087baded46f75be26f71ea06e95b9f7a2ded76d0db4a797db476d259ee67a19eb7a159ed67b1e996799e56 else 0x124048611f446a115844710dc426104c4000fa43d00ee12ff441de1d4d156c65ae56a85a3968a59b9669597d64f587d61258195f957695b955d555f554554054654e851494034f9938b49c1239456905a3ff8f303988e2734ccced2ffcb7524548ba1c6c6aa15903a40c2c2110591e10) else (if page < 10 then 0x27c49ed275c9dd27489bb26689a0264498225c4974258c94a253893a24f092e245c83420c0819208081420147fc1fb87d51f707cb1ef07a81e4c7961e1476f1d5c75e1d0168f18f162f18c4634187861a4b012bb183d29a17f4fb117c45e31794c9e2b309ea16d85a61f644af12b049c else 0x3d4cf413bb4eea3b68ed03b08ebc3a80ea43a5ce8939c0e76375cdd43710dc936fcdb136ccdaa3678d8d3648d8435d0d633514d4b3250c973218c8131f0c6d31c0c5b313cc3f3104c32309cb242c7cb0f2c18b012bc0aec2bacae82b54ac72b38abe2ac0a9c2a7ca8e2a18a8529e0a7b)) else (if page < 13 then (if page < 12 then 0x34469509a023f08d812c03160a882960a0825d69358b963758cd5a1566d583562147851d5468518943950d54274e7d39b4ae52c24afd2ad4a912ab4a6128b4a0528649e11ad46a519c464d18745f90d243390c142d90a9428107c3ee0fa73ed0f9e3e90f993e14f883df0f6e3d70f63 else 0x5ccdc5d5cc9c5b5c75aa8612983b60e183260a579e5e3578b5dc97705cd171f5c5970a5c157735448e5f57fd3895750cea4d855d157495ce544550e543d23128f4f1b28e4f1747308a5384c8a238450fe33b069f1a90ce8455c6a3339914841a1066338c0e1337c0e0337469d0348697) else (if page < 14 then 0x2e0cb7f79556e7705d6ec3f1d6d01ae4bbe683ccfd2ee924c494501d4049ac15b313cf7cddd5d7cc9f317cc1c8e7081c467c89f147c45f0b7c21a916a31ee86a2ded06a29ec45be5b9a7401b937765b9973fddab6e55cfc76a9b3c72ddd9875a5a9e71a1ab16ad5c646ad1c637655c61 else 0x594565277e148d76a11c475950f55add6a5827a09d825a09582520928246090823e08e823608c822a089821e084820608081f2068819e05f00ed0d04f1dbd360611bc7629c9b75cd8a76bf1bed524051043898f35d899d577a5dd86fa419c0705e7868808e04af18f47a59a83376cb8f)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x2e50b384300e887638f1f609181a15e8015004c0a419e067719d467d19d94d753593ed4dd537448a5228418d06240b102b54c8cd857b956943c8fc03bd8de02f24bc82f1d2fb4704a543088c211a4469059955af53d149220f41850db95c757715e3572d43a0e9859557f55fe01353c8 else (if page < 17 then 0x7ccd4c543bd35c3c7506e4004ef071f15780d3c350405121903555c638a4c0461948e449506d83c0cf020d0d87e72e83120a4035a1488f2a826006c06112d112d44b1231831819b02af0361aa0232575061780515b7806a2f15c1e5ba17dc6eddaa7386503e7799c5a5bd90e56c1cb74 else 0x66997576ed5c9375d4849404daa16c2123a01693d2572006401a484035254b13bd4b64014032f78383896791e08583d2347249af16235b796cfcfec499033a781de020d4dd1874647e14548fd006914a252b16e948d5cef5bc0ff346bd3e52da48ae73a5c963940df43a1d0bf7254fee)) else (if page < 20 then (if page < 19 then 0x5a5944c7ae209a5f6dab65d3974f2cf09fa27f483f29587420b317f05cdd756435171a63e1de263c9b6b46a8bec2f98bc65a91d9300dc4be20f16d26185b0f5a8151a73c1f34286147a62054816045c6d0b350395fa0dd85755641544dc4b4b7dce84ae0b972d1cb317a55b3a40080fe else 0x7ba83a54015742060432901894a906ad1105a6c6686928b2b5ac084f691168d0524e32060d9c46758dff3311a8f4758257141112f5de805b3fc044856a80682e34b8e400dc182e05dcd4928cbf288c346090c327757d2072ca9a10063d84b0d396ca5bad9ca06983112385d115b159e0) else (if page < 21 then 0x7455d1a77497cb5f457cf715d8266239cca72419476275d94763dd8b7635ef37759dd36be17b70701b755e9d8f063c5c6e74fdbb26ed9bf15f657c15ead7a6618d7a96fcdd407505d8c5eed93f779d8e763818e163b17645f25c4a725d8936241c5273c5ea47785d74770981f7835892 else 0x406065c28d0272096d76506481ce073d3a34955223486c3512ef54d12efcbbb06e4cae0b2c1bb06dc2cf493524e0ca83350d3501c5349024407d0200c8834b0d601820a3419419241914a442a019842a905d59df5c5de0574a99a2771dd847411dc36a65ba77aa819b64d587c61dddfb))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x3c197c27649bf405117976d4d840744d6a203650496bddac75ec59da4b2db915e498f743a183e6dc419e674dca37679db776e9cb97829d2b65c97c071d575d732d8205d7d6f86065b566b357586b8c172660cb8c35e0b7d38596f72cd98cf70688455d48a22222c65d40584fe191978f else 0x7ae4f4350f0ef8378949454295464bf51c343d0fc235341ac0984b3e53c151b53dc6bc7144fe6239c15d0c65d1b61e97185d1817f41cc6b132e5d012df0f046181ce633d0cf506802b419812c65ad01bd4b1d81403388364ca8cab0a2c8ec38e86e1029c8ea23ac22b047186a65f8b57) else (if page < 25 then 0x6a689ee20c4255051c0c859820a23021c22490dcc62e1d74549205326e50cb50c4c52e43aded25ba95bb14585331a78b3a56f14ef5ca4b2c528db890b6431a6c911dc00042c364dd2ca4b352d42da06ae21b06bf1aec667761c3366a701c71b117a86615d8821b90255d1d5db53c949d else 0x48f44d71409c507599ca04ae84f7075c5306a4cd504e6139920ed4ae6e0d6e06c759f72d64b0c2e28e646e0885862185a758ca09f7985a080b4d1086e197c4046099e07640650a6c2a66828dd5570cf4f01c437b27d0cb414bc4bd53e97265ce94b20d7c063680450d0c502936d2d827)) else (if page < 28 then (if page < 27 then 0x657d8ce659596463f58d11abc45c231c088683595a666910f66919b766e426d085d5a30214baa61b0c0c65a8e66670d96166e195802288166354d2e34b59814b481d2043978212d8e5d12f1b1012ed61b13fcc023000916064cafe1594518491c4db1c7894b4778dab3615d90497507d else 0x37f8b352149bb85a9cbf32f30bd02f7d98d61a50224c44bcf412199d6671e9f33fd9561d600fd405c35566d99b5626019637c409b6340d47688c2d02944bfe294196637dc1da826d897193579533083d26894216100453b653d950195064f20d4867097015465a008e065dc4e657195e) else (if page < 29 then 0x21d4a0b55848741ce834438c486921f40891bcc8553fd06f51ac025a1bd064466599e14464a7c1c008d721cc85e2f04dfa37e4a0e28349fe21448661b3cdf3097c865444532665adce7664d98939e87ac3c4ce782b3d960654c25e65388e359083d54799959689004c036cef165b0853 else 0x82a564e21a084c043c87e67bce562850b483400864492c879381486221506ce2208aca2854872)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x83019923851091408d16901d57481f1ce29132526b380031c061cb976ce4897440d26a733d5e71a8d5e90f614d935b0e170b41d186f281b34c90451102d7f26d186833be5d4201947ae155c4092221cb7222d2d366d94b9729452124e124714d80003c6c52f408135667ec0c9023830c else (if page < 2 then 0x83003196f6d2742e401a76a94d661f0c49352edd9b27fc523146db4462e452614c9b438300bb649f516513594dc0270dc0147452714e56fd147149115b9c2701c87c205f901e01d143f15f970514410224cfd2696b447e82ce45111029746384d2768301bd461c971483020c083003c3 else 0x83020c083020c083020c011887e783020c083020c049fc78a83020c083020c083020c083020c083020c083007ea83020c08300b8d139004083020c083020c083018f383020c01fa60c083020c07d24bdd268a0c049252732e760c05799bd54d2e0c08301e6556604fa83010fb0c74fd6)) else (if page < 5 then (if page < 4 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0830035883020c026120c03fd60c083020c083020c0830018835c4ff483020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0) else (if page < 6 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c029860c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0) else (if page < 10 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0)) else (if page < 13 then (if page < 12 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0) else (if page < 14 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else (if page < 17 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0)) else (if page < 20 then (if page < 19 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0) else (if page < 21 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0) else (if page < 25 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0)) else (if page < 28 then (if page < 27 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0) else (if page < 29 then 0x83020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0 else 0x20c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c083020c0)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x30810404201d8202100e80470808403a0198202100e8066100e80640238408202100fc1010807c0238404201f00cc1010807c0338404201f00ec1010807c03b0807c03a0198f84763e1198f8446080fc04201ffc03e017007c742331d088db01d807c037d807c03600bb603b00e806fb00e806c017d807c03a01bf807403600b8c844708164042019b202100c805eb80dc03e017dc03e017003d701b806402fb806402e007dc03e01900bfc032017003cf017807c01f3c03e00f003de01f007801e780bc01e00bbc03e00f005cf017804401f3c03e011007de01f008803e7804401e007bc02200f003ed02680b401b3405a01d006cd016803400b3403a00d002da01d00680166807402200db403a011006da01100680166807401a00bb403a00d005da011006802ec81240320099202900c8026480a4022009920190088026900c804401348064012005c804401200592029004801e48044012007,0xad60aa80a7a0a4c0a1e09f109c3099509670939090b08dd08b0089a0884086e0840081307fd07e707b9078c075e0731070406d806c2069406660638060b05dd05b005830557052904fb04ce04a004730445041703ea03bc038f03610333030502d702aa027c024f022201f401c7019a016c013e011000e200b50088005c002e0000) else (if page < 2 then (0x2080fc0760379d847e7611d9d8466740ba03d00f807803b01900aaec0f603b00ddd81ec07602bbb01d80ac0377607b01e80eeec07a03b00dcdc2533708fcdc2333603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e017b701c80dc02f0207102080c788104062011e204101880a6080c4052011e204101880b6080c405a011e203101680a6080c405a029e204101880be080c405e011e203101780a6080c405e029e203101780b6080c405e02dc405e02d014cbc25b2f094cbc23f2f08ecbc2332f088c101f80c405fbc05e027007ef01880bc0572d094cb423f2d08ecb42332d088e202d0158037580ec05e02bec05e02b005eb01d80b4057d80b405600bec05e02d015ca423f2908eca423329088ee02f013801f380dc052027dc052027003ee02f014809f08104042011c2041010806608084032011,0x9f609c809b2099c0986092208f308c40895086608370821080b07f5079107620733070406d506a60678064a061c05ee05c0059205640536050804da04ac047e04500423040d03f703e103cb03b5039f03710343031502ff02e902d302bd02a7027a024c021f01f101c401970181016b0155013f011200e400b7008a005c002e0000) else (0x67817c09e04bcf028813c01f9e05f028813f6813408a00dda05d02681168813408a00da204d0258036d813409600bd604f026812ed813c09a04ba4850692129a4846692111d20490228026c812408a009d205902481168812408a009d205102481164811c08a009d204902381167812408e007ce04f024811eb813c092047c5026811400b8a055026811714092045002e28194092045c502a812408b34092045002e5026812408b5409a049022d0427741097d042534108fd0423b4108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004140060020008203c01c00c004182081020808704082031010e081040720318203901880870410204101fe0810407e021c102080fc0638204101f80e7f80fc076037fc07603700ffe03b01b80bff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f,0xb930b640b350b060ad80aaa0a7c0a4e0a2009f209c409ae09980982096c093e091008e208b408860858082a07fc07ce07a007710742071306e406b506870659062b061505ff05e905d305bd05a70591052d04c904650401039d036e033f031002e202b302840255022601f801cb019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x1fc0e206f027f1037819c05fc40de067027f103781ac09fc40da04d016fd03881b405bf40e206d026f1036819405bf40e206d032ed035813405bc40da06b016f103681ac09bf40e206d035f10348124053a40ca049014f10348194053c40d2067014f1034819c093610a0d842536108fd8423b6108cd842230207f030817ff817c09e01ffe06102f807ff81840be04fc205f02b813ff81840be05bc205f02d813fe817409a01dfa06102e80770817409a01dc205d02a8077081740b601dfa06102e816f081740b604dc20590248066c8154092019c205902a8066c815c092019c205902b8067081640ae049e2061028804788144092011c20510248047881840a2049e206102881370814409a049e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781368813c09a049cf037813c01f9e05f027803f3c0de05f027e7813c08e00f,0xaf50ac70a990a6b0a3d0a0f09e109b309850957092908fb08cd089f08710843081507e707b907a3078d07770761074b0735070606d806aa067c064e062005f205c405960568053a050c04de04b004820454042603f803ca039c036e0340031202e402b60288025a022c01fe01d001a201740146011800ea00bc008d005e002f0000) else (0x6782bc12208fcf04f824411f5e09f048823ebc12208f043e682b413a08dcd056824411b9a09d0488236b413a091046e6824411a085ad048823410b3a09104682173413a08d045e6824411a08bad04882341173a091046822f24152091044d48264122089c9048822410b520910448216a4132089043d4824411208799048822410f810acc081c40c20418103e81c40830207f0388106040fe071030c081fc0fa041bf85c6fe161bf8506fe13bbf84defe12fbf84b6fe129bf847efe11dbf8466fa171be8506fa111fe07b02d80eff81ec0d603bfa07b03580eff81f40f603bfe07d03d816ff81dc0ae037fe07703380dee2161b88506e212fb884b6e2129b8847ee211db88466e2111e206f03681a7f81bc09e02ffe06f033813ff81bc0d604fe206f02780bff81c40de02f,0x95b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af05800551053b050c04dd04ae047f0450043a0424040e03f803e203cc03b603a0038a0374035e03480332031c02ee02c0029202640236020801da01c401ae01980182016c01560140012a011400e600b8008a005c002e0000)) else (if page < 6 then (0x7b02e016e0b2053025806dee0b705380dedc14e09701bdf82dc14e037f105882a4123e20b10568247c41820b1056e082c415a091b105682a4123820b105682a7c41620af048f883041620afb105782a4123820b105782a6c415e0ad048d882bc15a0a9ef05f82bc157de0b1057829ef41620ad055f582ec15608beb05d82bc157760af055822ebc15a0ab045dd82bc15a0abe905882a414bd20a90538227a41620a9053f482a414e0a5e705b82bc14f6e0af053821f9c16e0a9053db82a414e087af054829c10f6e0af054829f84142099048f0830414209de105082741234209d04c8247841820a104ff0828413e091c1050827c1334209f04c82468413e09d048d0827c13a099df05f827c137c20dd0508276f414209d04ded82ec13608bdb05d827c1377609f04d822eec13a09b045dd827c13a09b9f04e826c117b209904a822764132097044ec8284132097d904c825c12b4209904b82575c16e09f04bdb827c12e087b704c825c10f6e09f04c825e7c132097043e782bc13e08f,0xbe70b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1a20cf0668247841a20cf066f703781a00cf065031811dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e02777833c11e04fdf067823c09fde0df067813fbc19e0c7027f7833c19604fdf067832c09fde0df067832fbc1a20cf027ef834419e04fed066831411bba0cd0628237b41ba0cd062e8833418a08ded068833418bba0d10668317b419a0cb062ee83341960c5eb067832c1179e0cd065822fe41d20d9064f4832418a089c90638314113d20c90638317941aa0c9062f283341920c580030417c0bc05c02c0141820be05e02e01600a00204041820a1020c041820b1020c041820bd020e082f414204180830417e041c105f8284083820bf05881070417e0bd020ff82fc16e09fbf05b82bc13ffe0bf05d827ffc17e0bb05bdf82ec16e09fbf05d82dc15ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827ffc1820bf05de082fc17609fc105f82ec15f820bf05d82dfe817c0bc05d82c815409afa05f02f01760b205500ebe817c0bc05d82c813403abb055826c0777e0bb055826fd817c0b805b82c814c096f605f02e016e0b205300dbd817c0b805b82c812c036,0xd990d6a0d3b0ce50c8f0c390be30bb40b850b560b270af80ac90a9a0a6b0a3c0a0d09de09af09800951092208f308c4089508660837080807d907aa077b074c06f5069f066f063f060f05e005b005810552052304f404c5049604670438040903da03ab037c034d031e02ef02c002910262020c01b601600131010200ac00560000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x4041f20f1060c041f20f1070c041fa0f9070c041fa0f9078c041fe0f9060c041fe0f9070c041fe0fd07cfe83ec1b60bbfd07d83ac177f20e906c82e6020f90748367e41ee0d705bfc83dc1ce0b7ff07c83dc16fe20ed07482c7c41da0e9068f883bc1d20b1ff077833c15fe20ef06782bffc1e20ef067f883bc1ce0cff107783ac15ffa0ed06682b7f41da0e5056fe83b41ca0cdf1076833415be20ed07282b7f41da0eb056f883b41d60ad8083e41e20e9f90748324153f20f107482a7e41e20e9064fc83a41ca0a9f90748394193f20f10748397e41d20e7054f083741b20a1e106e83641a3c20df06c8286020e106f8377841be0dd06cff837c19e09fff070837c13fc20df067827ffc1c20df067fe83841ba09de106e833413bfa0e106e8336020f90708367e41b20c904cfc83841b2099f90708364193f20d906a8267e41b20d704cf883841a2091f10688324123e20d10668247c41c20d1066f8834419e091e1068833c123e20e1068833f4419e0c9048f0834419e0c9,0xbcb0b9b0b6b0b3b0b0b0adb0aab0a7b0a4c0a1d09ee09be098f09600931090208d308a408750846081707e807b9078a075b072c06fd06ce069f06700640061105e205b305840555052604f704c80499046a043a040b03dc03ad037e034f032002f102c2029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf307002400c0010f3067024009c010f30660240098010ce064024009c0480087982e812003a0087982b812002e0087982b012002c0087982a0120028008798240046010f304f024003c010f304e0240038010f304c0240030010f3048004c0219e0c5060813c08a041cf05d82dc09e03b01bf14189c5022404103fe07ffd03efd81efe40f3ee077f503af981cfc40e3de06fed036f581afa40d3ca065e1030ef817f740bbb605bd902cea8157440a39a04dcb025e481271c08f7e03fbd01edc80e6c40635e02fad016d580aea40534e027a5012d080867c03f3601b9900ccb805e5402b220118f007c68036240130e0078083e41c20c1,0x7b40778073c070006b7067b063f060305c70598055c052004e404b5046c0423040d03f703e103cc03b703a2038d03780363034e03390324030f02fa02e502d002bb02a60291027c02670252023d0228021301fe01e901d401bf01aa01950180016b01560141012c0117010200ed00d800c300ae00990084006f005a004500300000)) else (if page < 10 then (0x1fc0f304e01f8039f80f304e01f0039f80f004e01f00e001cf307802700e001cf307002700c001cf3066027009801cfc06002700f804000e79830013804000e7982e813803a00e7982d813803600e7f02b813807e0170073cc15c09c0170073cc15809c0160073f815009c03f00a0039e60a804e00a0039fc09c03f008c039e609c0118073cc13c09c00f00727813802300f0073f81e609803f0063f01e609803e0063f01e009803e01c0031e60f004c01c0031e60e004c0180031e60ce04c0138031e60cc04c0130031fc0c804c01f8090018fc06002600f804000c79830013004000c7982e813003a00c7982d813003600c7982b813002e00c7f02b013007e0160063cc1580980160063cc1500980140063cc13002300c7f027813007e00f0063cc13c09800f0063cc13809800e0063f81f809303f01f3f01e607c009fe03c012607c0387e03c00f8070009f983c00e0013f30660130027e00cc0380130027fc0c004981f8081f80c004981f0081e60c0020004f801800930300103cc16c036009fe02b812607c0177982b805c013fe05601f8058013f305600b0027f809303e008f0013c093020007bf013809303e0073cc13801c009f98260030013c004c024c080018fe07982400fc010fc07982400f8010f307802400e0010,0xed90e9d0e610e180ddc0da00d640d1b0cdf0ca30c670c1e0be20ba60b5d0b210ae50ab60a7a0a3e0a0209c6097d0941090508c9088d084407fb07bf07830747070b06c20686064a061b05d20596055a051e04ef04b304770448041903dd03a10365033602fa02cb028f0260022401f501c6018a014e011f00f000b40078003c0000) else (0x3cc1740ae01d00bbcc16c0ae01b00bbf81e60ac03f00b3f01e60ac03e00b3cc1e00ac03800b3cc1c00ac03000b3f819c0ac03f0138059e60cc0560130059f80c005601f008002cf306002b008002cf305d02b007402cf305b02b006c02cfe05702b00fc02e0167982b815802e0167f03cc15007e0147e03cc15007c0147e03c015007c03800a3cc1e00a803800a3cc1c00a803000a3f819c0a803f0138051e60ce0540138051e60cc0540130051fc0c805401f8090028fc06002a00f80400147983001500400147982e815003a0147982d81500360147982b815002e0147f02b015007e01600a3cc1580a801600a3f01e007c038008fcc1e0070011ff03380fc04e011f98330098023f006601c0098023fc06001f0080023f30600100047e60b601b008fcc15c02e011ff02b00fc02c011f982b0058023f305400a00475c0a801700a0047fc0f304f01f803df80f304f01f003de60f004f01c003de009e03981c003de60e004f018003dfc0ce04f01f809c01ef006702780e004e00f70033813c060027007bcc19809e026007b8019009e030012003df80c004f01f008001ef3060027808001ef305d027807401ef305b027806c01efe05702780fc02e00f7982b813c02e00f7982b013c02c00f7802b013c070016007b8015809e03000b003dfc0a804f01f805001ef3054027805001e,0xf820f460f0a0ece0e920e560e1a0dd10d950d4c0d100cd40c980c4f0c130bd70b9b0b520b160ada0a910a550a1909d00987094b090f08d30897084e081207d607a7076b073c070006c406950666063705fb05cc059d0561052504e904ad0471043503ec03a3035a031e02d5028c0250021401d8018f0153011700ce0085003c0000))) else (if page < 13 then (if page < 12 then (0x32015002f4032015ac03600bac01a00bf006802ee009003c50068017b51d5fa01cb78b1c0f611abff81f80f303f01f3f81f80f003f01f00e1fc0f307801f80e1f80f307801f00e1fc0f307001f80c1f80f307001f00c1f80f007001f00e0060f307803800e0060fe07983380fc04efc07983380f804ef307803380e004ef006701cc0e004efe07983300fc04cfc07983300f804cf307803300e004cfe06703200fc04e0247803381900700270123f81f80c003f01f0081fc0f306001f8081f80f306001f0081f80c003e01cc081f80f006001f00e0040f307803000e0040fc07003000f80600207e033818007c0270103f01980c003e0130081e60cc0600130081f80c806001f0090040fe07982e80fc03afc07982e80f803af307802e80e003af307002e80c003af306702e809c03af306602e809803afe07982d80fc036fc07982d80f8036f307802d80e0036f307002d80c0036f306702d809c036f306602d8098036f305d02d8074036fe07982b80fc02efe05701f80e602efc07982b80f802efc07802b80f80700177983c015c07001779838015c0600177f033815c07e02700bbcc19c0ae02700bbcc1980ae02600bbf81900ae03f012005df80c005701f008002ef306002b808002e,0xe5e0e3f0e200e000de00dc20da30d820d6a0d520d3a0d220ce60c9d0c610c250be90bad0b640b280aec0ab00a740a3809fc09c00984093b08f208a9086d083107f507ac0770072706de06950659061005d40598055c052004e404a8046c043003f403b8037c0340030402c8028c0250020701cb018f0146010a00ce0085003c0000) else (0xad0528217941520a5a90528216b41520a59904a821674132095ab04d822eac11e08b9b047822f2c11a08b8f046822f1c14e087c704b821e9c12e087c7044821e9c112087c505282171412a085c50468217141120859504482162c10fd40ca055da06b015ef03681af7819c08fd40da065d2065012e90328117a81a40cbac0cb9c0cbd40ba055ea05902adb02afd02080f6080f403b0407a02df407601df407602d8203d01dc101c8066080e4053c80dc033c80dc05304072037ea0259402be8057d012f501cf2015e404be80e79019f6037019e50168096d0128017280a404b4809400b680a404b5403a015e805400b54032015,0x79c077a07580736071406f206d006ae068c066a06480626060405e205c0059e057c055a0538051604f404d204bd049c047b045a0439041803f703d603b503a1038d036c034b0337031602f502d402b40294027302520231021101f101d001bc01a901960183016f015c014901360123010300e200c200a100810061004000210000)) else (if page < 14 then (0x140060020008203c01c00bc041c40dc06c03081780b005002080b4041c50668326bc144092048823c109e40ef072033c15e0a2cf057828812408f0425c0100071034013c092030017dd828813e09b04302123c05e01f008003e01a00b58010006102f01700a0020f206f835019e09f0494b80dc03e01800bc054026b001840bc05c02c01400417e03f81e80ec06e02f00fafc08003f81e80ec05e01f5c010007103601a00a0030b802000e206e036013c09a030de05f028013e09a04b51024811408604271409a049fd07c83d7cc167f60f3f7079fa83cfbc1ce0a7f207503981c80a2f3051f983afcc1cfd60e7f3072f58397cc127b6093f306deb824fcc1afaa093f306af203501980c80628213f417a09dfd05e82b6f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe4172099f905c82a7e41820b9f905c82dfd01780b80590290129ea0a5a504ade8256f414b72095b9052de82e79415a0a5,0xb490ae50a690a4609fd09b4096b090708be0867081007c70770071906c2066b061405b00567052b050804e604d104bc04a7049204700434041f040a03f503e003cb03b603a1038c03770362034d0338032302da02b80296027402520230020e01ec01ca01a8018601640142012000fe00b500a0008b00760061004c003700220000) else (0xed474107901cbab83c80e5c506703038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9c50ddbc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba36a0b03698aff3089372688bf17886f17086b0d07f3a80ca74e193df42d3aa80860420018009fc0f305f02e012c07e01b7983200910007f83cc19e0bb04ff9827813809b0457982f817609f04e80ebe41e60e806c02e3cc1e00e906402a3e41e60e806c02dfcc1900c504e824411be60e006c83201310007f83841b80cf0668283cc1dc0de068033c1940c802750010007102080f80780380100047cc1700b7057825806ddc0bb05802bc14c08ee606b032018e086f106782f815e0aa048c001fe0f307702fbcc1da0cc06082f7f81f80f007083781b80d006002823005502480e00320160044a00ca04901c00a404c0088003f01c20de06d03601a80d00667c83c81c20da06c824a7407a01f00f007602a00d7e03c412607c0207702f81600af053023bf81e00ef075039819df20ed07282f01275009301450018008002080f8060020,0xc780c460c210bfe0bdb0bc50baf0b990b830b5e0b390b210b090af10ad90ac10aa90a910a790a610a490a310a190a0109e909d109b909a109890971095a0943092c08ed08970875082b07ef07a6076a072e06f206a9066d061605b3054204f904b00474042b03ee03b2034202eb0294022301da0183014700fe00b5007900570000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0xa0030010007f02080f006e020a0030010004101e00dc04001ff307802f81700af05481c006de60be05c02bc1580a901b00b3e41e60f106c02e2e00f004001f40e2068028010405bd40da066032c115b40ba04f026c115c80d406603201680ac054011004b901a80cc06401100480140060027202d01580a8022009002800c0048403a0110078038019009002800c00400165207401e00e006402400a47c0e803c01c00c80480148c81d007803801900900294103a00f007003201200523a07401e00e006402400a4361fc83400a10d07ee0d00284361fc8328095fc0f3c18c046fd879a0c602379c3a505e00f3cc1d182f0079d20dec164032e886f20b20196f435105800c3781a782c006117886a0d802c69c32505200924d11741d006893445d06f017b1b17e416c036c6c5f905700bafd174415802cbf45d105400a32817f8280041930bf4140020c905f60a001065e31a8300081978c6a0ba01d5d22d3828813c02200f5d22d48288045740b4e0a20115fc2d504a0052fc169825002930c1e8074e046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04c0062d4047022001c008b4811c00ee5c70307303900cc064e8071507503980d4066e58717073019b8b1bb41c8064d606870660132c015541240900090042bf1554124012eac72d07501ab9783a80d55501140840050013441974190048,0xfd00f6c0f080ea50e420e060d950d590d1d0cae0c3f0bd00b460aef0a980a4109ea09930961092f08fd08cc089b086a0839080807d707a607750743071206e006ae067c064a061805e605b505840553052104ef04a30471043f040e03dd03b80386033a030802d602980274022801dc01aa0178014600fa00c80096007100320000) else (if page < 17 then (0x70235783cfcc19e0be05e02ec15c0ac027f982f81700b705702a006de60cf06282f81780bb05702b009e045ce01e80b788033a0030010004101f00ec070030e805d82e015a0a9052028812409104300b3c81d40e405b82a414fe60e003501980c8060ae04001c40dc06802680f806002f013003ab810007103701b00a003e01800bc04c00eb802000e206e03401340617c04001f40e806c02e00f2a013003801800a404c02000c805800bd58e0606a03301925807103280f006002d0157e03901bc0d4066032013805c022bc04e82681320910465b82000fe06e03580f807803b01b80c005e01abf02000fe07303700fb8813603f819c07c038017805ae208003e81e80e203b01780b65807103280ec05e02d9702b80dc03701800bc05201f0076082741340990467a03b01ca0c906202a6b812006e02800f806e03001780a4040019008803ab80dc03e01e00ec06002f016809001c00cae04001f40e206e02800f807603001780b401d5008003881b80920300148098023d58e060e403881b40cc02ddd86afaa808402780bc01e0049e04c01780b003e010007c0320160070022000c105f02f01700910206803341600a2050026412409104700434019a0b005102801320920488238108010e202b813c08003f813c07602f010007c03510048013c092030014808002200ea803a01a007803801900c00520260120052b00d805e01f00ec06002d010007c03a0160065600f006002d015008003a01a002f982f01700a404a47813c07f02780f805e02000f806b3415a0a2049023410da00cd054828814009204882381195502200900420140092030016808002200e00277034019a0be05802bc1440a0049024411c084aa8084027807c01e004e0068030016009e04e024411c08c0107903c41de0e4067828b3c144092048823c109e60a504c8244114089fe07983801be09ef30628270130095b803c01000710370140092041014f982a012007102080c7fc1e60f106f02fbcc18a0ac0540297cc13809804a8213cc17c0b805b8278130036f307483601780b8054828013a099e046c307981840be01f,0x182317fe179b174516c816a61690162c15a215591510148613fc13a5134e12d11292123b11cc118310ec10a2103e0fda0f900f1f0ee30e9a0df60d6c0cd50c650c0c0bf40ba80b1e0ac70a4a09c0093508c4083a07a3073306f70686063d05cd0533049c045003d3038a034102f802bc0280020f01c6018a014e011200bc004c0000) else (0x3cc1d00be05b82bc15209e048f982781300970437f03cc19c09ef907983601900b70544001f20f306c02de7813005e02480f8076037010007c03a019b802000fe071036013c09a030f305e02dc15a0a904a7101fa0f306682e014009d04ceaf0e285f81fc0f304001fc0fa06e02f012407d1007e03cc1e20cd06082100f804f02480c004000e0027983c012005102781278183cc0fe0710378192aa021009e0110078012e903cc120084027807c01e0049c027813408203c01b808003e01d00d0066fc03cc1820b804a00b0051c0c1e607f037819009f7e01e60ac01670236183cc0be04f00fd54088024010805002480c004001d00880380091e04f0178082037010007c03200eff07983b81bc0c1f306702b812001f007f98304123f20f30740360183e60cc05601f40e206dfc079827008203de283cc1820be05b82b8151c507f83cc1820b704f0262f01600ad0550290119f80f306e8330139f20f30708304133fc0f307801bc09e02ffe07982b813c04101fc7813c05e01f00ec04001f00e803be41e60e106c0307f41e60e10668306b815006801f00ec07003701800bc05a0290077983c01de0ce0577f03cc1de0ce0577f03f01e60980408104031e60b604c0104073e60ac054010406202fa082a013006802c00e00600290100064011abc1e607f02f815009fe60e003881bc0c8060027f9827c12208f0427982e815804101ef983c01da0cc05679833c1920c5058028013a09104270307981fc0de064017f982f017608d04580eb971b68d5e1c507981fc0ee049d5e0f3030817c0a801ff907983c01c00b805402600c204900cc001fa0f307803141780ac8003e41e60f006082a3cc1e00ba05701c005a02bb883401580a8050024411c06c03400f007003001680a7cc17c0b805702b01500360167983c017c0b805702a00e00368003e41e60f005c02a3f01e607c03881bc0c802f,0x159a153714fb14cc1483144613bc1358130f12ab1211115f111610ca107e10180f8e0f350ee90eb70e6b0dd10d600d240cdb0cb90c7d0c340bf80ba10b4a0b010ac50a890a4009f70986094a090e0877083b07ff07a9076d07240699064d05f705bb057f054304d30487043e03d8038c030f02b8026e02180166010300a000560000))) else (if page < 20 then (if page < 19 then (0x1c408003f41f20f707a039017809303e7140ca04de046af06d03581a9c08d638a0a9051024812208a044f203301900c504af602ec1600ad0510248118086ad051024812208d04358010006102c013c09202000fdd0079827003969813801cb4c09800c5d0051027804401eb5009c04c00700312c05601b008203c01780b404800ce406a033018a0a90488227cc18a0bc05c02a410bac09e04c025c10de60b805b82bc13c09804300dadc15e0a90488217b817c0b005782a811dfe0f3077037817ddc0be05782a814c08ef3066032c137e60c105e81f0075e60e004e0240082021fe079827013007e0208087801bc0c005f027c13809a04c025804169c1f80f303e4001f20f307402e2aa002800c0048c018409203800c80500237401e609800c68033014009c048823811408804279833c19a0a9050024411c08cf305e02dc14809d04cf6b08003cc19a0bb03e6870e283cc0abf80f30768330159ac41e71c030815407601f00ef983b81bc0cf065023810c04edc05e028013a09a04677037819e0cd063023809dc407982f015e0a7046822b3c17c0b005782a814de00ac04001c40dc06c02800f006002d0120033cc1e00bb04f0100063e60a904e0254122089f305f02e016e0b0054829010e028e283cc1e0070032f0307983c00e1c507983c00e0055f307402e016c0b005702a4149e60ce04f0102000ff07e83cc1e00bb0564041fe0fd07981e00814006001c408203e01e00e0041800ae04001b809e04101f00f006e02f014807fcc19c09e00f7f83cc1dc0de0674001f20f307082dc133e00c004001c40dc06c028010407c03c01c00c2aa0214014006,0x12c9124b122811e911d1117b113f10dc1093102f0ffd0fd80fb30f740f350ec40e6e0e250de90d860d4a0d010cc50c7c0c4d0c110bc80b720af50ac30a860a5409fd09cb095b08f808af0863083107f507dd0793073006e70691063a05f1055a051104c80458041b03e903ac0349031a02c302790215017e014f011300c900320000) else (0x4001fa0fa0760372bf03c419a0b0056828011c01200865e31a850018008001f00f0070030e2832410b10048014005a02000880380111e04f017807602000f805801d55003e01100780135883540c205f027c600c205701b8080032008bf02000fe07a030815c07c037e820fc04981f23809c030816c07602000e8053880fd07c838413e093e203f81c00c104f824c12201ee203f418009303f7100c205500f8074033c404e824f880f907882f012607f03dcb807c03701800bc054011003cb815c07103380f806e03001780aa2009003881840600200088038011e20cf05f02bc14c091e203c419e0af05502478812e03881ac07c03001780a65807103580f00760300168093e41e20ea074824efc0fe04001fc0ec06e03580f80772c01e00ec06002d01200440176004001fc0c2058024808003e011e282dc06f700a004e826411e087aa812e05701b807c03001780b405200e00274037681c40de064017db024006c0108003841bc0d80668314140060aa802f00f803c009fc0c003f81c40dc06702f014008203e0180083f81e00c003f81c40dc06b02f014008203e0180083f818008003f81d80dc05e02080f80780380187903c41de0e4057828a8007f030810407803801800bc0410007e83e81e80cd06282f2000fe07a03881b80d806802f014007d5807103701b00d005001e00c005a02a0125801c007d03881840b005001000770015c080037010407c030017809804000eae04801b80a003e01800bc05a02000880380175c09e037017807c030017809804001f00b003b880b3e282ec077e40d406782f814009f04d024811c01ef2070837c1a809f049554088024010805002781140600200088023b817c0b0057826c117800ae04001b808203e01e00e006002f013003b2015009804482181099e0a204f824811e084ee06782f816e0af0548246920a8034016006002901000640115009003401400700300148090040019008803a740ba03d00f807602a00d4001fa0f307882b788093040c001e20ee074038415e091,0x174317061693162015fd1599153514f614b7146013fc13ca1366131c12b8127b1231120e11b7115310e2107110280fde0f7a0f160eda0e690e050d940d710d280c9b0c4f0c200bbc0b7d0ae60a4209ab096208f1089a081d0793072206980601056a0554053104b4046b03de039502fe02b5026c021601a5010e00b7007a00570000)) else (if page < 21 then (0xfe07783a81cc0ce0577f03c01de0ea07302ba000fd07a03b01b80bce805c02a414c0a40447402e01600a90530223a01700b00548290111e80ec07403941880a4ca055026811c08c045f602c015a0aa0520233e81dc0ec0758328155e00c005882b81580a8f006002c415c0ac0487603701a00cd0650232000f907b03d01d00b88003e41ec0f406c02e3e41ec0f407403601710007c83d81d00d805c4001fe0fa07b03b81bd0007e83e81e80ec05e4001fa0fa07a0370179c00d906b0350190098b8050026412c0940444a00d00300148098011f80dd06d035019809cd0058024411c08c0445f02c015e0aa053023bb81600af055029811ddc0be05802bc1540a6f107703b01d00d00587f037c1b40d6067027bf81c00df06d035813d0007083701b00d00507403601a00c90630223601700a004c8258111a00b0050024411c088d0050024411c08c0446802c01400910470233401600a004882301110007083781b00d00504001e20ec07403401610007883b81d00d00584001f20f40740360171b00b80500264128088e0060028413c09c0484001fe0fa07b037817dbc0be050027c12c08ebe050027c1340960476f028013e09a04b023b7817c0a004f826811d8c0a604b0238110087b805802a414c0a40447402e01600a90530293c01d20e60720320151d80bc05802b415408cec05e02c015a0a40467602f01600ad0550293f01e00ed0750390159fe0f3078838419f0007f83cc19e0bef907983c41b00b7fd07983c41b80bbea05d02b015608afd07d03e41b80c1ec06082b415208c,0x11f411ab1162111810cf1086103d0ff40fab0f620f190ed00e870e3e0df40daa0d610d170ccd0c830c390bf00ba70b5d0b140acb0a820a3909f009a7095e091508cb0882083907f007a7075e071506cb0681063705ed05a4055b051104c8047f043603ed03a4035b031202c90280023701ee01a50169012c00f000b40078003c0000) else (0x5c010007103601a009e0308c01840ae03701000640292c02680ec05e02d01480765c06e01f00c005e026005c700b803c010007402800bcf064829812c08e044021e3005801c006402c0140045200d00580280124088008a401a00b005002481180115803c01800b205602a0122fc08003f81e80ec06e01f5f010007d03d01d00d803cbe02000fa07a03a01700792e03700f806002f013003ac008003081780b005001058010006102f01700b0050b002000c205e02e01600416004001840b805802800825006801c00a404c0240044a00d003801800a404c0249601b007802d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d7003881b80d806802800c2e008003881b80d80680285c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220050018008002200e0064600b003801000640280088c016007002000c80580291801c008003201600a00230008103e01e00e006002047007802000e806802800c8e017007802000e80680291c02e00f004001d00a003220050018008002200c0044001e20ec06782bc123a00c5050024411c085ff07983c41bc0cf060c001fe0f3067830415f00070837819a09d048c001fa0f407883ac1770007c83d81e80c905c4001fa0f406e033415b0007e83e81e80dc05dee02f014009d04d02530017e0ba05b02b813d0007083781b80d80684600b002000c8058011c00c00508270130090dc05e028013a0940465e028013a09a04a0232020fe07e03c01c00c0,0x14db1484142d13d6137f132812d2127b122411cd1176111f10c81071101a0fc30f6c0f150ebe0e670e100db90d620d0b0cb40c5d0c060baf0b580b010aaa0a5309fc09a5094e08f708a0084907f2079b074406ed0696063f05e80591053a04e304990450040703bd0373032902df0295024b020201b9016f012500dc0093004a0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x17003f81f40e205001780b7601820a004c8258111fa0f907b03c41d00b8f907083781b80d00504600b001f00c804400fd00b805802a4148087e283cc1820be05d826aec1600ad05202441170007f83cc1e00be0577e83cc1e20e106681f23802d0100074034005f307802b8158041018c001f20f307002e0131c5079830416e0a604b5c02b41520a60488222000f1077033415a091c105f02a413a0910207603341820ad0548276dc1600a9052026410fdc0be05782a815208ef305f02dc13e09901b5d828013a094048822e000fd079838017609c8c016008201d00c8023c41ca0bc05682a8123d80bb05782b41530007e83e81d80b98003f41e60cd05dff83f41f20cd05dfc83cc1e20c1054ff83e41e60d8060ff83cc1e20c1057fc8384132093048e082741320960447302d815c0a8053f302b81500a70437502e815c0ac055f502e815c0ab0457302d815c0a70437202b01500a50426d02e813809b0456d02e813c09c04deb02d813c09804beb02d813009704364031c14e097c0028010407c03c01c00c00400110060023cc1bc0be05d829c14009f04c82581238008003081780b805002080f8060020e806c02e016e0b005482641100370145d02000f404101e00ec06e030015008300100071037014009204101f00f0053bc0cf05d828814009f04d82641094004001c408203c01b80b404001fd006682c01520a2050024812208e8003e41e20e806c03401700b00514780bc03e01b808003e01a00cf983701780a004e8268122086b002000e206102f013404001db002000c205e02781240400198c01a409204501c0080032014b8033c100071036017c09e03096010405a02a01200740231802480e004001900b0053cc17c0b70500274132087,0x13f5139e1355130c12c31279123011e6119d1153110a10c01077102d0fe30f9a0f500f070ebe0e750e2c0de30d9a0d500d060cbd0c810c440c070bcb0b8f0b530b170adb0a9f0a630a2709eb09af0973093708fb08bf088308470818078e071106940617059a051d04ad043c03cc035b02f70294023001cc0168010400ad00560000) else (0x37603681ac0d4c6c0b605700d805dab819804cbf00ac0165f805400a357033809db081a8054db60da02d65c06001032e02e80758d016c036c680ae0175fa05602a0058028e046af08c01840b40370100064011c401800bc05202000f8064017c40bf047810007f02b808003fc08d5e05a02b0153811b0c1aa05a02b702357835c0b40548f01fc0c203e01d808003e01d00b7e03c01d40e405e02c015a0aa0525c010007f03881b00d0041017f1427407a01f00f007603700d4d816c07601f00e006e032003c4012004f0248104052020008803a000f1076034019e0b0057f082f013a09a04a0232ec13e09d04882178a0cd042f1028013c07c02f015008002200e0047141c00cf05f027c13209703000e806d1804c016008201d00c805a5007103380dc0600290124001e20ee06803341820ada001f40e204101f00a4041c409701c40ce03e01780b78419e0b004c824411c08cfd07983701980bc05d82b25006803280e00600290134a00e206501c00c00520268c016006e02000f80640111c02e00f003e01d00c80323804d01e008003a01a00a6082f81760a904c8244081fe0fa07c83b81820b703f4a006e03001680a404c008c105f02f015a0990488103cc17c0bc05b82a413208a9600f006002d015004400b6e0a9050027413208700c79830417c0b704f82640832802480e0060029013009220049018008002200e0064a40f405e02e016c09401a8c81e80dc06c03581280551903b01780b0057023005a320440120050018008002c740f405e02e016c09401a8f81e80bc05c02d81280351f02500a803400e006002e3e046013005801c008003f9833c18a0b00500244119f20f30708320132094048df80fe07d038813c07601f,0x13be138c134d1328130312de12b91294126f124a1225120011db119c112910c5106110220fe30fa40f330ec30e5f0dfb0d970d260ccf0c860c4a0c270bab0b2d0ad60a7f0a2809d1097a092408ce0877082007c90772071b06c5066f061805c2056c051504bf0469041203bb0364030d02b6025f020801b1015a010300ad00570000)) else (if page < 25 then (0xcd05d828013e09d04a5a82aa83f813809203f0072aa83f814409804901f803110028013c06002d0100044017100278124060020008801e20050018008002200e002f0235781cfb51c0f5815541fc0ce05102480fc04e0117c83c81e20ea074828b8185f81fc0e404001fc0fa066032017809e03e8003e41e60f1054d0018007f02080f00700300107c83c41ca0cd042df810007f039813c07d28033812406e0300148047b01c20d0066832815a09d9401a007003701800bc052024c004c02400b0050024810407c030010006402200e9701fc09e03e01b80c005e029008c001f20ea074039017c0b7057828806d0007c83cc1d00d8af051027c12408f04270307201c80d406603258010007f030815c092020008ca00ca04901c00c0052011b002000c205e02a808002bc40bf047810007f030816c07c02000ff6a35781c80d406603270207981680ac054e806c034019a0c904c8216e8028813c09200f70235781fc0be054027ff83c41c20de066828013b7e8ba212c05602a00fa04d01e00c00194104001c40dc0500248114060020008803b841bc0dc0678324140099bf02000fe07d037017808203be2028e3805c01e00ec04001f00e8032000e106f036019e0c90600278130090e203041600990488103880c10580274122040e203fc1f20c10488103811abc1c006102f815003fc08d5e118030816806e02000e806402d18030815406e02000f80663c06102d80f807602000f805a3c05e01f00ec04001f00e805a7010007f03b01840b603e01d808003a014f907b03d01e20e106c02e23c07f03080f804001f00d003b841b60bb05002741292803881940700300148023880a803f81c40ce030014809002dc20b00488238118088e106782f813e096048fe83e41ec0e106c02e38811e03f816c04001f00ceae0b803381900ae04001c40d0030d5c1c5042eae0e281977601680ac054d620d4030817c0a804f,0x15e4159b154214e91485142e13d713b2139a132712de1244120711a31167111d10c61070100c0f680ef70e790e3c0df30da70d430cec0c950c170bcb0b8c0b360af70aab0a5509d5094a08f40890087a08160798074e070406ba066105e1058a052604c2043803e2037e033502de026d022401db0192013b00c800a3007e004c0000) else (0x5f81fc0f307802000fe07d03801900a804f01f6ae2aa07141e60f0060020008203c0180080032011aa8110028012406002d010007c0239a0bc05802b41540a4f907a039c1b00c905c02df341760b005782b41535541f80c005102480f8040aa8110027812406002000e8046aa006402200a004ca00e204901b80c005e029008f02357824efd17441d80bb05780b0051ac0cba1c50260123570714098048ba00a204c0063b51abc0e206f032013ff81f80f0070833c19a0c004f8277b816e0b005782b41520a204c824811c084f9070833c18a0bb057828813e099f907083341760a204e82641257e078038010007f03981c007c01fba4555078028813c092038007b000fe07d038813c09a04101c00c00419701d80a901d00b8059c20cf05d82bc13e09dc003f81c40dc05002481140820300100074033d80e1067833419409d0464600b00380100064027cfc1f80f207801f00e1cf8ddbf20f30788384193f80f907903c41c20cf066028013a092a803400f006e03001780b40540290065f810007f03701ac0bc03b01bc001c20d8068033c13e09df907082e013a0990447f027812407c026010007c02c00e004001f880c004981000395500920110050026aa013c02200f0025540880140092030017808002200c8e018409a03c010007402800cf907903c41c20c905c028013e092aaa0fe05402880fc028ed46af03501980c99701e20ee05f02b411c03a017554088013c09a04501800a40400110025f81fc0cf04001fc0fa06402a013c07c037011004801f74014409c04900725004901c00dc06002f01480925006802480dc06002f01480463005802480e004001900a00475783681ac0d403f81840be054f305e02e015a099042f983141780b80568217a01bb40fe06f032013f8185f825c0fe07202000fe07d032017809e03e01800bc01d55005e0110078013e41e40da06c8264125550220050027812406002d01000462004f02480c0040019008803ac013c06002901000640280110064001fc0f90798384133760a004e825011808b,0x177316db163415c11578152214d91480141a13db1377135212f912ba12881256120a119a111010a0103d0fcc0f660ee90e9d0e540dbd0d670d1d0cd10cb90c7d0c000b830b1f0ac80a7f09f609b9097a093b08c8086407f407a807690703068305d10592052e04ca0466040003b7036e03220261022201d901660102009300490000))) else (if page < 28 then (if page < 27 then (0x7101fc0fc07c83c81e20e105702a413e092048e802b41520a2050024812208ee203e41e40af0548248123c405782a8152092048f1015e0ad049024411fc405782b41540a4049024411da20cba11808003e41700b005480dc04001d00c805bcc1c006002000438811d03f81e80bc03c017808003e01aaa81c407702c015e07a01f00f0052027010007c032004e203e41e40f105782b413e0928003c81c20d006682ec13a092048c001f80e1068033c1980be05d827c138091bf01fc0f406e02b813c07c0378003f81f20f107083381920b705002781230007c83c81e20ee06802b41440918003e41e40f106682bc144091f405c01f00ec05a02000e802f1a15503880f907903c41980ae05682480fe057010006402800a8003e41e40e1066827c1240910305540e205fc13c07f02b80e004001f00b0013880f9060024c1220600200082f015a0aa0548244119ac0d0e5d00e2027412409103f81840be022e203e41e40f106682b4124091d601c4077030012204e02000b8059e20ee06782ec15e0a6048fc83c81e20e106e027c124091f907903c41c20cd0578288123f20f207883841bc0a004e824812355038813609704780fe02f010007c032004f005702600fe0730378063880f2078839015e0a6048823b1a02b8150037013e362e882b8150037013f083341780a004e8250123c407c83841820910205540138034014009aa811c01d80b405602000e806800db00b70500264122087ba00a204902400218d015c0ac01d80aebf0240021c4079829013a099afc0f30480043ab1c5c1e607f03881be5806c01e00c005a02400e8047901c00da06a033019009802c01155505702a014409201700a004555414409e04e024804401e00e7100fe0570130080032014004555070028813c092030007bf81f80f90600288023fc0fc07c8300144020008e5d0e285f81fc0f304001fc0fa06e02780fb57155038a110028013c06002000c8047cc17c09801d0078038018f907983841920c504c80a0039c50bf05f02020f9070833414008003f81f40e806e0300104077c507983c01d20a802600a3cc1700b704c81fc08203f0147c83cc1d00e105c7983c01700af05481fc0e004101ff983c013207f038010407e036,0x196f18d71874181d17d317891725167e164215c4151014ac143b13b0134c12c1125011ec118a10bc104b0fbe0f5a0f110e840e200dad0d570cf40c910c210b940b3e0ada0a9b0a4f09f909af097008fd08b408750836081107d407a2075606f20683061d05b7055304fa04b1045b03ce034e02f8029501c90172010f00d300630000) else (0x1c40bf04b810007f037017807c03001780a78817e08f01fc0e205e01f009c04001fdd85540e2047023009c03081580780290100074033c407f83f41f20e004f7101f209103ef9838013c09c0208087cc1c00a804f0104050021f307002b813c0410170087880f305782601220610200087880f605c02bc13e099048f101e60af056827c12208ce205c01f20f305f02b415209104001c40c2030f3078038010207d020f9838015c09c02080b8043e60f005702a0082031e203cc17c0af04f8274123c407982f815a09f04e8247880ff07c83c81cc0e406f033e5c07103580f8076030017809b880f907903c41c20ad0500274124091ba01c407c83c812409100f0062aa04a0070030014809803200a0035c0100071034019c0c204f0184b80e206e01f00dc05e0290074001f20f2078833c15a0a2048fc83c81e20e106782b4144091e203e41e40f107482c015a08ce203f81e40f107783381600ae056827c0ce05c02480f005202600e8050011c403701b005e02d014d5409d04b80f406e02780f807803b01780a804c004d006482c015a0a2050024812208ebf01c407c83c812409101600a3880ff07c83c81c2092fe07a03601ac09e04d01e00ec05a0240065d00e203e41e409c04902440c202100f5d0051027013009203080872f07101f20f20600270124091030810004201ee203c81e00af056824812355010007103601940a003c01c00b40535500520190050027ab9ac7880f207603981600ad0466102b80f806e02000f8068032014e203d817c0b8054827c10f2c03e81c407602f01680938115503880f2070030013c09d04c02480c204001800bc05202000c8043880ff07c83c81e2092aa811804c00e0060029013008003201600a002ae807101e409d04900780215c08003e81c40a004f01f00ec06002f0168047880f90790274132092048f101f20f204f8264124091e046af08c01840b4037010007c032014e203e41e40f1056826011803c01880bc056029013008003e01900a71015209d04c824812208400c70235795503880e004f02600c203001780a404001f00ccb023c09e01f00f0076030016809004001f00b002e5003801b80c005202400c801f880fe07902bc15a092048f6a3a01abcba01c409702b812407103200c005e02900f8012aa03401600a0048817009e04d02480f007002601000740320160047c839c16e0b005482934015a0a9051028013e092048f0833415a0a9051027c124091,0x1bf91b6e1af01a4919ff19cf1986193018da1876181f17c8173016e71691164815f1159a153614d2145413ee137b131712b3124f11ec11881095104b0fa40f340ece0e840dfb0d7b0d220c880c310bb10b720b5a0b030a940a3d09e608fe08b4081a07c1072a06d3067c05fc052304bf040b0366030202ab01ea010f00c600630000)) else (if page < 29 then (0x3a01c08d5e5540e2038015c07103080bc05a02500f8066aa07100fe06101800bc05a02400f8077a01bb438817e04001fc0dc06402f702357955038806102f016805e02d012807c0339783880f9079030012409100e00638808003f81b80bc03001780a803e00e8003f81c40ce05e01f00dc06002f0157100fe05b01e00a804001f00cf102320fe03f81c40dc06100f8066aa071015c06e02f00f806002f010007c032004e046af0e2038018009f04e0260100065030816807802401000740320179c03f81840b603e01e00ec05402000e8067a01bb40fe06f03200bebf07101fa0f404901b807c03001780b403a01900bf100ca06102a80f004801d00c805b8809c01c00c005a02a012008003a014005d540e201b807c03001780b405402000e806402f55038806e030815407c03001780b405401d00c8058029fa0cd05e028013a09a048f101fc0f907903c015e091db46af08003e41e80e105c01fc0ee05401bf023579740aa81c407c83c812409103080c005a02900f7022aa07102000f907a03c81600af04c824812207f030815005a01f00e805ff81c40d603e01d80c005a02400d7100ca06102f015407c038012007c033c407002000fe06102f015404001d00cf101f809804981f0041c408f82bc12208003f81c40ca02d014f40376871010007f03881900bc02d014f6a3a01abcaa81c403881900c205e01680a403e01de806ed0e201c40c205501680a403e01de202000c205e02a80f0070024010007c03b55038809c04001fc0c205b01f00b405202000e8067811abcaa81c407c83d010007f03080f806202d014808003e019e204d80fe06701f00e0052016bf82f815e08e04001c40ca03c01c00c005a0298e00ec05a02000e8064017d00e046af2aa07102300e005401c40c203e01800b405202000f8066fc08003f81c40ce05e01f00df880f90488107880f307883841ba0d906803201780af0490246000fd07c83cc1e00bc05d82b3880f305c02b4152099048f101e60bc05c02b413a099048f983c01580a802080c4059e60f0054026008203100c7983c015004101880b6000f307882b815007c02080c4059fc0f3078027810204100f7101e60af054827c124091e203e41e40f10708264124091bc04f02680f807602d00f8058017c407c83c81e20e1057827c130092048ce80fe06b01f00f007602d00d6b107801c2e807101e409200f0070021da8d5e07b03301900ac05401dff03f01f20f207883841760ae05602a413a092048f101fa0f907903c41255f812403700c805c014004e204b023803c01800b404001d002f101f20f205682a41240910167101fe0fd07c83c81c0092048f02357955038811c08c02700c203c014808003a019,0x1ed61e221da21d2f1c951c221ba41b271ac31a5219b818d0184617fa175316e2165715bd150914b3145c13cf131b122611b7113910bb10710ff30f730ecc0e4c0dc10d1a0c4c0be80b500af90a1e09ba098a08f2088e083707d3077d072706de066d061705c0055c04ed046f040b03e6038d03270283023901e0016f010b00a70000) else (0x1bb0c685f82e815503880f9079030417c0bc05c02b812409104001fc0c204001f00ec06e02f00f0043880fe07c83c81e009204881c7811abcaa81c405702a00fe06e01800bc05202000f8066aa071006002f016807c03a019aa81c407f02000fe07103580bc05a01f003702357974038809c04901fc0c201f00cf101fc0fd07c83c81e0091e806ed0e205f80fe06402f00f805e02be046af2aa071025209c03080bc03e01daa81c404001fc0e206702f00bc05201fe2047c10007f037017807c030017809aaa07100bc03101780a404a02000f8067811abc38817e04001fc0dc05e02a00fb811abcaa81c40bf81fc0c202f00f80678808003f81c40d605e01f00bc053da8e806af2aa0710138071032018405e02900e8067811abcaa81c409782700c20290100074033c404001fc0e206701780a402d55038807f03881940c202f0148098040019e203f81c00c0049824408001ee046af2aa071025e09c03080bc03e01de8070235795503880f407002b80f807803901c40c202f016808803e019,0xc050ac20a5e09aa094408b7083707e0076006e0066005e2056204e2046203f1034a02bd025901cc016800e80000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1878 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8361 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000010000000000000010000000001000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000204000000000002510040000006000180000002000000014880800040010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8362 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8362 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8362 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8362 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8362 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8362 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8362 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8362 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8362 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8362 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8362 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8362 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8362 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8362 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8362 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8362 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8362 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8362 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8362 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8362 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8362 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8362 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8362 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8362 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8362 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8362 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8362 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8362 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8362 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 22, refAt (1856+i.val)<8362 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1878) : refAt i<8362 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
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
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8362, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1878) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8362, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1878
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77101eac103c07ab004301eac010407ab0bdd01eac2f7c07ab01af01eac06ec07ab03d501f4c252407d3043f01f4c393407d3045d01f4c096c07d303e90246c38dc091b0aa50246c007c1c1103e983b880fa60c5203e983b980fa60d2603e9843a80fa600ba03e983ef80fa6156203e9822880fa6080a03e9853280fa605fa0a76812dc106404b7060d012dc29d404b70b75012dc096c0e7d03d583ba80f560c6603d582fe80f560ee203d5831480f560ee603d583bb80f56064a03d5834980f56186603d5820980f56053e03d5855380f5612f603d5802e80f5607d203d5855880f561b5203d5820280f560de203d5833d829d201370775004dc102c01370e31004dc37dc01370e0b004dc1db401370c71004dc25e401370767004dc1d8c013707b1004dc1d6401370755004dc384401370633004dc375c013705fd004dc1dcc01370777004dc145401370325004dc366401370d9f004dc2fbc01370761004dc1d940137083f004dc1dac01370771004dc045c013705c1004dc1dfc01370c33004dc33cc013702eb004dc35ec01370d6b004dc09ec01370e17004dc15440137056f004dc16ec01370e55004dc36ec0137048d004dc107c013700f1004dc03cc013700a1004dc026c07ab071d01eac293407ab095701eac2aa407ab05b901eac0b1c07ab044b01eac0f5409330235024cc072409330793024cc087c0dc9048d8205812361c62048d86fb812361c16048d83b68123618e2048d84bc812360ece048d83b1812360f62048d83ac812360eaa048d86cf812360a2a048d86cc812361c2e048d82dd812361b76048d86b5812360ade048d86bd812360aa2048d83038123604f6048d8175812360eea048d8708812360c66048d86eb812360bfa048d83b8812360c52048d83b9812360eee048d81928123617de048d83b0812360eca048d808b812361866048d86798123610ea048d873481236091a049986128126609220499802e812660122049980528126601f204998119812660fc60499871b8126608a2049986d88126609560499865381266093204ad8223812b6089604ad8327812b612ae04ad8390812b615ae04ad816a812b6058e04ad8162812b6004a04ad836d812b60d9604ad8632816da095704430255c191409570d3f0255c106c15b5049987188126617de049983b0812660eca0499841f812660eea049983b881266022e049986fb812660eda049982e0812660efe049983b9812660d260499861981266194e049982238126604520499870a8126618da0499820981266093204ab873d812ae0dca04ab822e812ae08a60a64824cc16ec09330773024cc1ddc09330325024cc1dc40933043f024cc072409330949024cc16e4093302fb04ea412360eea048d83b881236022e048d8718812361bee048d82dd812360c66048d8734812360bfa048d85f7812360ec2048d83b2812360eda048d86388123612f2048d8619812360086048d82468126617be0499822e81266039e049980d7812660376049986af812660f1a0499801281266195a049980538126603aa0499856b812660dce0499822481266031604998550816e2092307710248c18a4092307750248c045c09230c250248c039c1c75048d82dd812360ee6048d83bb81236064a048d85f7812360ec2048d83b2812360eda048d8638812360eea048d83b881236081e048d80218123617be048d872681236087e048d80e4812361292048d82dc81236061209d28178c38c405e30df70178c1ddc05e307730178c396405e30e9f0178c1db405e30c710178c0bc4091b06b30246c1adc091b06bb0246c27ac091b04910246c12b4091b04b10246c1284091b04990246c260c091b09df0246c33ac091b048d0255c2ffc095702010255c1a6c095703110255c34dc095707650255c1e84095707610255c1d74095707590255c1d540957033f0255c072c0957006d0255c392c09570ba30255c2ea409570bf90255c1c0c09570e470255c07c41b8d033f861980cfe13ca09668178c3a7c05e30e590178c38c405e30df70178c30cc05e307770178c1dd405e307730178c1dc405e30ea90178c16fc05e30cc70178c179c05e305430178c12ac05e305910178c1a6c05e303110178c34dc05e30cc50178c045c05e305dd0178c20fc05e307650178c1d8405e3075d0178c1d6405e307550178c1ea405e307510178c1e2405e30eab0178c0cfc05e30dc10178c2fe405e30ba30178c0bc409ab04d5027dc30ac09f7003f027dc01c409f70c9f027dc2f6409f70633027dc014409f705fd027dc019c09f70065027dc36ac1bf5033f871880cfe1bee033f82df80cfe0b22033f866380cfe198a033f869b80cfe0bba033f825580cfe0a86033f861980cfe107e033f83b280cfe0ec2033f83ae80cfe0eb2033f83aa80cfe0f52033f83a880cfe0f12033f875580cfe0eea033f83b880cfe022e033f83b980cfe0eee033f818880cfe0d36033f834980cfe0c62033f804b80cfe09f6033f821280cfe067e055f86168157e1856055f820b8157e09aa055f864f8157e1ce2055f80288157e0bfa055f84f08157e1b560c02827dc38c409f70df7027dc16fc09f70591027dc331c09f70cc5027dc34dc09f705dd027dc12ac09f70543027dc30cc09f7083f027dc1d9409f70761027dc1d7409f70759027dc1d5409f707a9027dc1d4409f70789027dc3aac09f70775027dc1dc409f70117027dc1dcc09f70777027dc0c4409f704fb02afc338c0abf0d9b02afc2ea40abf0c9f02afc157c10c70607073e413ee0eea04fb82c8813ee012e04fb83b9813ee0eee04fb82df813ee062204fb83b8813ee082204fb8314813ee007e04fb8038813ee1d4a04fb827d8218e16be086382af8218e1a7a086383038218e10c60be385f183ab613720ead84a183ab615720ead805d836321d57083f0755c1d941d5707610755c1d741d5707590755c1d541d5707730755c1a4c1d5707770755c0c441d57069b0755c38c41d5708390755c11741d5707750755c1dc41d5701170755c102c1d55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1cf86388073e12f201cf83b38073e0ec601cf83d88073e0eb201cf83aa8073e1bae01cf83148073e0b8e01cf86198073e19e601cf829c8073e0f5201cf83a88073e0a2a01cf82058073e1b3e01cf87088073e1b3201cf82dd8073e1b7601cf83ba8073e022e01cf83198073e013601cf82c18073e012e01cf87348073e078201cf817b8073e07aa01cf85f78073e0ec201cf83b28073e184a01cf80738073e10aa01cf81198073e01f201cf805a8073e0bfa01cf841f8073e0b8201cf83bf8073e0ee601cf83498073e10ea01cf87338073e194e01cf81148073e1c2a01cf82098073e07d201cf83f18073e08a201cf81308073e08ba01cf80e780a2e14ca028b822981b9204c307750130c08a404c307730130c1ddc04c303250130c38c404c30bef0130c1d8404c307650130c17ac04c307710130c045c04c306930130c272c04c30cbd0130c27b404c304530130c10fc04c30bdd0130c298404c309490130c0bec04c3028b0130c29dc04c30261052b40fa60eea03e9804b80fa60ee603e983bb80fa6064a03e985f780fa60ec203e983b280fa60bd603e983b880fa6022e03e9861980fa619e603e983b680fa618e203e9820c80fa60c1a03e9812d80fa614ea03e9850c80fa6011a03e9820280fa605f603e986e280fa61a3603e984a480fa60b7203e985ee81baa07ab077501eac18cc07ab05fd01eac1dcc07ab077701eac0c9407ab0e3101eac2fbc07ab076101eac1d9407ab05eb01eac1a4c07ab) (ReplayFast.packedGroup 0 0x1cf83b88073e1c6201cf86fb8073e05e201cf87058073e0eda))))
def a0 : List (Nat × Nat) := [(77,0x3880f907903c41800af04902440fe01e), (231,0xe203f81f20f20700300152092048819005a01e), (301,0x55407402e01600a904880b404a006), (376,0x3880fe07c83c81e0091), (415,0x5d00e203f81c00c1049824404401e), (490,0x1c08afc5540e203e41d00e006002c015209f04e026012409103f81840b402d0100074032017), (584,0x3811abc38807f03381840b40290100074032016), (597,0x1c409403c81e20af04882380ea06501c00a4048008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4530020c36c4008304470020c2e9400830c6d0020c38f40083045d0532400861c62002185f7800860ec2002183b280086107e002186fb8008605e200218705800860eda002186388008612f2002183b3800860ec6002183d8800860eb2002183aa800860b82002183bf800860bde002183ba800860ee2002182e380086022e002186198008619e6002183b4800860816002183b9800860d260021843a800860eee0021828a800861bae002186cf800861c2200218192800860c52002182fe800860c660021804d800860b06002180e7800860ade002186e0800861a9e0021817a80086010e002183c6800860042004181fe801060722004186e6801061a9200418158801061ac2004182dc80106087a00418655801060896004183c080106001e004180c4801061b9200418020801260092009f804f803ae194e00eb8305803ae0e2600eb8048803ae01d6014383f38050e0e2a014380728050e08a20e56804fc1dc4013f0629004fc1dcc013f0693004fc30cc013f0775004fc111c013f009f00a1c08a40287016f00a1c31b402870b1300a1c28c40287043900a1c112402870b93057940126001e004983b8801260c5200498207801260092014380e28050e0f220143853f8050e0d7e014383c78050e0e26014380a1805a603c6016980b482bc2038b077300e2c1a4c038b099f00e2c0f9c038b06cd018240106087a00418158801060eea00418319801060bfa004183b8801060c52004183b9801060eee00418192801061b0e0041868d80106081e0041801a80106086e004184cc8010614a20041814f81b72006b0633001ac2f7c006b0c3f001ac08ac006b0055001ac05b4006b0b8d0553400861c62002185f7800860ec2002186fb800861c16002183b68008618e2002184bc800861a9e002183c6800860ee20021804d800860b0600218043800860eea00218205800860ece002183b1800860f62002183ac800860eaa00218708800860c66002186eb800860bfa00218314800861b3e0021828a800860eca0021808b80086186600218679800860eee002183b9800860b76002186dd80086037a00218010800d601e200358079800d6013a00358553800d61b620035802e800d601260035811a800d6155a003585f2800d601c600358020800d6038a003586ea800d6015a06e48010c38c400430df70010c382c004305bb0010c1db400430c710010c2fbc004307610010c1d9400430c330010c33cc00430e8b0010c25e400430d4f0010c1e34004301bd0010c0bd4004305830010c1dd4004306330010c17f400430d990010c1dc4004301170010c1d9c004307630010c1ec4004307770010c39a4004301c90010c3094004304910010c017400430af70010c2a9400430d5b0010c101c00430021001ac2f7c006b0943001ac100c006b0973001ac1124006b03cb001ac00d404c3060b0731400d61c62003586fb800d60b76003580de800d60eea00358319800d60bfa0035802e800d6154a00358010800d60eee00358553800d601ea0035807c800d60ee200358043800d617de003583b0800d60eca0035841f800d6022e003583b6800d60b82003583bf800d6186600358733800d6194e00358563800d61b8a003585c9800d608120035801a809860b720261821880986087e026181c4809861032037480e4c1dd40393077100e4c045c03930e3100e4c37dc039305bb00e4c18cc03930e6900e4c1db403930c7100e4c2fbc0393076100e4c1d9403930e8b00e4c021c0393083f00e4c17040393077f00e4c30cc039301c90130c2b1c04c302090130c399c04c305b90130c182c04c30e6b0130c11741b9d01c986fb807260eda01c98638807261c6201c985f7807260ec201c983b2807260ee201c980218072617be01c98207807260b7601c984bc807260f1a01c983b9807260eee01c9819280726081201c9801a80726087e01c980e48098604c2028b84a480a2e0b72028b836180a2e07ae028b814f80a2e053a028b81c480a2e0fe60374801ac38c4006b0df7001ac16ec006b01af001ac06f4006b0bef001ac1d84006b0765001ac1db4006b0c71001ac30cc006b0771001ac3934006b045d001ac373c006b05b9001ac062c006b00350145c1b9c05170db10145c074c17c902618718809861bee026182dd8098605ea026183bb809860d3a026183b980986064a02618619809860eea0261821f809860392026184a4809860b7202618184809860712026186e780986169e026181e2809860d960261840c80986078e0a4680e7c38c4039f02f100e7c382c039f0df700e7c171c039f009b00e7c160c039f077300e7c1ddc039f051500e7c0c94039f040b00e7c1db4039f0c7100e7c25e4039f076700e7c1d8c039f07b100e7c1d64039f075500e7c3844039f0d9f00e7c1dd4039f077100e7c045c039f0bef00e7c1d84039f009700e7c073c04c304410130c0ff404c303910130c35fc04c30d590130c359c04c305510130c34f404c3078d0130c16e404c300bf0130c2bec04c302090130c02f40dd101cf87188073e05e201cf87058073e1bee01cf82e38073e013601cf82c18073e0eda01cf86388073e12f201cf83b38073e0ec601cf83d88073e0eb201cf83aa8073e17de01cf83b08073e0eca01cf86198073e19e601cf82dd8073e039e026182a880986017e0e5480e7c1dd4039f040b00e7c38c4039f0df700e7c0bc4039f0e0b00e7c1db4039f0c7100e7c25e4039f076700e7c1d8c039f07b100e7c1d64039f075500e7c3844039f05c700e7c1dc4039f011700e7c16ec039f0d9f00e7c18cc039f009b00e7c160c039f009700e7c375c039f0dbb00e7c39a4039f05fd00e7c18a4039f051500e7c3664039f053900e7c30cc039f07a900e7c1d44039f0bef00e7c1d84039f076500e7c33cc039f087500e7c0f04039f02f700e7c0f54039f0c2500e7c0174039f00a500e7c039c039f0e3700e7c073c04c3060f0130c398c04c307e30130c2f7c04c3064b0130c088404c30ad70130c039404c3001f0130c02341285) (ReplayFast.packedGroup 4 0x418038801060ee20041801f801060c4e00418175801060eee004183b98010606460041820a801061c62004185f7801060ec2004183b280106107e004183ba80106022e004186fb801060eda004182e0801060efe00418638801060082008b83008022e0bfe008b804f8022e17be008b86ab8022e0136008b820d8022e011600e184ea80386194e00e182dc80386045200e1864883592013f0771004fc00fc013f0775004fc18c4013f0627004fc045c013f0c0b004fc0164013f00e9004fc03f4013f0e15004fc38ec194d009b80388026e0ee2009b801f8026e0c4e009b80e58026e0eea009b808b8026e10ea009b80d58026e0442009b80728026e01ce009b80748026e1512009b85888026e00ae0db08020c01c4008307710020c00fc008301cb0020c1054008307750020c045c00830c710020c1ddc008307730020c0124008300650020c08cc00830041004dc27d401370b11004dc106c013700e1004dc1024013700f5004dc1c840137044b03724012600e2004983b880126007e004983ba801260c6200498313801261b2e00498556801261ce20049804c836c2008300710020c1dc40083003f0020c1dd4008306310020c181c008306270020c072c008301170020c31c4008307730020c1a4c00830c330020c21d4008300650020c0244008300e70020c1f8c00830b110020c38ec008300e50020c1144008300570020c329c0083))
def a1 : List (Nat × Nat) := [(16,0xe203f81f20f2060024812201e), (26,0x3811abc0fe05c02b015009e04d01d808003a014), (32,0x2aa07101f80f907903c41800af04881fc0c806101680a403e019), (36,0x3811abcaa81c408c01fc0c202d014807c032014), (77,0x5540e201fc0c2057014809803e019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b83ba8022e022e008b83b98022e0d26008b843a8022e0116009f83008027e17be009f86058027e1ce2009f80748027e083e009f80568027e01ca009f84618027e1d26009f82298027e0d1e009f822e82992011707710045c00fc011704110045c021c0117008b004fc36541ce100498718801261bee00498705801260b760049820a80126186600498679801260eda004986388012612f2004983b3801260ec600498205801260092009f805f8027e0c0e009f873e8027e09e6009f873b8027e1b360da48024c1dd4009300970024c18c4009301cb0024c38c400930bef0024c1d84009307650024c1dc4009301170024c30cc00930e0b0024c37dc00930cf30024c1db400930c710024c25e4009307670024c1d8c009307730024c1a4c0093099f0024c1ddc009305510024c0f04009302f70024c0124013f009f0050c132401430e770050c097c014300510050c2f6401430b1f0050c29dc01430a750050c03f401430c8b0050c0be4014302c30050c0b04014306890050c19f40143067b0050c1c34014306cb0050c1b6c014304570050c0b64014302a101874027e0eea009f804b8027e0c62009f80e58027e082a009f83b88027e022e009f83b98027e0d26009f843a8027e0822009f83148027e1d22009f87388027e1cf2009f80458027e0c02009f82ff8027e17be009f84dc8027e0356009f81108027e13ea009f841d8027e01d2009f82028027e01ca009f820d829da011707710045c18a4011701cb0045c1054011707750045c045c011707730045c1a4c011708750045c1ddc01170d970045c0194011700e70045c074c011707e30045c27d401170b110045c03d40117008b004fc0394013f00af03724022e08a2008b82298022e0442008b85328022e14c2008b85ef8022e08ba008b821c8022e0c7e0ade8024c37dc00930e310024c1544009307750024c18c400930bef0024c1d84009307650024c30cc00930cf30024c1db400930c710024c25e4009307670024c1d8c009307690024c1dcc009306930024c1dc4009300dd0024c011c0093003f0024c0114009304c90024c39dc0093025b0024c097c00930b1f0024c29dc00930a750024c0e54009303930024c0bf40093068f0024c1e7c00930a650024c11741c8100418010801061c62004186fb8010605e200418705801060b8e004180e58010617de004183b0801060eca004183ba801060ee20041808b801060eda004186388010612f2004183b3801060ec6004186198010610ea004183bb801060ee6004181918010605d6004186bd801061b16004182a8801060ade00418313801060c0e0041831880106008200498264801261cee004980288012600da004980248022e17b2008b80338022e012a008b80748022e01fa008b84978022e1c76008b870a8022e194e008b82218022e1362008b80458027e01ca009f81108027e17be009f821d8027e0456009f80dc8027e1916009f83868027e1862009f820f8027e0142009f80128027e12ae009f85d98027e1732009f82db8027e0df2009f82228027e0b66009f81c68310a011707750045c0144011700670045c2dac011700a90045c18c4011706070045c1ddc011707730045c0c8c01170c330045c33cc011707710045c106c011700890045c275401170d3f0045c34cc011709430045c16e4011704090045c1be4011700150045c386401170c310045c2e2401170ad70045c16dc0117043d0045c10c4011704490045c0e340117026f0533401261bee00498705801260eda004986388012612f2004983b3801260ec600498020801261cee00498036801261c62004985f7801260ec2004983b2801260eea004983b880126022e004986198012619e60049802380126008a004980248022e0c06008b83028022e1286008b85ef8022e0456008b80dc83572009307710024c011c00930df70024c382c0093076d0024c31c4009309790024c1d9c009307630024c010400930e770024c01b400930e310024c132400930d9b0024c1dd4009306310024c35ec009305510024c181c009306270024c0bac009301cb0024c2fbc009307610024c1d94009301170024c30cc00930cf30024c21d4009300490045c2f7c011709e90045c019c011702350045c1f7c011704510045c31240117045d07294012600da00498175801261c62004985f7801260ec2004986fb801260eda004986388012612f2004986198012610ea004983ba80126125e004980dd801261c82004980ea801260fbe0049822e801260c7a004986af801260dce004983c680126086a004980ce801260316004982d9801260b72004981df8012607b60a2e8020c1dd4008306310020c382c00830df70020c38c400830d7b0020c1544008306070020c1dc4008306270020c0bac008307770020c1dcc008303230020c072c008304150020c2fbc008307610020c1d940083083f0020c1dac008301170020c1db4008305c10020c1dfc00830c330020c33cc00830c710020c1a4c0083099f0020c1044008300710020c0104009304430024c1904009306430024c393c009309b10024c0124011705ff0045c022c013f041b004fc35b4013f0d3f004fc2924013f022b004fc09e4013f02d7004fc2f6c013f095d004fc1e4c013f03e701824022e0ee2008b83138022e0396008b83ba8022e022e008b83038022e1c9e008b80388022e007e008b83188022e05d6008b83bb8022e0ee6008b81918022e17de008b83b08022e0eca008b86198022e19e6008b83b68022e18e2008b804d8022e17be008b86058022e1ce2008b80328022e012a008b820f8022e0132008b84ab8022e1b62008b84a18022e0812008b837c8022e15b6008b85d78022e0e26008b85c38022e088a008b821c8022e0b66008b82168022e071e008b812e828fa009300710024c1dc40093003f0024c1dd4009306310024c181c009306270024c072c009304150024c045c009308750024c0124011700650045c0244011707e30045c27d401170b110045c1024011700570045c36c40955) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1783ac8005e0eaa001785f78005e0ec2001783b28005e0eea001783b88005e022e001786198005e19e6001783b98005e0d260017843a8005e0092001782b78005e1b82001786a78005e05ea001783138005e010e001783c68005e0116001782648005e1cee001783198005e00a2001780de8005e002e004785ec8011e00ce004780748011e03ae004784978011e1862004780728011e080e004782298011e0442004786e58011e17be0047821d8011e0456004785c58011e1916004780b98011e14be0047822e81bb2002f01bd000bc1dd4002f0051000bc18cc002f0771000bc011c002f0045000bc026c002f0bab000bc30c4002f0603000bc005c1285009b83ba8026e00a2009b83198026e0ee2009b83138026e0396009b820a8026e1c62009b85f78026e0ec2009b83b28026e022e009b86fb8026e0eda009b86388026e1866009b80338026e1ade009b845c8026e104e009b81158026e1372009b82dc8026e17be009b83048026e1b9e009b822e83902011707710045c021c011706270045c0bd4011701cb0045c1054011707750045c045c01170df70045c382c0117076d0045c31c4011707770045c10440117003f0045c3a8401170e910045c026c01170d910045c09c401170e950045c022c013f061f004fc03bc013f00ed004fc2c44013f0065004fc2ab4013f0d97004fc36c4013f01b5004fc05c41715008b86e58022e0ee2008b801f8022e010e008b83138022e0eee008b834e8022e0396) (ReplayFast.packedGroup 1 0x5e1c62001786fb8005e1c16001782dd8005e0396001783b68005e18e2001784bc8005e0ece001783b18005e0f62))))
def a2 : List (Nat × Nat) := [(11,0xe203e41e40f1070030012409103f80bc04001f), (32,0x1c407f03e41e40c00578248122061)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa50011c02d400470e070011c2ee400470e370011c2144004709430011c329c0047008d06ed400860186002183b8800860eea00218089800861c62002186fb80086002e00218614800860b82002183b6800860efe002185f7800860ec2002183b280086107e002183bb800860ee6002181938008607ca0021834980086133e00218207800861cbe00218182800860406002184df800860586002182dc800860886002181d583772002f0e31000bc37dc002f0773000bc1a4c002f0777000bc0bc4002f0021000bc005c0047070b0011c32d4004704a30011c1b5c004703f90011c1a8400470a970011c2774004709cd0011c2dec00470a2d0011c114c0047097f0011c10e4004707050011c29ec0047043d0011c008c004f04410013c2cfc004f09e70013c3554004f04870013c01a4091d002383ba8008e0ee2002382518008e022e0023865a8008e13060023824e8008e1d0a002380e58008e00da002383718008e048a0ade8010c38c4004307730010c1a4c004307770010c1a6c004303110010c0ffc1071001786fb8005e05e2001787058005e0eda001786388005e12f2001787188005e0eee001783ba8005e0ee2001785f78005e0b8e001783b08005e022e001780108005e002e002381fe8008e07220023870d8008e09920023801c8008e082e002380348008e09e6002386ec8008e1ad2002382b78008e0f1a002386608008e0c62002382dc8008e0046002782c18009e1c1a002781048009e0076002782a88009e1b8e002783038009e017e002780138211a00470df70011c0bc400470e0b0011c1db400470c710011c25e4004707670011c38c400470bef0011c1dcc004700170011c0ff4004700210011c1054004700390011c105c00470e1b0011c1324004700690011c13cc004707770011c0e4400470d690011c330400470d630011c1e04004707750011c1dc4004705c70011c045c00470dd90011c15bc0047003f0011c35140047043f0011c1d840047078d0011c16e400470e190011c18a4004707650011c30cc00470cf30011c0bac00470d7b0011c1544004706070011c36c4004700230020c1034008306010020c17fc00830c170020c250c00830a450020c02240083004905ed4008e0eea002383b88008e022e0023801f8008e1c32002386d88008e0c0e002381758008e0c62002383148008e0722002381fe8008e1bee002387058008e0eda002386388008e0ee6002383498008e18660023843a8008e00820023820d8008e0112002384a18008e1202002380118019e028a0067837c8019e171e006783f48019e1a7e006785798019e08a2006781dc8019e08720a2c8020c1dc40083003f0020c019c008301890020c18a4008303fd0020c1dd4008301170020c01040117004905ef4019e0c52006781108019e035a006780a88019e17220af28024c0ff4009307730024c1a4c00930c330024c1dd40093043b0024c01640093022b0024c05b40093070f0024c290400930b130024c10f4009304450024c2e5415b5004183b8801060c52004183b9801060d260041843a801060e2a004180a0801060362004180738010602ce004183f18010615e2004180728010608a2004182228010608a60a64801cc1dc400730021001cc0bc400730e0b001cc38c400730df7001cc005c00730e1b001cc13240073003f001cc18a400730391001cc0ff400730441001cc105400730bef001cc1d8400730765001cc20fc0073076d001cc31c400730979001cc1d9c00730763001cc1ec400730759001cc1dd4007305c7001cc045c007305c1001cc1dfc00730c33001cc33cc0073044d001cc115400730875001cc1ddc007300390020c15bc00830dc10020c362c00830e050020c373400830d610020c160c00830d3d0020c16e40083044b0020c07340083003b0020c27d4008300650020c0254008300b90020c03a4008302370020c2b1c008300e50020c03c40083009d0020c3a74008302210020c20cc00830db10020c1c4c00830aab0020c20ec00830aad0020c094c008306010576400e605e200398705800e61c62003986fb800e6002e0039870d800e60992003981c8800e607fa00398010800e617de003983b0800e60eca00398619800e619e6003982e3800e60eda00398638800e60eee0039801c801060b0600418020801260aa20049805f801261d4e0049875280126041200498279801260b720049815b801261ad20cc08020c38c4008302f10020c382c00830df70020c00e4008305830020c1084008307710020c0084008300170020c386c008304c90020c00fc008303fd0020c30cc00830cf30020c171c00830bef0020c1db400830c710020c25e4008307670020c1dcc008306930020c1ddc008307750020c0bdc00830e0d0020c13cc008300510020c35cc0083005d0020c0194008300b50020c039c00830b6b06a1400e60ee200398010800e605e200398705800e61c62003986fb800e6002e0039870d800e609920039801f800e607fa0039820a800e617de003983b0800e60eca003983ba800e60b8e0039808b800e6186600398679800e60eda00398638800e612f2003983b3800e60ee6003986bd800e61a8e003982a8800e60f1a00398020800e60b72003980e6800e61c32003986d8800e60092003982fe800e60bfe00398279800e612860039815b800e601120039801c8019e1ac60067865b81e02009307750024c1dc4009301170024c00fc009301cd0024c386400930db10024c181c009306310024c18a4009304150024c21d4009307770024c2ab4009300650024c0244009300e70024c1f8c009309f50024c2c4400930e3b0024c1024009300390024c03d4009304ab0024c250c00930ca70024c008c008f01ed06de4010607fa00418619801060eee004181ed8010613a6004184c08010605ae0c6c800bc0084002f0e31000bc37dc002f02f1000bc382c002f05c7000bc1db4002f0c71000bc25e4002f0767000bc1d8c002f05bb000bc0104002f0583000bc005c008f00710023c01b41ced) (ReplayFast.packedGroup 4 0x861c620021800b800861852002186fb800861b7e00218701800860eda002186388008612f2002183b3800860ec6002183d8800860eb2002183aa800860b82002183bf80086186600218679800860b7e002182dd8008617de002183b0800860eca00218205800860eea002183b8800861bae002186cf800861c22002186db800860c5200218319800860042002382b78008e1b82002386da8008e1c0a002382c18008e1a7a002387468008e018e002385d88008e0126002380488380200430e310010c005c00430c290010c37dc00430dbf0010c380c0043076d0010c31c4004309790010c1d9c004307630010c1ec4004307590010c1d5400430c330010c33cc004305bb0010c2fbc004307610010c1d94004300210011c1544004700cf072a400860842002183ba8008608160021871880086002e00218614800861bee002186df800861c06002183b68008618e2002184bc800860ece002183b1800860f62002183ac800860eaa00218708800860c66002186eb800860bfa002182dd800861b3e002186db800860a2a002186198008619e6002185f7800860ec2002183b2800860ee2002186bd800860b0600218696800860226002180108008e0046002786128009e15fa0027831d8009e00aa002784f48009e014e0027805b8009e01f6002784288009e17720027870781c32004700c30011c1dc4004707750011c044c004706330011c01740047))
def a3 : List (Nat × Nat) := [(11,0x1c407f03e41e4091), (16,0x7101f20f2078024812201e), (35,0xfe07a035813c09a03c01d80b404800c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3985f8800e60f3e003980dd800e61c9a0039821f800e6129200398209800e6154e0039805b800e6046a00398374800e601e60aea800fc1dcc003f0777000fc0c94003f027b000fc0b44003f02e3000fc37ac003f0a4d000fc0994124d001783ba8005e0ee20017808b8005e0ee6001783bb8005e064a001787188005e002a001784678005e0b7a001785f78005e0ec2001783b28005e10fe001784988005e0ece001783b18005e0f62001786fb8005e0b86001783508005e0da2001782278005e0d82001782058005e0d26001784cf8005e0842001787168005e08ba001781fd8005e1ae20017800b8007e098e001f86f68007e055a001f81428007e0b02001f86968007e060a001f80618007e0402001f820d8007e1646001f83748007e087e001f811e8007e017a001f87198007e197a001f842883142002f0421000bc233c002f0931000bc1d9c002f0763000bc1ec4002f0759000bc1d54002f0bef000bc1d84002f0777000bc1a84002f0537000bc1af4002f0c33000bc1044002f0017000fc1604003f00c3000fc0804003f001f001cc105c0073004b001cc36e400730299001cc354400730e5b001cc16d400730bb5001cc07dc0073019f001cc10f400730ae1001cc08741579001f84678007e002e001f82c08007e0eea001f84988007e0ece001f83b18007e0f62001f82108007e1a5a001f80618007e0402001f800f800e60ee6003983bb800e6064a00398020800e60556003985e4800e605320039801c801161142004581448288a008307750020c18c4008307710020c045c0083049f0020c1af4008305370020c30cc008309310020c1d9c008307630020c1ec4008307590020c1d54008307a90020c1d44008307890020c2fbc008307610020c1d94008306b90020c1ad4008306b10020c13c4008305fd0020c39a400830e5d0020c2fc400830c970020c1e7c008302210020c2bf4008302330567400e6040200398061800e6119e00398498800e60ece003983b1800e60f62003983ac800e60eaa003985f7800e60ec2003983bb800e60d420039829b800e60d7a00398155800e60532003986a8800e61cb600398587800e60b6a0039821e800e603ee003980cf800e60dda0039810e82af2003f0775000fc1dc4003f0117000fc233c003f0537000fc30cc003f0931000fc1d9c003f0763000fc1ec4003f0759000fc1d54003f07a9000fc1d44003f0bef000fc1d84003f06cf000fc1af4003f0773000fc038c003f00df000fc3994003f06e9000fc13c4003f023d000fc3544159d001783b88005e0c52001782088005e0eea001783188005e022e001783b98005e0eee001781928005e119e0017824f8005e0d7a0017829b8005e1866001784988005e0ece001783b18005e0f62001783ac8005e0eaa001783d48005e0ea2001783c48005e17de001783b08005e0eca0017835c8005e0d6a001783588005e1bc20017870e8005e1bde001782788005e0a9e001782fe8005e019e001783038005e1c7e001785f88005e002e001f86d88007e003e00398556800e600ba00398048800e6014a003986c6800e61c0e0942800fc17f4003f0775000fc18c4003f0773000fc1dc4003f00df000fc010c003f0e09000fc2e94003f079f000fc007c00730093001cc06ec1549001783ba8005e01320e60800ac38c4002b0df7000ac005c002b045b000ac30a4002b0021000ac368c0029002184f181282002b0e31000ac005c002b0c29000ac2fbc002b0761000ac1d94002b0df7000ac30cc002b0775000ac1dc4002b0dbf000ac380c002b05bb000ac1db4002b05bf000ac1704002b0cf3000ac31c4002b077f000ac25e4002b0767000ac1d8c002b07b1000ac1d64002b0755000ac0084002b0115000ac00540073056f001cc370400730db5001cc381400730627001cc160c00730d3d001cc031c00730023001cc132400730e77001cc366c00730e9b001cc3a0c00730bb1001cc274400730d89001cc329c0073060905df4008e082a002382088008e00e20d90800ac1dd4002b0771000ac0454002b0e31000ac005c002b0c29000ac37dc002b0dbf000ac380c002b076d000ac31c4002b0979000ac1d9c002b0763000ac1ec4002b05c1000ac1dfc002b0c33000ac33cc002b05bb000ac2fbc002b0761000ac1d94002b083f000ac1dcc002b0421000ac18c4002b0023000ac1324002b0e77000ac366c002b006d000ac0144002b0015001cc154400730d7b001cc160c00730d2d001cc030c00730e83001cc20ac007309b9001cc2adc00730ab9001cc26fc007300df001cc2144007300a9055d4005600da00158210800560eea001583b880056022a0015863880056107e0015831380056019e0015872180056184e001587228005603e20015801c80056183e0015841680056012a0015800f80056002a004185d88010601120942801cc033c00730771001cc189c00730775001cc014400730631001cc1dcc007300df001cc011400730bb1001cc024c007300ab001cc34cc10bd002383ba8008e0c62002383b88008e022a0023820a8008e1c62002386fb8008e002e002386148008e1b7e002387018008e0b82002383b68008e0efe002386388008e0a72002386198008e19e6002382dd8008e17de002383b08008e0eca0023841f8008e08aa0023801f8008e00e200238011800e61af6003982c1800e61cfe00398061800e61d0200398228800e6004e00398613800e60072004182ff801061372004187368010613ea004184df8010601520850801cc01c400730771001cc00fc00730629001cc1dd400730115001cc21d4007307e3001cc1f9400730c2106cb4009e00e2002783b88009e0c520027843a8009e0c02002783f18308a004705bb0011c01c4004707710011c00fc004706290011c1dd4004706310011c0454004704150011c1db400470c710011c2fbc004707610011c1d94004705510011c033c004706070011c38d4004700650011c0244004700a50011c363c00470bbf0011c273c00470db10011c3054194d) (ReplayFast.packedGroup 3 0x4180208010e0cf2004386d48010e1bd2004384388010e041e004381e18010e1606073a8020c01ec0083024b0020c17f4008307710020c18a4008304110020c1604008302010020c1dd4008306330020c045c0083049f0020c1af4008305370020c30cc008309310020c1d9c008307630020c1ec4008307590020c1d54008307a90020c1d44008307890020c2fbc008307610020c1d940083087f0020c113c008306c10020c1dcc0083054f0020c34f400830e890020c3a1c00830c510020c2744008308590020c02d40083005306d0400e600f6003982fe800e60822003983ba800e60c66003983b8800e6022e003983b9800e60eee00398192800e6081e00398071800e601be00398021800e6183a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398498800e60ece003983b1800e60f62003983ac800e617f2003986ef800e609e200398205800e61ae20039803d800e60496003982fe800e60ee200398314800e61bee003982e1800e60d420039800f800e60b0200398100800e617de003983b0800e60eca00398368800e60d720039835a800e60d7a00398358800e60d2600398619800e60072) (ReplayFast.packedGroup 0 0x39800a800e61c6200398467800e60ee6003983bb800e6064a))))
def a4 : List (Nat × Nat) := [(10,0xe203e41e4091), (11,0x7101f20f004f82440fe02d), (15,0x7101e60bc05782b413e091), (16,0x3880c004981f80f8040), (17,0x1c08d5e5540e203800c203001780a403e019), (19,0xe201d00c205501e009003e019), (28,0x3880f9070027c12207f03880c0058019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398619800e61262003983b3800e60ec6003983d8800e60eb2003983aa800e60f52003983a8800e60f12003985f7800e60ec2003983b2800e610fe00398350800e60d8e0039835c800e6089e00398360800e606460039813f800e60086003982a7800e6008200398313800e600720045820b8011600da004587198011609e20045833a801161602004584778011616aa004582da801160fe6004580fb80116033e00458496801161b660045822580116197a0c508021c1ddc008707730021c0c8c008706bd0021c2e84008702d506bc401060eea0041831880106039600418125801060ee20041808a80106119e004185f7801060ec2004183b28010610fe0041835c801060d6a00418227801060d62004183608010610ea004182a7801060c4e00418303801060072004180208010e11ce004387248010e03c2004385f08010e1892004386fe8010e15b2004385f88010e03b2004383cf8010e189600438329820ba008307710020c092c008307750020c0454008301cb0020c38cc008307770020c1dcc00830acf0020c2b3400830cbd0020c038c008300f50020c314400830e490377400e60c0e003983b8800e60c4e003983bb800e60ee600398191800e60eea00398318800e604720039811d800e61c72003985df800e6139e0c508003c005c000f00150003c38c4000f0df70003c233c000f05c30003c1044000f00390003c37e4000d0039800a800e61c620039800b800e61226003983bb800e61bee00398467800e60b8600398350800e60da600398368800e60d9e003983b9800e60d26003981fd800e6181a003981c3800e6110600398548800e61c5a00398478800e605de003981d1800e6076a0039848f800e6100e00398136828d2000f00150003c233c000f0e310003c1714000f07710003c005c000f05130003c00fc000f06290003c1dd4000f01150003c1ddc000f09210003c16f4000f049f0003c1af4000f05370003c30cc000f09310003c1d9c000f07630003c1ec4000f07590003c1d54000f07a90003c1d44000f07890003c102c000f07730003c1a4c000f0d710003c01c4000f01cb0003c00e4000f0bf90003c0104000f05810003c0804000f0e6d0003c39bc000f05ff0003c2abc000f0b030003c2ab4000f04390003c1cec000f00070021c1ccc008703c302a7401061c620041800a80106119e0041800b801060a2600418205801061ae20041803880106082200418489801060eee004186fb801060b8600418350801060da60041835e801060ee600418349801061866004184cf801060646004186bb8010605a200418171801061af200418187801061aea004185268010611220041833f80106058a0041839d8010612e20041836d8010607060041814d8206a00730015001cc233c00730e31001cc171400730017001cc144c007301cb001cc01c400730775001cc1dc400730115001cc1ddc00730921001cc16f40073049f001cc1af400730537001cc30cc00730931001cc1d9c00730763001cc1ec400730759001cc1d54007307a9001cc1d4400730789001cc2fbc00730761001cc1d94007306b9001cc1ad4007306b1001cc108400730631001cc00e4008305810020c34b4008302010020c39b400830e710020c39bc008305ff0020c2fc400830c230020c2bf40f3d00398718800e6002a00398467800e6002e00398289800e6039600398038800e60b7a00398125800e60eee00398490800e61226003983b9800e606460039801c8010611fe004181e180106131a00418222801060e7600418225801060366004180d080106157e0041810e82b8a007301cb001cc01c400730771001cc00fc00730629001cc1dd400730115001cc233c0073049f001cc1af400730537001cc30cc00730931001cc1d9c00730763001cc1ec400730759001cc1d54007307a9001cc1d4400730789001cc2fbc00730761001cc1d940073087f001cc1ae4007306b5001cc113c007306b1001cc1b040073054f001cc181c00730c13001cc00e4008300570020c016400830db10020c2fc4008300410021c0194008700910021c08cc00870dfd05694010600e2004186118010613de079e801cc181c007301cb001cc01c40073024b001cc1dd400730771001cc045400730e51001cc2c4400730e4906284005e0eee0017800a8005e1c62001786fb8005e119e001782e18005e0d420017822a8005e0ee6001781928005e002e003982e2800e6121e00398488800e6003e0b6e800bc1dcc002f0777000bc0c94002f0e31000bc0054002f08cf000bc16f4002f0931000bc1d9c002f0763000bc1ec4002f0759000bc37dc002f05c3000bc1a84002f06d1000bc1b14002f040b000bc1a4c002f099f000bc1dd4002f0771000bc045c002f0017001cc2fe40073001f001cc160400730201001cc010400730d71001cc00e40087024b0021c131c008702ad0021c3254008702850021c38ac008708a10021c0c140087054f0021c289400870b390021c031c0087043f0021c34c40087039b0021c1cec008701a10021c079400870abf0021c091c0087021906ff40106002a00418718801061bee00418467801060b8600418369801060da200418367801060d7a004183b9801060d2600418619801060eee004181fd80106056200418606801061106004185488010607660d82801cc104400730e31001cc0054007308cf001cc1ddc00730df7001cc170c007306a1001cc24c400730767001cc1d8c007307b1001cc1d6400730bf9001cc007c00730581001cc080400730773001cc0c9400730ddf001cc13c4007306d1001cc1af40073040b001cc1a4c00730c33001cc1dd400730771001cc35c40073024b001cc01ec007300390020c1094008300c70020c153c008308f10020c19e400830da90020c201c008306570020c21c4008309710020c25cc00830a1b0020c1114008303c30020c354c008304490020c0f4c008302fb0020c1cec008303090020c16d4008301a10020c2524008301bd0020c2b0c0083043f0020c08740dd9) (ReplayFast.packedGroup 3 0x37821a800de0b6a0037855e800de043a0b0c8019c233c006705c50019c072c0067024b0019c131c006707750019c1dc4006701150019c127c006706bd0019c14dc00670c330019c24c4006707670019c1d8c006707b10019c1d64006707550019c1ea4006707510019c1e2400670bef0019c1d84006707650019c21fc0067044f0019c1b04006704210019c00e4006705810019c34b4006702010019c39cc00670e750019c00dc006700330020c26e400830ea30020c24040083060d0020c314400830e7d0020c07c4008304f10020c371c00830d9302a7400e60eea00398318800e6039600398125800e60ee2003983b9800e60eee00398231800e6022a00398467800e6093e0039835e800e60a6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x378498800de0ece003783b1800de0f62003783ac800de17f2003783b8800de0eea003783b9800de0eee00378489800de08c600378350800de0da60037835e800de1866003784cf800de084600378191800de05a200378171800de1a9a00378187800de149a00378225800de0e6e00378162800de04ca003784b9800de103600378224800de07a6) (ReplayFast.packedGroup 0 0x378467800de0a2600378205800de1ae200378278800de00da))))
def a5 : List (Nat × Nat) := [(3,0x1c407c83c0122019), (11,0x1c407c83c013e091), (25,0x7101fc0fd079837819e0b804881c40c204001800b403e018), (27,0x7101fa0f307002bc13c09c048823810007102f010006002c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef823d803be116a00ef8077803d6089a00f58406803d601a600f58065803d608e600f5823a803d60d4600f5833c803d619ea00f58414803d617ae00f58408803d605a600f5815c803d6074200f5813b803d6068200f58495803d6063a07f08077c109401df04010077c1a5401df08b70077c233c01df04810077c2d1401df038b0077c11c401df00c50077c033401df04750077c11cc01df00ef007ac1a8c01eb03cd007ac2f3401eb08fb007ac0acc01eb031d01a0403ce023600f38091803ce024a00f38212803ce0d2a00f38682803ce116e00f381cb803ce087200f3845f803ce080200f3806c803ce019200f38068803ce01aa00f38078803ce01de00f38079803d6168a00f582a2803d60aaa00f58351803d6079a00f581c5803d6179a00f5847d803d6056600f5818e80d0201e7073b0079c1b1c01e706c50079c1b0401e70a170079c173401e704d30079c15dc01e705e50079c22d401e70cf50079c1a8c01e706790079c178c01e705ad0079c20a401e70bd70079c089401e7040d0079c204401e7041f0079c326401e702b90079c0e8401e702770079c03e401e7092b0079c104c130d00f182c7803c6168a05488077c1b4c01df06d10077c2d0401df031f0077c15dc01df0a270077c1a8c01df03b101a0403b6032e00ed80d0811e201d709f10600403a60dae00e981f982a5201cf076f0073c31c401cf09790073c1d9c01cf07630073c1d7c01cf075b0073c1d5c01cf0c7d0073c13840f550019865780066003200ae8072c143401cb05670072c33ec0b0900e383128038e0b2a00e382c28038e09d600e384078038e03ca00e386268038e18c200e386788038e0dc200e383278217201c306930070c0e6c19ed00df86198037e01720dac806ec147c01bb0573006ec33ec0b9500cf863d8033e097e00cf825b8033e19f604ca8063c32a4018f05530063c1394018f0cf102ac4030e03ca00c3800682b52017f0ca9005fc140c017f0547005fc33ec0aa500bd829f831ba017303d1005cc0f240d9500b786468235a015f0c8d0410402b61c2600ad83c6802b6094a00ad829d802b60ec200ad83c4802b60eba00ad83a8802b60eb200ad83aa81ea2015701a30055c06640b9100a983bb802a60ee600a98191802a6186600a984ab802a60e4200a9816a802a6058a06da8053c384c014f07670053c1d8c014f075f0053c1d6c014f07570053c3354014f05070053c32240a3900a1866b8148a013f0773004fc1a4c013f0c33004fc267c013f086f004fc1b2c013f03e70182402761a820856804dc0a04133500998282802661a320099828d8026619120516802bc0f3c00af0343042540006034e000184eb8000618320001863a8000600020057802b81faa012b067b004ac19dc0d21009382218024e17620093820d80222011b07770046c1a84011b099f0046c0a7c011b03f101874022e07de008b81e48022e06a20a6c8044c1bd4011306f704a9401ee0836007b8163801ee1762007b83c881e3a00e306770038c19fc0d21006d80d08203a00d30daf0034c1df400d30c6303ce4019e10c2006782218019e0c0e006784308019e1082006785d88019e182a0067842f8019e15a2006782fc834d200b30c6302e940156077a005581db81e52005707710015c1dd4005700ff0015c18bc005700970015c183c00570b9f0015c276c005709c904a14005601020015863c80056002a002b8677800ae00560ab48029c192400a7064503f04014600a2005383b28014e17ea005383b08014e0406005383ae82fa200a3076f0028c31c400a30c730028c311c00a30ce10028c07f40b15004b82958347a0093083f0024c338400930abf0024c077c0093079103c7401160dae004583408011607a2004581dd80116068a0a728021c0a04008706f704a940106035e0041830082ac2007303bd001cc19f414f100058002800e60bfe0aac8019c1dbc00670c710019c25e4006707670019c1d8c0067075f0019c1d6c006707bb0019c14c4006704950019c1ea40067075103c4400960ee60025815e800960eee002581918009605a20025833c8009605c2002585a680096149200258492800961b0a002581e481c1a002f04db068e400561286001586778005600320b248003c1dcc000f06930003c1ddc000f07750003c1dc4000f0df70003c38c4000f00150003c1af4000f06cf0003c1b44000f06d30003c24c4000f08cf0003c1d9c000f05c30003c1d8c000f06a10003c1ec4000f0007000bc2824002f03f9000bc281c002f0985000bc2dec002f034d000bc31a4002f0a5b000bc2d24002f056d000bc1114002f054f000bc0f84002f05b5000bc18c4002f00170012c0e8c004b0e2f0012c13c4004b05810012c34b4004b00250019c02fc197d0017800a8005e1c62001786fb8005e119e001782e18005e0da2001783b98005e0d26001780038005e16f6001783bb8005e0d42001783698005e0d9e001781fc8005e14b6001781f08005e07c6001786348005e130a001783608005e16ce001785a98005e056a0017833a8005e1a52001785aa8005e102a001785988005e04d60a348003c0054000f0e310003c37dc000f08cf0003c170c000f07730003c1a4c000f07770003c16f4000f00170003c2484000f00070019c131c006700370019c37e40065003781fd82412006708cf0019c1714006704c70019c1dd4006707710019c144c006701150019c244c0067049f0019c1af4006705370019c30cc006709310019c1d9c006707630019c1ec4006707590019c1d54006707a90019c1d44006707890019c2fbc006707610019c1d940067087f0019c1ddc006706a10019c1ae4006706b50019c113c006706c10019c102c006707730019c35c400670a430019c092c006701cb0019c00cc006f0bf9001bc3254006f0e29001bc38ac006f0817001bc13c4006f054f001bc01b4006f0051001bc189c006f0037001cc160400730d3d001cc080400730e99001cc3a3c00730e97001cc3144007306ef001cc2ec4007300e3001cc08e4159d) (ReplayFast.packedGroup 4 0xb58498802d60ece00b583b1802d60ebe00b58364802d60d7a00b58467802d61a5e00b583aa802d60d2a00b58200802d6116e00b5821c802d61a0a00b58222802d608c200b581cb802d60e7600b5836c802d601de00b5845f802d608d200b5823d802d6178e00b585a2802d608e200b58007802d601e600b583de802d6071600b58233802d60eb600b583ab802d608de00b583d5802d60ea600b583c5802d6116a00b58241802d608be00b580a5802d60d4600b58179802d6177a00b58225802d601f200b58506802d608fa00b5841e802d601f600b58236802d6118a00b584de802d6109e00b5805a803f600de0bae807dc0acc01f7032101a0403e6126200f983b3803e60ec600f983af803e60d9200f9835e803e61a5e00f983aa803e60f7a00f98238803e60c7200f98234803e60d8e00f98362803e6090a00f9853f803e6021e00f98124803e601ea00f9820b803e600de00f9803c803e608da00f98235803e6074e00f981d082de201eb062d007ac229c026100f38467803ce08e200f38316803ce0d8200f38174803ce01e600f58239803d6166200f58303803d615aa00f58048803d616a200f58235803d60d4a00f5815c803d6105200f581a0803d6081a00f5818e803d6156200f58037811b201e70b410079c0ba401e7038b0079c1a8c01e703cd0079c2f3401e708fb0079c0acc01e7031d01a0403be117e00ef8200803be0d2a00ef8467803be0d8e00ef835c803be0d8200ef8212803be01e6))
def a6 : List (Nat × Nat) := [(0,0x8f044012007f03901c40c205a02b015009203e01d80c004402000f804802200e), (2,0x46007002000c8058022005), (3,0x7101f2091), (10,0x55408803000a004f02080f807803801800b4032011), (11,0x155414409e04e024803c01c), (12,0x1550220090042014009203001780b4040011), (18,0xe203f81fa0f907802bc15a0a9), (21,0xaa81c409704b00ca04101800bc05a011), (25,0x15541fc0ac05102480fc02c), (27,0x1fa0f9079838416e099), (28,0x1f20e505c02a414c088), (32,0x4600c205501c0080032008), (33,0xf2072033c17c0af055029814409f), (34,0x1fa0f907283541920ad), (36,0x76a3961abc2e00e607202000e2064028013c060029), (37,0x155415c0a8051024805c028), (40,0x7f033815c07e03881bc0d4064), (41,0x5040d206501e00e0064014), (42,0x1cb8e060f907482a40cc064), (43,0x1fa0f407283341920a9), (44,0xbf03c019c08003f81cc0e003e), (51,0x756381955025812803881a80cc03c01c00c005a029), (52,0x3ab9a1c2fc0f206702000fe03e), (54,0x17007802000e206e0308124082029), (56,0x3d01780b805902b4132085), (61,0x3961bb42500e405b82bc14e07103300e0060029), (68,0x1e40e406782f815e0aa0530288124084), (69,0x7e83b81d60cf05d82b415408b), (70,0x3880fd06d82f815409f), (73,0x2500f206782f815e0aa051024810807103280e0060029), (74,0x3d01780b805902a4132085), (76,0x2200e006703201580a204f02480c0050018008003c011), (77,0x1e40d406782f815e0a004f826812401e), (78,0x17e07802b813008003f81cc07c018), (79,0xe203e41e40ea07202f8152096), (80,0x17e078038013c08003f81cc0e003e), (83,0x2200f006702b014409e04901c00a0049018008003c011), (84,0x7101dc0b0057824811c084), (85,0x3c019c0c803801840a2011), (86,0x15541e00cc05102480e004c), (87,0x2aa0440120084028012406002f0168080022004), (90,0x1c507c83cc1e20e106082b4082010), (91,0x2aa0440120084028012406002f0100074022004), (92,0x1fa0f2076839815a0a2), (94,0x35815541fc0ce05102480fc04e), (95,0x11007f03201580a805102780fc05001800a0040011), (97,0x9401c409203801800a4048011), (99,0x8803f819c0c8054028813807e01800a0040011), (103,0x2200fe06402b014409e04c02480fc0500180080030011), (110,0x55408803f819c0c805602780fc05002700c0040011), (111,0x7101fa0f207302c015a08c), (112,0x1f20f4073832416e099), (113,0x5540b804a02200fe078032015c09c04001f80e205002080dc06002e0148088040011), (114,0x55408803f81900ae05602780fc05001800b8040011), (115,0x15541fc0a204e02480fc01c), (116,0x1fe0fd07c83d81920b8), (117,0x6b1030817c0a804f), (118,0x33819009003881840a2010), (119,0x7c83cc1c20c50608130082031), (120,0x3e41e60c105701c005c028), (122,0xa804c02000d005802080f80780300148080032008), (125,0x8003fc1c20c105e02e016009f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778222801de08720077845f801de1262007783b3801de0ec6007783af801de0eb6007783ab801de0d7a00778364801de00ee0117808b8046e09b2011b825e8046e0972011b82448046e099a011b825a8046e049a011b83d58046e116a011b80398046e0f36011b826b8046e0f12011b83fa8046e041a0cfa808bc0694022f045f008bc1184022f0149008bc1b64022f0445008bc18b4022f0081008bc045c02370571008dc174402370519008dc2fec02370635008dc093402370111008dc21fc02370131008dc239c0237021b055f4045e0102011780058045e0c5a0117847d8045e034a011783608045e0d620117835c8045e0d6a011785ff8045e08be011782308045e0292011783c78045e0296011782228045e0d7a011783648045e178e0117845a8045e0dea0117808e8045e0c72011781278045e02360117834d8045e0d4a0117808b8048e0e4a0123802f8048e0fea012382b58048e020a057a802fc020400bf020f002fc083400bf0b51002fc2a2400bf0ab5002fc017c09b9011d8040804760c5a011d80d2804760d7a011d83b680476128e011d8257804760bd2011d82bc804760a4e011d82f8804760ea2011d8126804760c6a011d8088804761a4a011d83c4804760262011d84f9830e202370081008dc18b4023702e5008dc18e40237024f008dc046c023b02b9008ec0e84023b0341008ec10ac023b0131008ec04cc023b0135008ec2a8c023b0ab1008ec101c023b040d05424046e049e011b831c8046e0102011b83168046e088a011b84088046e1052011b81648046e022e011b83928046e0856011b83848046e0896011b855f8046e041e011b81068046e16a2011b85448046e156a011b802f81372022f024f008bc04d4022f021b008bc2d44022f07f50273401de116e007781cb801de0e760077805a801de034a00778172801de080200778634801de0db20077834a801de1a0a00778222801de117e0077808a801de085200778353801de0d3600778352801de0226007782e7801de0ae20077827a801de0ba2007782d3801de049e007783fa801de020a0077810d801de099a0077803b8045e0c5a07248089c1a54022704010089c0b94022701150089c1a940227069b0089c0c74022702b30089c31a4022708bf0089c1b1c022706b50089c1af4022706c50089c1b2402270bc70089c314c022700f90089c1c1c02270b590089c1c2402270a050089c0af4022702bf0089c265402270b290511403e6056600f9845b803e6072e00f9835c803e60d6a00f98362803e608c200f9822f803e608ca00f981be803e6074e00f985bc803e6143e00f981a9803e6165e00f981bc803e60caa071e805ac1184016b08b7005ac0e5c016b073b005ac1b64016b00ef005ac117c016b0149005ac1a54016b0d05005ac1114016b08bf005ac1004016b08cf005ac1b4c016b06d1005ac1b14016b06c1005ac11a4016b047b005ac22d4016b0483005ac18e4016b00b5007cc120401f30a17007cc093c01f300f90089c0b94022700fd0089c11cc022701f50089c044c022f0485008bc2a6c022f031f008bc11f4022f0a27008bc2bfc022f03a9008bc086c022f046d008bc2314022f006f008bc2c5c1379011383648044e0d7a011384678044e1a5e011383aa8044e0eb2011383ae8044e0ec2011383b28044e10fe011383168044e11ce011385608044e0436011380898045e022a011782368045e00de01178088804c2022b02b3008ac0c740681011383168044e119e0113834d8044e0d4a0113823b8044e08d6011380828044e00f20130807ec0b9401fb06b9007ec1a8c01fb0679007ec33d401fb0cf9007ec20a401fb02d3007ec204401fb02b9007ec0e8401fb0277007ec0d0401fb092b007ec0c740fe100f98467803e6116e00f981cb803e60e7600f9836c803e608f600f9845a803e6090600f9805a803e6090200f98127803e60d2a00f98682803e60d8a00f98360803e6142e00f98364803e60d7a00f98697803e60eaa00f983ac803e60eba00f983b0803e60eca00f9843f803e60c7200f9845f803e608d200f98230803e601de00f9822f803e6029200f98200803e6126200f983b3803e60ec600f983af803e6089e00f983de803e601e600f98239803e601f200fd85b7803f6085600fd818b803f6064200fd818d803f608ee00fd8236803f6137a00fd804b803f600de00fd858e803f6162e00fd8113803f6027a00fd84ec8314201f308cf007cc22dc01f30397007cc1cec01f306d9007cc11ec01f308b5007cc120c01f300b5007cc120401f30461007cc1a5401f30401007cc22fc01f30d05007cc1b1401f306c1007cc285c01f300f3007cc11cc01f301f5007cc24c401f30767007cc1d8c01f3075f007cc1b2401f306bd007cc34bc01f30755007cc1ef401f3024f007cc1d6401f3075d007cc1d8401f30765007cc21fc01f30639007cc11a401f3062d007cc03bc01f3045f007cc052401f30445007cc121401f3010f007cc226401f30bd5007cc086c01f30247007cc04c401f30d13007cc23b401f30417007cc01e401f3047d007cc10fc01f3046b007cc0df401f303a105bc403ce0d8e00f38351803ce05da00f3833c803ce105200f3867c803ce102200f3815c803ce074200f3813b803ce068200f38495803ce060e00f3833982cd2016b06c9005ac1af4016b08cf005ac34bc016b0755005ac1d64016b075d005ac1d84016b0765005ac21fc016b08b7005ac0e5c016b073b005ac1b64016b047b005ac22d4016b0483005ac2f1c016b08bf005ac11a4016b062d005ac1184016b00ef005ac117c016b0149005ac1a54016b0d05005ac1114016b0439005ac1b04016b0b45005ac0e2c016b0471005ac003c016b00b50079c11cc01e70b310079c181c01e70ad50079c024401e702390079c2d4401e7046b0079c1a9401e702b90079c0e8401e708290079c2de401e7040d0079c10fc01e70ab10079c01bc01e701270079c047401e7046d0079c0e9c01e703a90079c11f401e704850079c237411d9) (ReplayFast.packedGroup 4 0x9c100400270c690009c00bc002704a90009c1af4002705410009c1b24002709190009c21fc002707650009c1d840027075d0009c1d64002707550009c1ea4002707510009c1e24002708b70009c0e5c0027073b0009c1b64002705cd0009c22d4002705e30009c1184002706950009c22fc002700fd0009c15dc002706350009c02d4002704d30009c02040027062d0009c03bc0027045f0009c052c002704390009c1794002701130009c340c002702490009c1494002701310009c27cc002701330009c04d400270b970009c2ddc0027001304a1400be08c2002f834a800be0802002f845f800be116e002f81cb800be01fa002f8172800be016a002f839d800be0db2002f8077800be1a0a002f8222800be0872002f8369800be0da2002f822f800be034a002f803b800be1536002f818f800be0e36002f8513800be0896002f821f800be0762002f81d6800be0752002f81a0800be1406002f8462800be1212002f8214800be00e6002f802f800be097a002f8267800be09ae002f8261800be005e011781278045e18720b16802fc01cc00bf08ab002fc1a9400bf0429002fc069400bf000b002fc017c022f024f008bc047c022f094f008bc168c022f08f5027e4017e157e005f810d8017e00be0724807ec1ac401fb06c1007ec1a8c01fb0c93007ec03f40d5d0077845b801de072e0077839d801de016a007780d2801de080200778634801de08c20077836c801de01de0077834a801de1a0a))
def a7 : List (Nat × Nat) := [(9,0x1c507f03e41e60e106082bc152041), (23,0x1c507c83cc1c20c105782a40e2041), (90,0x7141f20f30708304082010), (121,0x4001e60e106683141820b805702b4152098), (124,0x1c507c83cc1c20cf066830417c0ba04f827011c041), (138,0x8003841820bc05c02c015e09f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81008dc002c023706b9008dc2d4402370c99008dc1034023700fd008dc0e8402370a85008dc2a3c0237026903f8403f609da00fd85d78137200ef0461003bc1a5400ef0401003bc22fc00ef08b7003bc0e5c00ef0013003bc03cc00ef0c69003bc02d400ef073b003bc1b6400ef00ef003bc117c00ef014b003bc10e400ef0077007ec22ec01fb011b007ec10a401fb06a7007ec1a6c01fb06a5007ec045c01fb00fd0092c134c024b04c10092c1364024b04bd0092c135c024b04c50092c0694024b0b7f0092c089410a500fd808b803f60c5a00fd8040803f601fa0130808dc03cc0237073b008dc233c02370931008dc1d9c02370763008dc1d7c0237075b008dc1d5c023706bd008dc1ac4023706c1008dc1b240237088f008dc257c023706af008dc046c024b04d30092c1304024b04d90092c12f4024b04b90092c1224024b04b50092c135c024b01a50092c1eac024b00730092c2dfc024b079b0092c0834024b078900574046e023e011b808b8046e1176011b83168046e0102011b808d804c2023f0639008fc18d40af1011b80408046e0016011b83168046e0266011b809a8046e01fa011b864c8046e0572011b81d08046e081a011b85428046e080e011b85518046e172e011b80d28046e0b1e011b80168149201e706b10079c1b0401e706a30079c324c01e700f30357401de080200778634801de00260077805a801de116e007781cb801de0e760077845f801de023600778214801de0d4e0077834d801de0d4a0077808b801de00ee011f82698047e0982011f826c8047e097a011f826b8047e098a011f80d28047e16fe011f81128214a00ef0117003bc004c00ef06c5003bc1b1c00ef0a7d003bc02d400ef0461003bc22dc00ef0397003bc1cec00ef06d9003bc03bc00ef045f003bc052400ef0695003bc341400ef0445003bc10e400ef062d003bc002c00ef0081003bc03f400ef0131003bc047400ef0077008fc048c023f0b51008fc047c024b058f0092c04040b590123827f8048e021e04e8808ec1744023b010f02c34046e0802011b86348046e0026011b83628046e0d8e011b853e8046e016a011b82308046e116e011b81cb8046e0e76011b836c8046e01de011b822f8046e0292011b834a8046e1a0a011b82228046e117e011b83588046e0d82011b83648046e111e011b84af8046e0d5e011b803b8046e022e011b808e8046e0236012382698048e09820123826c8048e19c6012382678048e09ae012380878048e0402012383aa8048e0de6012383ac8048e048e0123868981d72023b0639008ec21dc0af1011b80408046e116e011b81cb8046e0e76011b80058046e0c5a011b82008046e18d2011b84478046e022e011b81598046e0d2a011b86828046e088a011b821c8046e117e011b808d80476023a012382068048e19320123809a8048e02620123808f8048e0b1e0123808781792023f020f008fc059c023f073b008fc113c023f06c1008fc0694023f0abf008fc3024023f06e1008fc2bbc023f064f008fc21fc023f064d062840476116e011d81cb804760d82011d8358804760d2a011d84af804760d5e011d81d0804760566011d8682804760802011d841480476150a011d854780476059e011d81ad804760682011d815382de202370081008dc18b40237088f008dc045c02370811008dc03f402370829008dc04c4023702cf008dc10ac06810117808b8046e0bca011b81248178a022f024f008bc09340bd100fd8005803f6026a00fd810d803f616a200fd827e803f609ce00fd827c803f609fe00fd8274803f6034a0b7e803bc0acc00ef08b7003bc0e5c00ef0461003bc117c00ef0465003bc0e9c00ef037d003bc2de400ef035303934004e016a001382308004e116e001381cb8004e0e760013836c8004e01de0013845f8004e08020013834a8004e0d62001383608004e08be00138009801de111a00778174801de16820077803b803f611f600fd81ed803f6070a00fd8232803f6179a00fd8089803f601fa011784048045e0cfe011781e681aba022704610089c117c022704650089c1ad4022706bd0089c1b14022706c90089c0cbc022707190089c2f1c022703550089c1bd4022703770089c1c2402270669038f403f60d7200fd835a803f60d7a00fd8362803f60d8200fd8364803f6105200fd84ba803f60cba00fd8408803f606aa00fd81b0803f606ba00fd837a803f6057200fd81bb803f6125600fd81a0803f60e3e00fd8189803f60caa07f0803bc100400ef088d003bc2d0400ef02e9003bc1a5400ef0d05003bc111400ef08b7003bc0e5c00ef073b003bc10e400ef08bf003bc0acc00ef0115003bc10a400ef06a7003bc1a6c00ef06a3003bc1a9400ef00630017c00bc00ef04bd003bc12ec00ef04cf003bc12cc00ef062b003bc003400ef0607003bc065400ef007d003bc006c00ef0ad5003bc023c1545002f8005800be0102002f8017801de00be0077803b803f6049200fd82b0803f60af200fd82eb803f609fa00fd82fe803f600360c84803bc15ec00ef0563003bc176400ef04ff003bc17f400ef001b06424018e070a006385e68018e074e006384998018e06ba0b78802fc18b400bf0131002fc03d400bf0135002fc2d4409c5002f80178017e0ad6005f8082815ea005f00810017c00bc00bf0105002fc158c00bf05d9002fc13fc00bf05fd002fc006c1909002f82a6800be09de002f82d4800be0bfa002f800d83212002700b50009c1184002708b70009c0e5c0027073b0009c1b64002700ef0009c117c0027014b0009c22fc002704010009c1a54002708cf0009c1b4c002706d10009c1af4002706c90009c31a40027002f0009c2464002705cd0009c1504002704a90009c134c0027087f0009c2f1c002700810009c1d94002707610009c1d74002707590009c1d54002707a90009c1d44002707890009c004c00bf0a9b002fc0c7c00bf05d5002fc289c00bf07fb002fc23a400bf0d11002fc239400bf043f002fc0ea400bf0063002fc23540a49) (ReplayFast.packedGroup 3 0x6b1003bc1b0400ef0c69003bc03cc00ef00770052c2dbc014b042b0052c0ccc014b03170052c0c84014b031b0052c0cbc014b089f0052c22ac014b088f0052c257c014b06af0052c0294023704d3008dc12f4023704b5008dc135c023701a5008dc01cc0237024f008dc04c40237021b03fa40296111e00a5845580296113e00a585b780296085600a5800580296010200a5808d80296026a00a580268029600ca00a58052804960262012580928049e0742012783948049e1162012784848049e120e012784688049e087e012786438049e11aa059c8092c2044024b08290092c1064024b01250093c15dc024f04f90093c222c1609012580d280496049e01258551804960af20125800d813f20237))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa5823080296081a00a584ba80296102200a5864c80296057200a5861e80296009a00a5803280296087e00a581d480296118a00a584848029611a200a5846a80296190e059c803bc004c00ef00b5003bc118400ef08b7003bc0e5c00ef073b003bc1b6400ef00ef003bc1a5400ef0d05003bc111400ef0439003bc22fc00ef0401003bc233c00ef) (ReplayFast.packedGroup 0 0xa58040802960c5a00a58506802960e7600a58467802960d82))))
def a8 : List (Nat × Nat) := [(9,0x7141f20f3070830415e041), (23,0x7f03f01e60ce05d02b015009c04c01a00b004902080f0060011), (47,0x1e60a804e026010006802c010407c03c0180080032008), (49,0x10007e03e41e60f1070833c18a0b005782b014009f), (59,0x7141f20f30708304152041), (82,0x7141fe0f307883841900c1057026012a05802080c0032011), (126,0x2300f305b02781380580100070032008), (137,0xe283cc1dc0ed068033c1900c105e82c015e041), (139,0x1fc0fc07983c0102041), (142,0x3f81e60cc057013008203f), (143,0xfc07982b008203d), (145,0x3f81e60ae04e010407e01c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c30682401760102005d8009801760ef6005d83bc801760d92005d82308017608be005d8217801760db2005d80a580176032a005d800580176005e005d855a801760166005d802e8017e00be0065868b8019608b2006581fd8019600ca0077821c801de11ee0077862a801de0e62007785b6801de0ba2007782c3801de0aaa0077808e801de18b2059a8032c002c00cb00810032c2ad400cb004d0032c104400cb040b0032c1b4c00cb06cf0032c316c00cb0b510032c047400cb01230032c1ab41359005f82178017e0102005f82088017e0816005f83628017e0d82005f81fa8017e141a005f85b78017e142e005f82158017e18aa005f821c8316a00bb000b002ec020400bb0ab5002ec013400bb0411002ec102c00bb06d3002ec1b4400bb06cf002ec1b2400bb0697002ec017400bf0d17002fc0fec00bf0c0d002fc10e400bf0c5b002fc2d4400bf011d002fc048c00bf06ad04d6401760d2e005d8682801760782005d8040801760822005d8205801760da2005d83678017607ea005d85b78017614c6005d82158017608720c5a8017c24c4005f07670017c1d8c005f075f0017c1af4005f06c90017c00c4005f0cb10017c1ef4005f04970017c14cc005f07890017c1d54005f07a903a84004e08c20013822f8004e116e0013834a8004e08020013845f8004e0872001381cb8004e1a0a0013839d8004e088a0013836c8004e0296001380a48004e01de0013805a8004e0026002f803b800be111a002f8052800be00ca002f8214800be0d4e002f834d800be065e002f8351800be0d4a002f819b800be118e002f8017801761156005d80488017600ba005f82608017e0976005f82628017e097a005f82598017e0986005f804b8017e00360cbe802ec1a5400bb0d05002ec111400bb08b7002ec0e5c00bb073b002ec10e400bb08bf002ec002c00bb0081002ec017400bd0091845f80246116e0091821c80246072e0091839d802460d2a0091868280246088a00918230802460db20091807780246016a0091803b8024608020091800980246111a009180528024608be009180a58024602920091803280246085200918353802460d3600918351802460d4a0091801780246065e0091835e802460d920091845d80246023a009185e380246131e00f8802ec020400bb08b7002ec0e5c00bb073b002ec002c00bb0401002ec223400bb0385002ec113400bb0695002ec341400bb0445002ec10e400bb0127002ec17f400bb0b51002ec01740123004d0048c0244024b012500a2c051402a3001b00a8c2e5c02a30aa500a8c00b402a3043d00a8c2de402a303a700a8c149c02a302490294405161262014583b3805160ec6014583af805160eb6014585f380516193608868032c100400cb088d0032c03bc00cb06950032c341400cb04450032c22dc00cb03970032c1cec00cb08bf0032c24c400cb07670032c1d8c00cb075f0032c1d6c00cb07570032c1af400cb06c90032c0194028b04c100a2c1364028b04b900a2c1224028b0ce300a2c1334028b04bb00a2c043c028b07ab00a2c1d54028b08b500a2c0e2c028b062b00a2c0034028b079b00a2c1d64028b08ad00a2c135c028b078900a2c1d74028b063900a2c3234028b076100a2c1d94028b087f00a2c2264028b014100a2c1eec028b03cd00a2c2ef4028b08af00a2c051402a3081100a8c12cc02a3082900a8c01f402a3041900a8c04c402a3013b056a405060c0e014184e08050601760ad48032c100400cb088d0032c1a5400cb0d050032c111400cb08b70032c0e5c00cb073b0032c10e400cb08bf0032c1ac400cb06c10032c002c00cb00810032c0194028302f300a0c261402830c9300a0c1abc0283038b00a0c0f3402830bbd00a0c22bc0283014500a0c050402a3042b00a8c22ec02a302b301a0405160572014581d08051618be014581b382de20283062d00a0c2044028308c900a0c017c0283082900a0c10640283012700a0c2d440283009100a0c2b540283056100a0c09240ac50127827f8049e049204fc8032c020400cb08b70032c0e5c00cb073b0032c002c00cb062d0032c100400cb088d0032c113400cb06950032c341400cb04450032c10e400cb08bf0032c1b0400cb08090032c20a400cb040d0032c25d400cb08110032c326400cb08b50032c0e2c00cb02b90032c0e8400cb01350032c013400cb00650093c0244024f011f0093c2de4024f043f0093c0494024f012700a0c0e9c0283014300a0c17640283055700a0c0504028b010f007a4050e00620c8680a0c17640283024902eb4049e0102012783168049e1176012780988049e024e0141829380506049205288093c00b401f9012580788049615aa012583038159201fb0b97007ec2b2401fb0407007ec104c125500a5839d80296119e00a58369802960da200a5850680296014a00fd834d803f6065e00fd8351803f60d4a00fd8463803f6144e00fd8455803f6087e00fd81d4803f6121200fd8468803f6023600fd807e8049609820125825d80496098a0125825e80496116604c2807ec242401fb0073007ec002c01fb00fd0092c20ec024b004d0092c00fc024b0c8702ce40296141a00a5839d802960db200a5823080296014a0125826080496099a0125825d80496099e012581c580496001a0125801880496032a012580928049e05e6012785de8049e01f6012782258049e118a012784848049e0986012784278049e01760c9a8092c12ec024b062b0092c2834024b08090092c12f4024b08290092c181c024b08110092c2b54024b02b90092c30f4024b008f0092c0ea4024b0ab50092c01cc121100a58506802960e7600a58467802960d6200a583608029608c200a5831680296001600a5804080296014a0125841480496083201258404804960cfe01258179804960d5e0125807d80496118a012584848049611a2012580798049601fa01258026804960122012586438049615aa0556807ec2d4401f9011b80868046e0212057c8079c0ae401e703a10079c09dc1509) (ReplayFast.packedGroup 3 0x77b003bc0e0400ef0397003bc330c00ef06fb003bc020400ef062d003bc104400ef040b003bc1de400ef06d3003bc1b4400ef06cf003bc1ae400ef06b1003bc118400ef045f003bc0fd400ef0b6f003bc0e9400ef0c2f003bc2a5400ef08f7003bc315400ef042b003bc297400ef0711003bc1ce400ef0cbb003bc2d2c00ef0445003bc112c00ef0449003bc019400ef018f003bc053c00ef002f003bc01dc01230ab50048c2acc012300090048c007409c500778099801de041a00778097801de158a00778317816b200cb040b0032c173400cb05870032c155400cb059b0032c066c00cb00310424401360102004d831680136156a004d809980136009a00658097801960c3e0ab0802fc1a5c00bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6582308019608be0065803280296031e00a580a780296005e00a5804880296001200a584c480296156a00a5830e802960266012e8048c063c012300810048c15240123055d0048c138c012308bd0048c2b14012305fd0048c18dc0123001d0048c08441549006582e6801960b0e006581018019200ef005d003bc1cec00ef005f003bc004c00ef) (ReplayFast.packedGroup 0 0x658040801960c5a00658205801960ef2))))
def a9 : List (Nat × Nat) := [(9,0x38a0f90798384182041), (23,0x1e60ae027804401e004), (38,0x180058028010407c03000c804401c008), (46,0x38a0f9079838415c04902080c0032011), (47,0xf907983841920a9), (50,0x38a0fe07983c01980c005b02b815009c03601a00b804101f00c0032011), (59,0x38a0ff07c83cc1c20ae02080c0032011), (72,0x7f03cc1e00ae05402700d806802e013c09a04101800a0032011), (121,0x38419a0c105e02b413a094), (126,0x23c11006e02f014009d02f012407c030010007c02200e), (141,0x1e60b6057010407e01f), (147,0x3f81f80f304e020408201c), (160,0x55405701b80d003e01c00c005e02d0148038010004), (161,0x88013c0920300178080032011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77b0048c1de4012306d30048c118401230b6f0048c0e940123042b0048c29740123044b0048c0d94012303730048c0244017700bb0064c26b40193039f0064c10a4019309ff0064c1ca40193012f0064c11240193021b0064c0294019304810064c163c019302b10064c02d40193003b0292402ee0da600bb8358802ee0d8200bb823d802ee0d5e00bb84af802ee153e00bb8355802ee076a00bb844e827fa016b0697005ac3414016b03c1005ac2dbc016b042b005ac1114016b005f005ac1cec016b06d3005ac1b3c016b0b47005ac26b4016b039f005ac10a4016b06ab005ac27fc016b012f005ac1124016b013d005ac086c016b0ab7005ac0294016b088b02bb4029603260ac48048c004c0123077b0048c1de4012306d30048c1b44012303a50048c2974012303730048c0db4012303650048c112c012306970048c3414012303c10048c2dbc0123042b0048c1b3c01230a630048c10e40123062d0048c117c012304610048c017c0123073b0048c052c012306d90048c1114012300090048c1af4012306c90048c017401230bc70048c01dc012300310048c20f40123003b0048c01f4012304810048c1494012302b10048c2de40123035f0411401f60c5a007d803e802460e020091809780246049e009184648024615320482803ec18b400fb06bd003ec04d400fb021b003ec332400fb06f3003ec1e2400fb024f003ec251c0ea1007782c7801de0b26007780c9801de0c7200778127801de025e0077810d82afa00bb05cd002ec173c00bb0193002ec18e400bb024f002ec04bc00bb021b055f400c60c5a0031822f800c608c2003180a5800c60ef20031835e800c60d92003185e3800c60062005d8240801761232005d82a0801760952005d82f1801761532005d843f801760c72005d827c801760eca005d8097801760bfa005d83b080176026a005d809e801761606005d8558801760eba005d857280176081e005d82fa80176080a005d83ac801760836005d850e801760eaa005d839f801760f52005d83a881e220063062d0018c064c00630031002ec2a6400bb0483002ec18e400bb024f002ec04bc00bb021b055f400c60c5a00318208800c60d7a00318464800c6025e0031809a800c6027a0031810d800c6199200318572800c60de60031820d800c6049e003184a3800c609fa003183a8800c61782003185a8800c60f1200318207800c60bea00318202800c6143a073e8004c0024006300d90018c0324006300d50018c163c006305490018c0ff418d100098009800260ef6000983bc800260da600098367800260d9200098004800c600ba0031803b800c6082e0031803e800c600620091868b8024607f600918641802460966009183568024607460a588018c1b4c006306d10018c0fd400630a0d0018c2dbc006303a50018c220c0063042b0018c2974006306990018c1a4c0063044b0018c0d94006304c10018c12ec006304d30018c130c00630a330018c00c401230dd10048c0e5c012300bb0048c33b40e750077802e801de001200778009801de0ef200778364801de00ee0091868b8024608b2009181fd802461906009182608024609b2009180188024604120091804880296198600a585b6802960e7600a5836c81332012304c10048c043c012306c90048c338c012309310048c1d9c012307630048c1d7c012308830048c134c012306930048c0934012304c30048c34ec13490077802e801de001200778205801de0026007783bd801de0ef200778498801de0ece007783b1801de0ebe007783ad801de0eae00778369801de0da20077835e801de0d920077822f801de07ea00778506801de16de007781d2801de110600778215801de14ba0077834c801de0d2600778225801de09820077825c801de091200778671801de09a60077825d801de098600778018801de0f56007783aa801de0336007786e8801de0f36007783ac801de0166007783c4801de0eba007785e7801de18ea007786518339a00bb0009002ec004c00bb077b002ec1de400bb06d3002ec1b3c00bb06c9002ec118400bb0697002ec017c00bb073b002ec1b6400bb005d003bc105c00ef007d003bc01dc01230d170048c0fec01230c830048c1334012304b30048c1ab4135900778369801de0da200778367801de07ea007781d2801de14c60077852e801de0732007781b2801de099a00778259801de07420b78802ec004c00bb0779002ec117c00bb0461002ec017c00bb073b002ec052c00bb002f002ec065400bb0697002ec341400bb03c1002ec002400bb06c9002ec017400ef0d17003bc0fec00ef0c83003bc130400ef04d3003bc136400ef08bd003bc043c00ef024d0032401760026005d83bc8017608be005d82308017600be005d839d801760296005d801780176032a005d80a4801760db2005d834b801761a0a005d81e080176088a005d8004801760816005d83bd801761262005d83b3801760ec6005d83af801760eb6005d83ab801760da6005d8368801760d9e005d835e801760d92005d81fa8017616de005d81d28017614c6005d82158017614ba005d821c801760732005d8225801760982005d825c801760912005d86718017609a6005d8266801760f56005d83aa801760f36005d83ac801760f12005d83ae801760ec2005d83b28017610fe005d86388017600ba00778659801de1346007783dd801de00ca00778127801de0eda00778355826b200cb0c39038040176032a005d8227801760d82005d855a80176178a005d80b280176041a005d857780176158a005d80a9801760ca20c508004c004c001307790004c1b4c001306d10004c1b3c001306c90004c02040013005d0004c1cec001306fb0004c330c001303970004c017c001300770004c345c001303fb0004c3034001308f70004c3154001306830004c2d2c001304450004c2964001304490004c10f4001303a30004c01940013011d0004c048c0013018f0004c0244001305fd0004c18dc0013001d0004c0024014b0aa30052c016c1549) (ReplayFast.packedGroup 3 0xf98227803e60d8200f980c9803e601f2012585fd804960ba20125843f80496114a012584da80496136e0c50807cc1b4c01f306cf007cc26b401f3039f007cc10a401f309ff007cc04bc01f30449007cc086c014900ef8316803be022e00ef8064803be085600ef845d803be023a00ef866f803be119200ef8091803be025200ef82fe803be026a00ef810d803be160600ef8207803be181e00ef823a803be0de604808064c045c019307010064c086c019302430064c02ec019301930064c1bcc01930abf0064c07fc0b2d00bb82f1802ee19fe05e48048c1b3c012306d10048c1a5c01230a630048c18b40123005f0048c1cec012306d90048c3414012303c10048c1114012300090048c004c0123))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4610092c0524024b01470092c1b64024b077b0092c1de4024b06d30092c1b3c024b06bd0092c1b24024b08bd0092c03e4024b04810092c1734024b03870092c2f1c024b09ad0092c2d24024b039f0092c205c024b04290092c1aac024b09ff0092c04bc024b05770092c0d84024b013d0092c222c024b08230092c2adc024b02b10092c00ec0a49) (ReplayFast.packedGroup 0 0x92c117c024b))))
def a10 : List (Nat × Nat) := [(4,0x7141f20f307082b8082011), (24,0x7142000fc07983c01c20de066831818008e03701a00b004902080f806002f010006402000e), (46,0x3f01e60f006603000dc068027813009204101f00e0060020), (50,0xc004001c40dc050024811408203e018008002200e), (59,0x3f01e60f006002b80dc068027812408203e01c00c005c020), (62,0x2aa84001f80f3070837819a0c003881a00b004f024810407c0300178080032010), (72,0xe284001fe0f9079838415c0a902080c0040019), (82,0xb801c40dc06c034013c092030), (90,0x4001fe0fd07c83cc1c20cd062830015c0a9037013c08203801800bc04000e), (93,0x5f81fc0fc07983c0100070032015009e03e), (100,0x3f81f80f3078030015c068032015009e04902080f8060020), (119,0x3f81f80f3078038419e0c005701a00c805402781300920410180080032010), (124,0x10007f03f41e60f0070831418007103701a00c8054027813009204101f00e0060020), (146,0x7142000fe07e83cc1e00e106002b8152068024810407c03801800bc040010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d3002ec1b3c00bb06b1002ec1b0400bb09ad002ec296400bb047b002ec1abc00bb03b5054f400c60db2003183bd800c6141a003185b7800c60856003181d2800c608be003180188017602c6005d802e801de0b9a007780f28155200bb062d002ec017400ef0481003bc178c00ef0a99003bc18e400ef04f9003bc04bc00ef013505a8401760c5a005d8498801760ece005d83b18017603ca005d82388017617ee005d82b0801761532005d83ac801760c72005d81278017609c6005d84fd80176026a0b508018c117c006304610018c052c006306d90018c1dec006307790018c1b4c006306d10018c0e9400630a5d0018c0dcc0063036d0018c112c00630a0d0018c2dbc0063042b0018c18b4006300770018c017400630bc70018c00c400fb083d003ec060400fb017d003ec01f4012f055d004bc003c012f098b057740246001200918009802460ef2009182308024608be0091820e802460d2e0091802f802461a0a0091839d80246088a009181e0802460db2009180a3802460292009180488025e012e0153822e8054e07f6015381fa8054e02ca015380648054e02de015380a98062617d2018982c7806260b26018982cb806260eba018980c98062603fe0189868980626048e0abe80b7c1b0402df047b00b7c133402df097505c14054e08ba015380098054e0ef20153802f8054e0e760153834b8054e1a0a015382228054e07820153822f8054e08c2015380a38054e0292015381fa8054e07f6015380a9805be073a016f820b805be02d2016f8096805be0c4a016f830d805be117a016f83bd805be0d7a016f8364805be178e016f8035805be0de6016f8240805be09a6016f82d0805be102e016f849d805be1a62016f813381b6a00d70bc70035c105c00d703f50035c0e7400d703fb0035c117400d706970035c004c00d7077b0035c1de400d706bd0035c1b2400d702470035c05bc00d7006b00c4c05c40313017300c4c205c0313093b00c4c097c0313026700c4c28f4031306db00c4c0a1c031302830287405ce0d7a01738364805ce1a5e01738241805ce090a017383aa805ce1a26017383ae81d6202e306c900b8c338c02e304d700b8c136402e3075500b8c344c02e3075d03ac405be178e016f81ce805be00be016f834b805be0026016f83bd805be0d7a016f8364805be08c2016f80b6805be02de0171840b805c612760171812f805c604e601718133805c6147a01718276805c6050e06da80b7c08c402df024700b7c0fd402df03fb00b7c117402df044100b7c1af402df06c900b7c120c02df046b00b7c121402df0d0b00b7c336408ed016d835e805b60d92016d8234805b60966016d840b805b60e5a093a80b4c10a402d3063900b4c232402d30803026b4059611760165805a805960b2e01658260805961a0e01658085815f2016b042b005ac041c016b010f005ac1694016b0b57026c4025e01220097822f8025e08c20097802f8025e0e76009780a58025e0db20097834b8025e0012009780098025e0ef6009783bc8025e1262009783b38025e0ec6009783af8025e0eb6009783ab8025e0da2009783678025e0d7a009783648025e14c6009781cc8025e09820097825c8025e0912009782348025e099a009783d58025e070e009785e38025e0f360097840b8025e0f120097841e8025e012e00b5820b802d6127600b58139802d606be00b58259802d616f200b58035802d6074e04b4804bc1a5c012f0d05004bc0f04012f06cf004bc1b44012f0a63004bc0e64012f04d3004bc1304012f0445004bc017c012f073b004bc025c016b04d9005ac043c016b024d00a24025e0d92009783678025e0da20097834b8025e14c6009781cc8025e19c6009783aa8025e0eb2009783ae8025e0ec2009783b28025e10fe009786388025e00be0097839d8025e1a0a009781e08025e09a6009780c98025e0982009781018025e088a009783698025e16de009781d28025e08560097854c8025e09660097831b8025e028a009781278025e0eda0097849b8025e135a009781cf8025e016a009782628025e0d56009784ff8025e0c2e0097825e8025e08920097804b826a2028b06f300a2c086c0e010091822f8024608c20091802f802460e76009180a480246028e0091836c802460d2e009186828024607820091822280246001200918009802460ef6009183bc802460c5a009180488051607f6014581fa8051601de014580378051600f201648048c18b40123045f0048c11840123005f0048c1cec012301490048c051c012306d90048c1a5c01230d050048c0f04012304450048c0024012300130048c1dec012307790048c1ac4012306c10048c0244028b041700a2c01bc028b007900a2c051402d3016500b4c059c02d3047b00b4c1abc02d3051900b4c0e1c02d3027d054f4059e0da6016783678059e06fa016784d68059e073e016783568059e16f2016781d38137202cb015100b2c059402cf08bb00b3c047402cf0cdf009140596022e01658498805960ece016583b1805960ebe0165835e805960d9201658096805960436016581218059602a60165805d8059608ea016583de805960b0e016582c9805960a16016580c9805961b02016583fa8236a02a3063900a8c05440b9d0153810d8054e048601538379802ea02a3063900a8c232402a30cdf02934051600be01458369805160da201458358805160d82014581d28051614ba014581b28051606e6014585bc80516024a0145823d80516153e06ae8092c1af4024b06c90092c0e84024b035f0092c208c08d5009183168024608be009182308024600be0091839d802460292009180a3802460db20091834b802461a0a009181e080246088a00918004802460026009183bd802460ef2009180488049601de012580928051611760145808e80516074e014581be805161692014581cf8051616f2014581588051608ea01458080811da024b045f0092c1184024b01490092c051c024b06d90092c1de4024b012500a2c163c028b059700a2c07fc01f1) (ReplayFast.packedGroup 4 0x18c18b4006300910018c0024006300130018c1dec006307790018c1b4c006306d10018c1b3c006306b90018c1ac400630a0d0018c2dbc006303a50018c220c0063042b0018c2974006306830018c1a4c0063044b0018c0d9400630031003ec1cec00fb06fb003ec0e5c00fb0711003ec315400fb0a33003ec2a2c00fb0a5b003ec105c00fb02a5003ec112400fb005d003ec120400fb0919003ec163c00fb055d003ec168400fb0917003ec0ac400fb0087003ec2fcc00fb0525003ec00fc00fb003b003ec23641341005d820b80176088a005d83bc8017600ba007d82c3801f609d2007d80c6801f60c6e007d8562801f60436012e802ec105c00bb0445002ec1de400bb005d003ec063400fb0ac5003ec086c00fb0215003ec04bc00fb061d003ec18dc00fb04e3003ec317409d9005d820b801760ef2005d86848017608f6005d82cd8017609ea005d815880176010e005d831b801760a32005d8097801760076005d809e82b92006300130018c1dec006307790018c1b4c006306d10018c0e9400630a5d0018c0dcc006303650018c112c006300910018c2834006308830018c1a0c00630b6f0018c10ac006300090018c1b14006306b10018c1b04006304610018c10bc006306d90018c285c00630c550018c10e40063005d0018c00c400fb0417003ec01e400fb0b79003ec01dc00fb03a1003ec11ec00fb0a9f0357401de09c60077827c801de11920077827e801de03260077812782c6a00bb))
def a11 : List (Nat × Nat) := [(24,0x38a10007f83e41e60e10570104060019), (46,0xe283cc1e00e907083301800b605702a014209c03881b80d804101f00e0060010), (53,0xe285c42020f9079838419a0a903a01b808203e01b0084030010), (59,0x7e03cc1e00c005402700dc04f024810407c01c), (72,0xe283e41e60e105702a4082030), (90,0x3f81e609f02080fc05e018), (146,0x3cc1c20dd068033418a0a90500238038010), (162,0x300100071034013c09204101f00c005e020), (168,0x3f81f80f3078038419e0c0026010407a01e), (178,0x7f03cc1700ae02080fc050018), (179,0x4001fa0f9079838419e0cd062828003c01c), (180,0x1f80f307483601700a9050010407a018), (182,0x79833c19a0c806282a41400980420070030010), (183,0xf907983841980c80628130030010), (184,0x7142fc0fe07e03cc130080037013c07c018), (185,0x7142fc0fe07e03cc120080037013c07c010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b9827c806e6049a08f280b3c1b1402cf0b3b00b3c1dec02cf038100b3c1bec02cf09f900b3c18b402cf041100b3c1de402cf06b900b3c1ad402cf06bd00b3c1ac402cf06c900b3c1c4402cf03a700b3c0dc402cf0b2b00b3c2bd402cf06db00b3c059c0373041700dcc01bc0373007900dcc11b4037304dd00dcc098c14710167808b8059e0ef2016783808059e02ce01b982c7806e60b0e01b982c9806e619a6059680b3c090c02cf011700b3c1de402cf08bd00b3c066c02cf015300b3c166c02cf05cf00b3c146402cf063904854054e04860153810d8054e08c20153822f8054e12fa015380a68054e10ce00ba8093c00c4024f00090093c004c024f077b0093c1184024f042f0093c1b64024f01530093c105c024f006f0093c01e4024f018b0093c0df4024f01670093c049c037308bb00dcc048c037303a700dcc0e8416f1018b83588062e0d82018b83578062e08f6018b828c8062e0cb2018b832d8062e070e018b813e828e2024f01530093c01e4024f006f0093c105c024f045f0093c1184024f01490093c051c024f00310093c18b4024f04110093c0244024f00090093c004c024f077b0093c1de4024f018b0093c1a0c024f06870093c1a4c024f01b10093c2324024f094b0093c13f4024f048b0093c138c024f04df0093c049c0373019f00dcc13b40373024300dcc3284037304e900dac0824036b008704c9406c606fa01b181d0806c600fa01b185bc806c6074e046c80d7c1b64035f077b00d7c1de4035f015100d7c045c035f08bd00d7c04b4035f007700d7c090c035f007d00b94062e178e018b80a98062e00f2018b80378062e082e018b82178062e0062018b83168062e0122018b80048062e0026018b83bd8062e0ef2018b83688062e0d9e018b82308062e1a0a018b84418062e14c6018b82228062e0872018b80d38062e09d2018b80c58067a034f037d00d3c0e84034f018f00d3c2de4034f03a702364067e1192019f8093804b20317045f00c5c11840317014900c5c18b4031706d500c5c1b440317013500c5c04ec0317024300c5c066c0317000f00c5c294c03170ad500c5c106c0317008700c5c10640317062100c5c181c03170af300c5c103c031702ff00c5c067c031704ed00c5c1aa40ad10153836c8054e0062015383168054e0122015380098054e02a6018b80c58069e08b201a784c28069e16da01a782b88069e023a01a782c38069e0aaa01a7831a8069e0c0e01a780078069e025e01a7809d8069e193a01a7856a8069e0b3601a782228069e0d26094480c5c117c0317046100c5c051c031706d900c5c00c40317001300c5c1de40317018b00d3c1744034f011d00d3c161c034f0bfb00d3c173c034f020900d3c0924034f08a500d3c1c04034f024304764062e0062018b80488062e0012018b80098062e0ef6018b82308062e031601a7845d8069e074e01a780d3806be128a01af8349806be035601af82cb806be0216057c80d5c041c0357010f02d24069e117601a782208069e088a01a780d3806ae0d2601ab81f6806ae137601ab8158806ae08ea01ab8083826f2034f062d00d3c1044034f06d100d3c1b3c034f0a6300d3c10e4034f019900d3c164c034f059700d3c1524034f000f00d3c229c034f063906334066608560199808380666021e0199843d816920317015300c5c00c40317009100c5c00240317001300c5c1de40317045f00c5c066403170c5500c5c25140317043900c5c1a0c0317068500c5c1a1c0317069300c5c062c034f01a700d5c01f40357047500d5c120c0357048500d5c26f40357063900d5c08240357024900d5c1ffc0357024300b94069e02c601a783168069e119201a780978069e026a01a7809d8069e161201a785a88069e0c4201a782718069e09d201a7864e813b20317045f00c5c11840317014900c5c18b40317077900c5c065c0317007d00c5c23240317018b00d3c04bc034f054900d3c003c033d019985e38066602a60199822f8066608c2019980a480666085e01998018806660c5a0199804880666001201998009806660ef6019983bc806660da20199836780666088a019980cc8069e087201a780088069e141201a7860d8069e0d0601a783428069e033e01a780978069e0c7201a784648069e031e048280cfc090c033f019d00cfc2fa4033f059300cfc165c033f075d00cfc0924033f076100cfc344c033f076500cfc237410fd019d8121806760276019d80cd8067615aa019d8529806760c0e019d8043806760ad2019d84de8067605ea019d81e68067604ea0a1280cdc2fdc0337056100cdc158c0337075900cdc09240337020900cdc344c0eb90199822280666178e01998217806660c5a019983bd806660ef20199823080666032e019980c7806661192019980c480666031601998097806660bfa019982a480666026a0199800782ac2032f041100cbc120c032f048500cbc11c4032f063900cbc0924032f000f007a4063e070a018f835e8063e0d92018f83968063e1532018f840b8063e056e018f851b8063e06d2018f81f18332a0317062d00c5c1de4031708c900c5c04bc0317013500c5c090c0317018900c5c2d440317000f00c5c2fdc0317056100c5c158c0317075900c5c09240317020900c5c344c0eb9018984648062608220189827180626024e01898007803d202a7045f00a9c118402a7014900a9c051c02a706d900a9c10bc02a7003100a9c18b402a7009100a9c002402a7001300a9c1dec02a7077900a9c1b4c02a706cf00a9c1b1402a706c100a9c220c02a70a1700a9c1a0c02a7068700a9c1a4c02a70c5500a9c10e402a700ef00a9c26b402a705d100a9c047402a705cd00a9c161c02a7055500a9c082402a701e5007c403be0c5a00ef808b803be01de015380b18054e012e0153845d8054e023a0153808d8054e19be015380a88054e0246015380948054e026a0b50804bc045c012f0701004bc04d4012f0243004bc2d44012f00bb004bc0794012f0471004bc1554012f04e3003ec0adc1a71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1bb00e2c163c038b059700e2c093415fd01bd8380806f6025e01bd831b806f609fe01bd8126813e20377077900ddc22f40377044500ddc18b40377077b00ddc117c0377013700ddc04f40377021b00ddc06e4037705fd00ddc18dc03770aa500ddc101c037705f300ddc06ec037b01bd00e2c0174038b048100e2c1574038b05a100e2c0ac4038b008700e2c387c038b003b0572406f6117a01bd8498806f60ece01bd83b1806f60ebe01bd83ad806f60eae01bd8519806f6074e01bd81b8806f61c3e01bd851c806f611c601bd8240806f608e201bd86e8826f2037706bd00ddc1b2403770ac100ddc12040377055d00ddc16840377081700ddc28e40377090b00ddc0ac40a4901b9827a806e609fe) (ReplayFast.packedGroup 2 0x16782308059e0696016782228059e0d06016783bd8059e07020167837d8059e13f2016783698059e0d9e016780b3806ee169601bb852c806ee089201bb821e806ee074601bb80dd80716082e01c580378071600f201c5851980716074e04dc80ddc11140377062d00ddc1de4037701bd00ddc086c0377))))
def a12 : List (Nat × Nat) := [(62,0x1c20cd05e0274128091), (75,0x3f81f80f307803841800bc05402500d206402c015009e04c024810407c0300100064020008), (119,0x7f03f01e60f0070833c1800bc05b02b815009403201600a804f026012408a0410180080032010), (147,0x38a10007c83cc1c20ae0248104060019), (169,0x1c50a083f81f80f307802000dc068027813407c030), (179,0x7142000fe07983c01d20e106c03241800b905b02b815004101f00c0032010), (196,0x1fc0fc07982a013806802c012408203e0180080038019), (197,0x1e60e106783301900c5050013003c010), (199,0x10007983c41d20e106783341900c504e824410804f), (203,0x1fc0fc07982a012006802c012408203e0180080032010), (204,0x7f03cc1700ae054010407e02f), (205,0x7142fc0fe07e03cc15004f02080f805e028), (206,0xe285041fc0fc07983c419a0bc05b02a0148068027810407c03801800bc020008), (207,0x5001fc0fc079830013804101f00e006001c), (211,0x8003e41e60f1074838419e0cd064031414009d042013c03c010), (213,0x1fc0f305b010407e02f), (215,0xe283f81f80f3078038419a0c005e02a012804902080f80700300178078038010), (216,0x3e41e60e106783341780a004e825003c010), (218,0x1800ae04001fc09e04101f00f007003701800bc05200e), (220,0x5c01fc0f3078033013806c027810406001c), (222,0x5001fc0f3078030013804101f00e0060020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62d0048c0244024f04750093c1ef4024f058f0093c161c024f0d7d0093c09d4024f07550093c036c024f01930093c2a64024f04170093c0ed4024f0c110093c25b4024f0a670093c1014024f05fd0093c1124024f0ab10093c083c1585009186f18024616d20091833c80246084a0091836a802460da20091835e802460d92009180658024609020091848c802460b9a009186be8024604ea009186c080246082e00918608802460a4a009182028024604ae009184bb80246059a0091801d8024611b20091841d8024611fa009185b880246007e0091817f82a32006300130018c1dec006300910018c00c4024f042b0093c0174024f01670093c2714024f0693043d4017607ea005d850682dba00630031002ec024400bb0009002ec004c00bb077b002ec1de400bb005d0093c0714024f045d0093c0ff4024f03fb0093c0724024f0d050093c1cc4024f06fb0093c0e04024f012700bcc163c02f3058700bcc165c02f3054900bcc164c02f3018d00bcc07fc02f3062b00bcc18e402f301f304814049e0e620127837d8049e085e012782228049e0ef20127845e8049e024e017980bc8073e0c5601cf82ae8073e0aaa01cf80cd8073e048e086680bcc1c0402f3041700bcc05e4039f06370096407260ef201c98213807260d3201c9807780726117a04c080e2c0174038b003100e2c0244038b001300e2c1de4038b093100e2c1d9c038b076300e2c1d7c038b075b00e2c1d5c038b06bd00e2c1b24038b046100e2c117c038b0c8300e2c1304038b04b900e2c1224038b04bb00e2c1364038b07ab00e2c18ac038b020900e2c1e6c038b078900e2c03bc038b01bb00e2c1334038b06d900e2c053c038b073b00e2c27e4038b0cc300e2c0e5c038b083d00e2c134c038b08f700e2c3154038b024d00e2c130c038b044500e2c021c10d501bb822c806ee0da601bb8367806ee135a01bb85b6806ee0d0608828077c1de401df08ad0077c135c01df01710077c18e401df02430096401760062005d8048801760012005d8009801760ef6005d83bc801760da6005d8368801760d72005d83588017607ea005d850680176074a005d84418017614ba005d834180176084e005d834c801760d26005d82258017606ca005d8260801760976005d82698017608d2005d826180176010e005d8077801760e76005d837d80176072e005d862a801761466005d838880176056e005d802e806ee08920b4a8077c1b2401df0ce30077c1d5401df07590077c1d7401df07610077c122401df06bd0077c24c401df07670077c1d8c01df075f0077c1d6c01df07570077c12e401df07ab0077c1e6c01df07890077c130401df07790077c1b4c01df06cf0077c118401df045f0077c1b6401df014b0077c1e3401df0bc70077c2a6401df09ad0077c20f401df08c90077c135c01df024f04c9400c6012200318018803be07ea00ef8077806ee085601bb80b3806ee138a01bb8349821ea02cf01ab00b3c165c02cf010b02be403be006200ef81fa803be0d8a00ef8363803be07fa00ef853e803be073a00ef81fd803be08ba00ef8316803be012200ef8004803be002600ef83bd803be0ef200ef8230803be01de0167839d8059e13f20167837d8059e0702016780b3806ee082e01bb8037806ee00f201bb80bc806ee0e6601bb8341806ee0d0e01bb80cf806ee043601bb8121806ee035e01bb80dd8071608ea01c5845e805ca0377038100ddc1af4037706c900ddc205c0377089b00ddc29ac0377027100ddc2a1403770bcb00ddc28e4037703af00ddc25440377034901bd4067e033e01bb8096806ee10e601bb831c806ee023e01bb82d7806ee090601bb8293806ee04e201bb814c82f2a02f3073b00bcc1bec02f309f900bcc1dec02f3077900bcc118402f3044500bcc0d2c02f3017700bcc049c02f3058f00bcc161c02f3059700bcc07fc02a50177835e805de0d92017780cf805de025a0177831c805de023e01778241805de04e20177840b828e202cf001300b3c1dec02cf00ef00b3c1cec02cf038100b3c1bec02cf09f900b3c00c402cf03f500b3c1b1402cf06c700b3c0ff402cf0a7d00b3c0e7402cf03fb00b3c117402cf062d00b3c024402cf000900b3c1de402cf06bd00b3c1b2402cf046100b3c1c0402cf024300b3c059c02ef08bd00bbc066c02ef012700bbc05cc02ef044500bbc205c02ef073300bbc1cbc02ef068300bbc1a1c02ef017700bcc0adc02f3089b00bcc29ac02f3027100bcc2a1402f30bcb00bcc28e402f303af00bcc254402f3034901bd405de08be01778380805de0ef201778316805de0e760177837d805de02ce01778093805de0c8e0177845e805de04860177810d805de026e01778230805de1192017780d7805de0bfa017780dd805de029a0177805d805de0dbe017780bb805e602f20aa480ddc117c0377064700ddc1cec037706fb00ddc1dec0377077900ddc1b0403770ce500ddc1744037705cd00ddc173c0377059b00ddc21fc037701df00ddc06d4037701850635406be09ea01af80dc806be09fa01af80f9813e202cf058f00b3c161c02cf059700b3c334c0b25012781218049e04360127809e8049e0e760127837d8049e0ef6012783bc8049e0d820127845e8049e02a6012786728049e0ba2012782e68049e0b9e0127843f8049e17aa0127855f8049e03de012780be8049e02f60c8e8077c00c401df03f50077c0e7401df03fb0077c0ff401df062d0077c024401df00090077c004c01df077b0077c1de401df06c50077c1b0401df04610077c117c01df042f0077c1b6401df01470077c052401df0a170077c23e401df07330077c1a0c01df06870077c03bc024f04170093c01bc024f00790093c062c024f01af0093c06c409d100ef8064803be02be00ee8018c0244006300090018c004c0063077b0018c1b44006306cf0018c00c4024f012700b3c1cec02cf0cc300b3c0e5c02cf038100b3c2a5402cf08f700b3c315402cf016700ddc22ec037701ab00ddc0e9c0377047500ddc0ac41465) (ReplayFast.packedGroup 4 0x3d8048800f61906003d8018800f6084a003d8004800f60026003d83bd800f60ef2003d8498800f60ece003d83b1800f60ebe003d8368800f60d9e003d835e800f60d92003d8230800f608be003d86f1800f616d2003d834b800f600be003d8531800f60e76003d821c800f60db2003d80a5800f6028e003d80a4800f6024e003d8065800f608ea003d83de800f6092e003d8299800f60b0e003d82cb800f604ea003d83aa800f6178e003d86c0800f6170a003d83d4800f6102e003d8285800f6082e003d83a8800f61822003d80e6800f60f12003d8202800f604ae003d839f800f6103a003d801e820ea024f04390093c18b4024f06cf0093c1af4024f06c90093c1184024f04810093c1734024f02750093c2f1c024f0b850093c205c024f04170093c0ed4024f02b70093c3044024f0a930093c13e4024f04050093c045c024f05fd0093c2ac4024f0233005d40246006200918004802460026009183bd802460ef200918369802460da200918367802460d62009182308024608be009181fa80246141a009181d28024600ba009186f18024614ba0091834b8024600be009182258024606ca009181b58024606e6009186828024614c60091839d8024607320091836c80246028e009185f9802460122012782608049e019604d28048c10e4012304450048c2da401230de30048c1094012309310048c1d9c012307630048c1d7c012306bd0048c1b240123))
def a13 : List (Nat × Nat) := [(24,0x7141f20f307082b8082030), (30,0x38a10007c83cc1e00e1057010407c019), (46,0x3fc1f20f3070833c17c0ae), (72,0xe283fc1f20f307082b808203e), (119,0xe283f81f80f306002600dc04101f00e0060018), (179,0x1fc0f305b02b808203f), (187,0x14007f03f01e60d00678300140088042020008203e01c00c0038010), (207,0xa003f81f80f30708300178094040010407c0380180078038010), (215,0x5c01fc0fc07983c019809c027810406001c), (221,0x8003f41f20f3070833418a0a8)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d81c2800f6032e003d8550800f605d6003d80c7800f606c2003d80c4800f6149e003d820282d42003b062d000ec004c003b077b000ec0024003b0031000ec1de4003b06b1000ec1ae4003b06b5000ec2ffc003b06d3000ec1b3c003b06bd000ec1b04003b06c9000ec1184003b045f000ec00f4003b0883000ec1a0c003b0097000ec1cec003b09f9000ec1bec003b0397000ec0e04003b06f5000ec3154003b0445000ec0d2c003b003f000ec2d2c003b088f000ec2964003b0449000ec10f4003b03a3000ec0304003b097d000ec1e3c003b00c5000ec06f4003b0137000ec086c003b01b9000ec17f4003b0637000ec2a94003b0407000ec0074019701750065c032c01f30481007cc0b8c149d00cb802682b12018b04170062c01bc018b00790062c28cc018b03a7026e403060ba200c182e68030609ea00c181268030615fe00c1803c8030604360700801fc025c007f073b001fc1184007f0397001fc3154007f034b001fc1114007f0013001fc1dec007f0381001fc1bec007f09f9001fc00f4007f0883001fc1a4c007f0009001fc00c4007f0779001fc1ac4007f06b9001fc1ad4007f0bff001fc1b04007f06c9001fc117c007f0d17001fc045c007f0711001fc10fc007f03a7001fc00fc0183097d0060c05340183078f0060c02c4018302430060c054c0183004d005d402c60c5a00b18380802c6082e00b1803c805da007f0117001fc1744007f05cd001fc166c007f05cf001fc1464007f01ff001fc18e4007f006f001fc1ff4007f003f0058c04e40163021b0058c2b2c0163017d055f4025e007a009784418025e0d0e009783418025e0c5a009780098025e0ef6009780048025e0062009783bc8025e0da6009783678025e0d8a009783608025e08c2009782178025e0db20097850b8025e18aa0097821c8025e00ee009780dd8025e16960097852c8025e0ba2009782e68025e0892009781d18025e03fe009781268025e0326009784818025e0c6e04f4803bc117c00ef0461003bc052400ef0147003bc1b6400ef042f003bc004c00ef077b003bc002400ef0031003bc1de400ef06c9003bc345c00ef0091003bc058c00ef0097003bc105c00ef006f003bc01e400ef018b003bc06c400ef00770058c13fc016301ff027c400f60026003d83bd800f60012003d8018800f61906003d83bc800f60da2003d8367800f60d62003d8360800f608c2003d822f800f60d2e003d802f800f61a0a003d8531800f60e76003d8222800f60872003d836c800f60296003d80a3800f60292003d801e802c6016200c183578030608f600c184b0803060cb600c1813f80306070e00c181738293a016307790058c1dec016306d90058c117c016304610058c051c016301490058c02440163062d0058c1b4c016306cf0058c1af4016306c90058c2f1c016309ad0058c0e7c016306f50058c10a4016306ad0058c27fc016304490058c0d84016300b10060c0304018b04810062c1794018b04f90062c0b9c018b00790062c17f4018b0c110062c319c018b04050062c04d4156100c18360803060d6200c1835c803060d6a00c185ff803060f1e00c1812680306009a00c184a5803e20163062d0058c04b4016301350058c086c01630aff0058c1204016304f90058c0b9c01630b510058c101418210091831680246022e0091802e802460e02009180968024600de0150802ec1b0400bb06b1002ec1ae400bb06b5002ec2ffc00bb078f002ec086c00bb0243002ec02ec00bb0193002ec2afc009b06c70026c1b14009b01f90026c07ec009b01ff0026c1e44009b076f0026c17c40f0d003d8316800f60da6003d8367800f60d7a003d8364800f61a2e003d8040800f60016003d80ca800f6009a003d80c3800f61962003d80c0800f601f2003d8056800f615de003d82f2800f6135a003d80b5800f608520c668018c1b4c006306d10018c0fd4006303dd0018c0e9414b900098009800260ef60009836a800260da200098004800c60062003d8212800f6007a005d8215801760162005d802e8024608ea009182cb802461176009180b380246070e009180858024605620091813e802460d26009181818024610f60091851d80246059a0d04801ec00c4007b0425001ec0024007b0013001ec1dec007b06bd001ec1b24007b0461001ec117c007b0091001ec00f40183045d0060c0ff4018303fb0060c378c01830b690060c017c0183073b0060c1b64018301470060c0524018300c10062c18b4018b016f0062c2f1c018b00c50065c032c024f04750093c1304024f02750093c205c176d00c5835e803160d9200c582408031609a600c5813a80316102e0bb68060c2da4018304250060c1dec018307790060c1184018300c10062c11d4018b0be90062c163c018b05870062c165c018b05930062c09d4018b075d0062c07fc018b06390062c344c018b0b850062c090c018b0417009540306084a00c1806580306090200c1805d803060bc600c182e68030604ea00c18121803060c7200c185c280306082e06fe801ec0244007b0031001ec24c4007b0767001ec1d8c007b075f001ec1d6c007b06c9001ec320c007b003d0060c130401830ce30060c032c018300c50060c134c01830c6903dc400f60122003d8018800f6084a003d8004800f60026003d83bd800f60ef2003d8498800f60ece003d83b1800f60ebe003d835e800f60d92003d8230800f60c5a003d801e80306198600c18634803060e7600c1836c8030601820127823a8049e0f7a012785f48049e092e012782998049e0b0e012782cb8049e0a92012783aa8049e0eba012785e38049e0376012780668049e0f520127840b8049e0b26012782b28049e0ea2012784fe8049e0c72012781248049e16c20127820b8049e0896012780958049e04860d128060c10940183077b0060c1de4018304610060c22a4018300c50060c0304024f09850093c11c4024f05630093c1554024f0e210093c066c024f02750093c18e4024f02490093c090c024f0b850093c105c0dfd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11801e800460022009780d68025e18ce0097809d8025e045e009781218025a018303db0060c2a84018302eb0060c2d84018303610060c293c018309910060c1954018306610060c352c01830a0505254025e089e009782378025e0906009782428025e08e2009780b98025e15aa009781028025e040e009783118025e0c0e009786908025e0fde0097811182ba200c7046b0031c138c00c70b610031c2b5400c706070273400f6088a003d839d800f607b6003d8316800f6032e003d801e8018e16c20063809a8018e023e012e801fc0f6c007f0cc3001fc105c007f006f001fc01e4007f01a7001fc11ac007f04dd001fc0bac007f0b610031400f6088a003d835e800f60d92003d837a800f60e76) (ReplayFast.packedGroup 2 0x118009800460ef60011800480046006200118364800461a2e00118230800460d8e0011864180046003a001186618004618d2001181c280046178e0011835e800460dea0011806080046090a001182418004604920011831c8004608ce0011822f800460e76001180a480046028e0011836c80046089a00118316800460ef20011822280046007e))))
def a14 : List (Nat × Nat) := [(4,0x38a0f9079838415c041), (8,0xe284001f80f907983a41c20cd02080f8060019), (14,0x38a10007c83cc1e00e102080f8060019), (24,0x1fe0f9079838419e0af), (31,0x10007e03e41e60f1074838419e0cd06282bc10804f0208084032010), (38,0xe2e0fe07981c40de04f), (46,0x14107f03f01e60f004001a00c8054027812407c030), (49,0x25010007983c41dc0cd05402700d00380180070020008), (59,0x7141f80f907983c01c20bc05402500b004902080f8060019), (72,0xfe07e03cc1e00e106783000d006402a013c09804902080f8060019), (88,0x5001fc0fc079834019e0c0044021010004101f00c0032010), (96,0x2000f1075034019e0cd064031415e0a804c024411c084), (98,0x2000f307083601a00cf04e0104042019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4270035c1a6400d700ef0035c013409a5001d822f8007608c2001d837d800760e76001d80a480076028e001d835e800760026001d83bd800760012001d836480076178e001d837a8007606fa001d800a800760062001d80088007607f6001d868b8007607fa001d822e800760ef2001d834b800761a0a001d82228007600ba001d838080076082e001d800e801ae09a6006b8240801ae05ce0836800ec0044003b045d000ec004c003b0779000ec1dec003b0009000ec00c4003b045f000ec1184003b06fb000ec1cec003b0147000ec0524003b03fb000ec0ff4003b0697000ec3414003b0445000ec0174003b0015000ec0e74003b0701000ec105c003b0169000ec04b4003b0625000ec186c003b06c1000ec1ac4003b06b9000ec1ad4003b0bff000ec1e3c003b06c9000ec345c003b0193000ec0134003b006b055f400560026001583bd80056001200158018800560d92001580088005607f60015868b80056073a001581fe8005608ba001583bc800560d620015835c800560d6a001585ff800560d8e00158362800560d82001582308005608be0015831680056002a001d800e80246085e009181c08024600be0091803b8024612fa009180a6802460f1e009180488032e0e6600cb83418032e0d0e00cb8065803e6043600f98121803e6016200f9805d803e6009a00f9836f803e603e600f980f4803e60eda00f982b0803e60be200f980ef803e60f0e07908065c18b4019707010065c01bc0197007900cf402c60d8200b18358802c60d7200b1835a802c617fe00b184be802c60f1e00b18230802c608be00b180a6802c6048600b180a9802c6009a00ba8048c1b04012306b10048c1ae4012306b50048c2ffc0123097d0048c1e3c012304610048c117c0123014d0048c27e40123077b0048c1de4012304450048c0d2c012300b10048c090c012301530048c01340175007783bd801de0ef200778498801de089e00778360801de08be007782e6801de0ba2007785fd801de0b9e00778673801de0aaa0077843f801de0c7200778096801de043600778121801de00ee009183238024603be009186358024618a2009180f382c1a00ef0639003bc04b400ef0243003bc086c00ef0bfb003bc21fc00ef05d1003bc07fc00ef06d5003bc1b4c00ef06c1003bc2afc00ef0aff003bc05ec00ef01ef003bc232c00ef09b3003bc30d400ef0c6b003bc2fb400ef021f003bc1a7400ef02d1003bc166c00ef03230186400760ef6001d83bc800760d62001d835c800760d6a001d85ff80076089e001d83608007608c2001d822f800760e76001d8357800760db2001d80a3800760292001d8603800760b9a001d82e880076012e001d83c78007610fe001d845280076009a001d80c980076136e001d84da83142002b0011000ac0e74002b03fb000ac0ff4002b0013000ac1dec002b0009000ac00c4002b0779000ac1184002b045f000ac10cc002b06fb000ac1cec002b0147000ac0524002b0091000ac1114002b015f000ac1ccc002b0683000ac1a1c002b0697003b400460026001183bd80046001200118018800460ef2001182308004608be001186418004600220015849f8005609b2001583aa800560eb2001583ae800560ec2001583b28005610fe0015800a800761986001d8634800760e76001d825d800760db2001d80a4800760c56001d82668007611ba001d80dd803ba002b0013000ac1dec002b0009000ac00c4002b0c83000ac0044002b093f000ac1d54002b0759000ac1d74002b0761000ac1d94002b087f000ac17b4002b06c9000ac24c4002b0767000ac1d8c002b075f000ac1d6c002b0757000ac12e4002b07ab000ac1364002b0779000ac1b4c002b06d1000ac1b3c002b04d3000ac0134002b024d000ac0054003b001d0065c1334019706d90065c06340197073b0065c2a54019706830065c109c01970b4b0065c2964019704490065c0e8c019709030065c18dc12c9001d849f800760eaa001d83ac800760eba001d83b080076126a001d83b280076114a001d8498800760da6001d8363800760d72001d8230800760866001d80dd800761692001d81cf8007619ce001d834b80076098a001d84ff800760326001d8682800760892001d8222800760dc2001d84d580076048e001d8115800760452001d85678007617e2001d83c282252002b0013000ac1dec002b0009000ac00c4002b0c83000ac0044002b04d9000ac134c002b024d000ac1de4002b093f000ac1d54002b0759000ac1d74002b0761000ac1d94002b087f000ac17b4002b004d000ac1b24002b0931000ac1d9c002b0763000ac1d7c002b075b000ac1d5c002b04b9000ac1eac002b079b000ac1b44002b06cf000ac1af4002b06b1000ac1b04002b0461000ac345c002b00ef000ac05c4002b0d27000ac109c002b08ab000ac090c002b027f000ac0e1c002b0883000ac2a54002b0959000ac1c04002b02e7000ac1abc002b0417058a400460026001183bd80046001200118018800460ef200118498800460d7a001183648004608c20011822f800460c5a0011800e800461986001186348004607b60011839d800460db200118008800560376001584c2800560aaa001583c6800560ba20015829e80056094e001582b880056001e001583b0800560c6a00158303800560eba001583ac800560eaa001583d4800560ea2001583c480056012e001586338005602660015809d8005615aa001582228005602b6001584c080056002a0d2a804bc105c012f0081004bc01bc03150011822f8004608c20011800e8004619860011839d80046029200118004800460026001183bd8004607b60011831680046006200118358800460d8200118364800461a2e0011801e8004604fe00118175800461302001180088025e0d5e0097832c8025e0cb60c10801ec1de4007b06bd001ec1b24007b0d2f001ec120c007b0485001ec1d54007b0639001ec0924007b0759001ec1d74007b012d001ec1d84007b0243001ec1d94007b0173001ec237410fd) (ReplayFast.packedGroup 3 0x3fb0048c1b2401230d170048c00540123001d0048c01ac0123073b0048c017c012300770048c25f40123078f0048c11840123045f0048c0534012309f90048c0e74012307790048c00f4012300910065c090c019700b10065c02ec019704450065c0134019707330065c1a6401dd0091838080246025a0091820b8024611920091808f8024605c6089a803bc01dc0123062b02aa401ae08c2006b8217801ae0db2016e800ec0054003b0011000ec0e74003b03fb000ec0ff4003b0013000ec1dec003b0009000ec00c4003b0779000ec1ac4003b06b9000ec1ad4003b0bff000ec1b14003b06c1000ec1184003b045f000ec1bec003b073b000ec0524003b078f000ec007400d70a170035c1ccc00d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9184be802460f1e009180488032e084e00cb830a8032e0c3600cb83158032e1a0a00cb82ae8032e097600cb82b08032e088a00cb80c68032e009a00cb86868032e03e600cb855f8032e038200cb811882192012306c10048c1ac4012306b90048c1ad401230bff0048c004c012300090048c1dec012300310048c00440123045d0048c0ff40123) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11835a8004617fe00118360800460d92001182308004600220015822e8005607fa001581fd800561a2e0015800a80076003a00778035801de0e760077802f801de00ee) (ReplayFast.packedGroup 0 0x460026001183bd80046001200118018800460ef200118358800460d72))))))
def a15 : List (Nat × Nat) := [(8,0x7141f20f3070810407c030), (30,0xe283f81f80f306002400c804101f00e0060010), (53,0xe283e41e60e10660124030010), (75,0x1e60e106783301900c50260104042019), (88,0xe285041fc0fc07983c0100068027813407c030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa10035c09fc00d70ca5049940076001e001d8009800760ef6001d8004800760062001d8364800761a2e001d8008800760856001d83bc80076024e001d835e8007608c2001d808b80076012e001d80a68007600d6001d8682800760e76001d8222800760696001d84fc80076072e001d81c08007600be001d837a80076007e001d800e8032e043600cb810b8032e0196010980828042602160109808880426021201378315804de0976013786838152a021301510084c1af4021306c90084c1bd40213005f0084c0e04021303970084c00c402130d170084c04dc021301290084c105c02130a3b0084c28e4021302e30084c101c0213010900a9c32e402a70a2b00a9c230402a7093d00a9c1a2c02a70c3700a9c225c02a703a70288404261262010983b3804260ec6010983af804260eb60109849f8042609ae0109861d81332019705630065c18ac0195003f82f2800fe007e0109808583402012f0013004bc1dec012f0009004bc00c4012f0117004bc003c012f06c9004bc345c012f0011004bc1de4012f0127004bc1af4012f0461004bc1044012f062d004bc025c0213073b0084c27e4021303970084c1bd40213003f0084c00740213021b0084c056c021306930084c03e40213010900a9c041402a7010b00a9c044402a705a300a9c054c02d300790669404260bd2010982d2804260c720109807f80426021201698094805a60b6201698294805a6199e094a80adc086c02b706bd00adc1b2402b706f500adc017c02b7038100adc18b402b7041100adc00c402b70d1700adc10ac02b706d500adc1b4402b70d0500adc111402b7034b00adc0d1c02b700cb00adc041402b7010b00adc044402b7013700adc054402b7012900adc105c02b7007900adc28ec02b70a3900adc054c02b7030100adc0c0c02b7080500adc0a2402b702dd00adc0e9c02b706db00adc19b406f5015382768054e0a1e015386678166202a3063900a8c232402a3052700a8c333c0b5d0137836a804de0da201378364804de08f601378241804de08ee013784de804de08da01378669804de060201378144804de074e0137820b804de0de20a1e8065c086c019704850065c1dbc019705e90065c1744019705630065c31c4019706390065c07cc0197087f0065c04a4019707650065c105c019707610065c28ec0197075d0065c0b8c019707590065c222411b5003f8215800fe0daa003f8368800fe0d92003f82f2800fe0902003f8048800fe020a003f8085800fe0d26003f8180800fe0606003f8402800fe0b5a003f8332800fe074e003f8158800fe0de20a1e800ec01340195000f80098003e0ef6000f80048003e0062000f83648003e1a2e000f80088003e0856000f83bc8003e1262000f83b38003e0ec6000f83af8003e0d8e000f835e8003e0d82000f82308003e0df6000f85e38003e06fa000f839d8003e0dea000f800e8003e07fa000f86348003e1906000f80608003e1a5e000f82418003e090a000f82348003e08e2000f83aa8003e0c72000f81248003e0216000f83168003e001e003f83df800fe11ee003f862b800fe0872003f8222800fe007e01378453804a2003b06bd000ec004c003b077b000ec0024003b06c9000ec2f1c003b06f5000ec1bec003b073b000ec0df4003b0031000ec345c003b0011000ec1de4003b0127000ec1184003b0117000ec0074026f014d009bc3414026f0445009bc1cc4026f013700a8c04bc02a3021b00a8c04e402a300770240405360d32014d83498053609b2014d80858130a026f037d009bc00c4026f06c9009bc345c026f041d009bc1a5c026f0015009bc04bc026f013700a6c04a4029b062500a6c04e4029b048500a6c341c13790139835e804e60d9201398173804e605760b14809bc1a5c026f041d009bc0df4026f0031009bc1b24026f0417009bc0184026f0135009bc1214026f046d009bc0414026f010b009bc341c026f0cdb02cc404d60d7a01358364804d605ce0b148097c10ac025f06d50097c1b44025f04d90097c042c025f04c30097c0af40605012783588049e0d720127835a8049e17fe012783608049e0bda012783c78049e10fe0c048065c032c024f04450093c1cbc024f00f90093c1b7c024f01f30093c17a4024f010b02d1403e60ba200f980858166a0197042b0065c1b54019706d30065c2bfc019708670065c1744019705cf0065c0414019708cb0065c169c0197069d0065c0b440619009783bd8025e0ef2009783588025e0d720097835a8025e17fe009783608025e08c20097822f8025e085e0097836c8025e0292009783578025e0b9a009782e88025e012e00cb823d8032e0f1e00cb832c8032e0cb600cb80c98032e009a00cb86668032e04fe00cb81c38032e147200cb815b813d2003b0013000ec1dec003b0009000ec00c4003b0117000ec1b24003b0d17000ec18b4003b0011000ec1de4003b06b1000ec1ae4003b06b5000ec2ffc003b06c5000ec1b04003b0461000ec117c003b06fb000ec2f1c003b073b000ec0524003b078f000ec007401970a170065c3414019706830065c1a1c019706930065c03e4019700910065c032c024f01290093c18e4024f08c90093c01f4090500cb810d8032e0196012780af801da01f30693007cc1a1c01f30683007cc104401f30417007cc01bc01f30079007cc06c401f3094b007cc042c09d900cb80268032e032600cb84988032e0ece00cb83b18032e0ebe00cb83ad8032e026a00cb810d8032e00ee00cb84078032e02c600cb82388032e0f7200cb85a88032e00fa096c8048c17940123010b02d0400760062001d808b800760d92001d868b800760c5a001d8215800760d2e001d868280076088a001d800a80076003a009180948024604360091803b802461a0605e4803bc064c00ef004d055f400760d7a001d8364800760dea001d81be80076082e001d80378007600f2001d8092800760e2e001d81d38007606de001d82368007605ce081e800ac18bc002b0639000ac047c002b05af000ac0b8419e9) (ReplayFast.packedGroup 3 0x11000ec10ac003b0779000ec049c003b06d3000ec1b3c003b0461000ec117c003b06fb000ec06ec003b09ad000ec2d24003b039f000ec2db4003b073b000ec1a5c003b06ad000ec27fc003b0d05000ec04bc003b0449000ec1114003b062d000ec007400d705e50035c16c400d7094b0035c13fc00d7004d0035c029400d700ff0035c17f400d7020f0035c1cf400d7040f0581400761a06001d80828007603fe001d80c98007609de001d803c83332001f00110007c10ac001f00130007c1dec001f00090007c00c4001f04230007c24c4001f06c90007c345c001f000f000ec007400d703fd0035c330c00d703db0035c1cec00d706d90035c1e3400d705d10035c11ec00d707610035c041400d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b8008801ae0856006b8009801ae0ef6006b8004801ae0062006b836a801ae0da6006b8368801ae0d9e006b8230801ae0ba2006b836c801ae0e76006b81cb801ae152a006b847b801ae0d06006b82d2801ae111e006b807f801ae0b62006b816880c32003b0013000ec1dec003b0009000ec00c4003b000f000ec0fec003b0c83000ec1164003b) (ReplayFast.packedGroup 0 0x1ae003a006b8007801ae07f6))))
def a16 : List (Nat × Nat) := [(7,0x7141f80f90798384082030), (10,0x3f01e60cd05782a408203d), (14,0x7141f20f30708334082030), (31,0x7f03e41e60f0070833c11c084038010407e010), (53,0xe283e41e60f007081f8082030), (59,0xe2e17007f03cc100071034013c092030), (72,0x3f81e60f005b01c008203f), (124,0x3f81e60cc05b013008203f), (147,0x1c5838a0f3), (151,0xfe07982e015e0a904c010407e018), (154,0x79834019a0af054828012208e), (156,0xf3070834019a0af054826412208e), (166,0x3f81f20f305c810407e018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4170095403360ef600cd81c080336084a00cd83bc80336024e00cd8498803360ece00cd83b1803360ebe00cd83ad803360d7a00cd83648033601ae00cd802680336101a00cd82b1803360a5a00cd82b0803360f7200cd85fb803361b8600cd831c803360f5200cd83ac80336082e00cd815d8033612d200cd83ae803360c5a00cd8689803360486012a8035c1ac400d706c10035c118400d7073b0035c1abc00d706d90035c196400d7065b0035c11ec00d7027f0608400760026001d83bd800760012001d8018800760d92001d868b80076001e001d8212800761262001d83b3800760ec6001d83af800760d7a001d8362800760d82001d8230800760df6001d85e3800760dea001d803580076003a00cd801f8033601a600cd806b80336012e00cd850b803360ac600cd85fb803361a0a00cd8085803360d2607be804bc10ac012f06bd004bc1b24012f0697004bc025c019b01050066c042c019b01110066c1fe4019b0cf50066c11dc019b0d8102884025e0d7a009783648025e090a009782bd8025e19ea009786c08025e0b6200978081814a200d706bd0035c1b2400d706f50035c0df400d704250035c00c400d706c70035c0ff400d70c690035c2f3400d70c830035c0f3400d700c10035c11c400d700cd0239400760d7a001d8009800760ef6001d8004800760d92001d85e3800760dea001d81be800760df6001d8018800761a2e001d80078007600d6001d8037800761a0a001d800e8025e0e62009782408025e027204d28037c1a6400df06970712400760df6001d839d800760026001d83bc800760326001d83bd800760012001d801880076024e001d802680076001e001d806b8007601a6001d8035800760d92001d868b8007606fa001d835e80076178e001d837a800760d62001d822f8007608c2001d80a38007617e6001d800880076022e001d80a5800761262001d83b3800760ec6001d83af800760eb6001d868280076088a001d839880076002a001d8037800760212001d800e8025e15860097807b8025e046e009782248025e012e0121820b80486026a012186978048619d204768084c00540213045f0084c1184021306fb0084c1cec0213014b0084c1af40213077b0084c1b2402130bc70084c1bd40213037d0084c1de4021302130084c091c021300970084c05cc02130417009a403de0ef200f783bd803de06fa00f7835e803de0d9200f785e3803de0dea00f78037803de002a00f7837d803de0e7600f780c9803de024e00f78026803de01a600f7822f803de08c200f780a4803de029600f78212803de126200f783b3803de0ec600f783af803de0eb600f783ab803de0daa00f78368803de089e00f78360803de003a00f78561803de046e00f7811f803de048200f78224803de012e00f7820b803de024200f7809a803de1a5e00f78237803de08ce00f78241803de08d200f78239803de0eaa00f783d5803de044a00f780f3803de0cf200f783ac803de0ea600f783ae803de0f1600f783b0803de0eca00f7843f803de18a200f78065803de137a00f78391803de057a00f78143803de19ba00f78181803de104a00f7816f829ba0197099d0065c2714019706110065c2f4c0197021f0065c03dc01970bd10065c17ec12850097836a8025e0da2009780958025e0ffe0097804b8032e0e4600cb815e8032e081e00cb81818032e065600cb80658042602720109825e8042612b60109812b82d8a019709310065c1d9c019707630065c1d7c0197075b0065c1d5c0197046d0065c238c019701cd05654025e11560097809c826f200df021b0037c090c0039006b8009801ae0ef2006b8004801ae0ef6006b8018801ae001e006b8364801ae1a2e006b81be801ae0df6006b839d801ae0d7a006b85e3801ae0dea006b8358801ae08be006b8230801ae028e006b85f9801ae0022006b808b801ae0292006b8212801ae00d6006f8682801be0d06006f8342801be0d0e006f8349801be0d2e006f8711801be1c4e006f867c801be083e006f8168801be00de009782f18025e0176009782d08025e0b5a0097831c8025e044a009781208025e0c2200f68037c203400df00d70037c01f400df05610037c153400df04e30037c152c00df08c90037c089400df00790037c184400df07ff0037c04fc01ed006b8316801ae022e006b822f801ae08c2006b837d801ae0e76006b80a4801ae028e006b835e801ae0ef6006b8364801ae178e006b837a801ae06fa006b83bc801ae088a006b8398801ae002a006b8035801be0256006f810d801be0486006f805d800760df6001d839d80076084a001d821180076024e001d806980076009a001d80c9800761586001d822480076003a006f8668801be0ec2006f8689801be0eca006f83b6801be18e2087e8035c0df400d704170035c01bc00d700790035c04d400d701250035c1c5c00d703a7023640076024e001d8026800760d7a001d83648007608c2001d80b980076026a001d815880076003a006b833c801ae04ea006b8608801ae14de006b8169825da003b0579000ec2e040a1100118212800460d7a00118364800460bca001183b780046090a001180698004601ae00118638800460af6001182b1800461afa0011813a800460d2e0011867a800461b020011809c80046082e0011815b800461822001182d8800460a520011826c8004609fe0011812b8004611b20011847a8004612b605a48007c004c001f077b0007c0024001f00310007c0044001f000f000ec007400d7006b004bc330c012f073b004bc025c019706d90065c04140ba1006b800e801ae001e006b81fd801ae0022006b8215801ae0026006b83bd801ae0012006b8018801ae0daa006b8369801ae0da2006b8367801ae08c2006b80358032e020a00cb80858032e012e00cb81cb8032e152a00cb847b8032e0d0600cb82cc8032e111e00cb816880c32012f06b1004bc1b04012f0461004bc1cec012f0975004bc1abc012f06d9004bc197c012f00f9004bc169c012f0693004bc1a841051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x75d0068c073401a308f50068c0bfc17d500cd80698033601b600cd802680336032600cd825e8033609ce00cd8561803360c5a00cd803c803360436090c805dc0364017700d102bb40076001e001d8212800760026001d83bd800760012001d8018800760d7a001d8364800761a2e001d800e802ee00d600bb84fc802ee198600bb81c0802ee00be00bb837a802ee1c4600bb8713802ee017600cd801f8033601ae00cd8406803360ac600cd86e180336022200cd81588140201770e23005dc389c01770117005dc1dec01770381005dc109401770779005dc1af4017706c9005dc03340177055d005dc246c01770917005dc178c017700bb007bc120401ef062b007bc18e401ef0243007bc370c01ef) (ReplayFast.packedGroup 2 0x8c02ec002306970008c3414002304450008c1094002306d50008c1b44002300110066c033401a309190068c120401a304d30068c16b401a304f90068c21fc01a301350068c304401a300790068c1d9401a302b10068c095c01a302cd0068c1d8401a305250068c23f401a3))))
def a17 : List (Nat × Nat) := [(7,0x38a0f90798384082030), (8,0x71736183f81f20f307803841a00cd06002e815e0ac054827013008e04601b009e04902080f8078031), (14,0x38a0fc07c83cc1c2041), (53,0x1c5079838419e0cc06402c015e010), (55,0x3e41e60f005c8104062018), (75,0x7f03e41e60e106682c015e0a902080fc058010), (93,0x1e60f00560104062011), (101,0x5540e284e826c07f03d019c07c03c01d80e006e004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc580628036e10fa00db83448036e0d1600db834f8036e01ae00db81808036e060600db848e8036e01b200db81d58036e16ae00db83788036e150e0a1e806cc1a5c01b306d1006cc1b3c01b300d1006cc28a401b300d9006dc298401b70293053a403660d2e00d981f580366059a0a2a806bc108401af057d006bc168c01af04ed006bc080c01af01f5006bc006c124500c5831a80316001200c5801f80316003a00c582158031616de00c581fb8031608be00c5837d803160e7600c5823080316029200c580a5803160ef200c5801780316012e00c58094803160c5a00c5831280316018a00d7806a8035e16ae00d782608035e020204c4806ac15f401ab010102cc403160d9e00c5831a80316001200c5801f80316003a00c582158031616de00c581fb8031608be00c5837d803160e7600c5823080316029200c580a5803160ef200c5801780316012e00c58094803160c3600c583d1803160e9e00c583a6803160e9600c58312803160c3200c5830980316081600c582108031614d200c583bd80316019a00c583cb80316034a00c5834b80316178e00c5836a803160da200c5835e803160d9200c580688031601a600c5818080316060600c5814380316164e00c5836d80316069e00c580628035614c200d5814780356052200d58149803560f4a00d5853a803560f6a00d58344803560e8600d583e4803560f9a00d583e88035601aa00d780b18035e02ae00d783cc8035e0f4e00d783db8035e0e8a00d783e58035e0f9e00d783e98035e0fae00d783a38035e0fba00d783ec8035e0e9200d781b18035e02fe07c0806ac108401ab06c7006ac2cdc01ab06fb006ac1cec01ab01a5006ac102c01ab045f006ac118401ab0149006ac1ae401ab000f006ac1f0c01ab020d006ac1d2401ab09f7006ac2e5c01ab0159006ac101c01ab07d5006ac29c401ab07db006ac2cb401ab0357054240316084200c5836380316166e00c580d2803160d2e00c582228031607d600c5816480316059a00c5800780316018a00d581068035614e200d5820382e5a01a7011b0287403460c4a00d18402822aa019b03710066c0dcc12a900c5835c80316165a00c5833a80316127200c58151828aa012f01a5004bc102c012f0133004bc086c012f09f7004bc058c001d001d800480076007e001d8205800760d2e001d822f8007608c2001d837d800760e76001d80a480076028e001d80a580076003a009783bc8025e0ef6009780178025e012e00c5803280316010200c5804280316129a00c58268803160aea00c5833a803160d5200c5833c820a200cb01a50032c1c0400cb00650062c04cc018b01db0062c228c018b01830062c2ad4018b016105714025e034a009782058025e00e60097820b8025e0102009780428025e129a009780098025e09a2009782c68025e0bbe0097833a8025e18fe009786ce816aa00e7002f0039c069400e7044f0039c1c0400e700650039c04cc00e701f90039c080c00e701fb0039c31dc00e70c790039c125c00e7053303f640076007e001d839d80076034a001d834b800760d6a001d8358800761686001d81fb800760872001d852b80076128a001d85b780076088a001d819880076062e001d8190800760636001d8197800760026001d800e801ce00be0073808f8013a00bf06c7002fc1b1400bf06c1002fc19e400bf0bd7002fc20a400bf0b35002fc0a5400bf0655002fc2ccc1435004f80098013e0aea004f846d8013e0a12004f82b48013e0eb2004f83128013e0eba004f83928013e0ec2004f80ed8013e0eca004f844982b8a007f0de7001fc09440bbd001d831a80076001e001d810d80076042e001d800881c92002700850009c01cc0a4100118498800460ece001183b1800460ebe0011830b800460c4a001185fe800460b46001186d381662001f0abf0007c1fd4001f088102c9400260026000983bd800260012000f800780046084a0011800e8004607f600118008800fe007e004f86618013e18d2004f839d8013e00d6004f836c8013e01aa0554801fc0044007f0013001fc1dec007f0009001fc00c4007f001d001fc0fec007f0c83001fc003c007f0425001fc1de4007f06d3001fc1b44007f06cf001fc1af4007f06c9001fc1184007f045f001fc00fc009f09190027c1504009f04a90027c1734009f04d30027c21fc009f06d90027c053c009f07650027c301c009f073b0027c1d84009f06f50027c0e5c009f03810027c017c009f0a950027c1d74009f0c550027c23dc009f0e230027c389c009f055d0027c1a0c009f07590027c0d2c009f0beb0027c0354009f0a590027c1d54009f04810027c0e8c009f07a90027c370c009f0c110027c0314009f096d0027c1d44009f02b10027c0994009f06370027c1e24009f05250027c1e0c009f004f0470400fe0022003f8009800fe0ef6003f8004800fe0062003f800e800fe07f6003f8641800fe001e003f8212800fe0ef2003f8093800fe1262003f83b3800fe0ec6003f83af800fe0eb6003f8369800fe0da2003f8367800fe0d7a003f8364800fe08c2003f806c800fe01a6003f806d800fe01ae003f8026800fe00d6003f84fc800fe072e003f81c0800fe00be003f854a800fe0dea003f862a800fe1c4e003f8712800fe101a003f82aa800fe0a5a003f83dc800fe0d06003f85a5800fe088a003f81a5800fe1b86003f80c6800fe0f52003f852c800fe0892003f8608800fe056e003f8158800fe1586003f84b5800fe087a003f8203800fe0a02003f8108800fe0c6e0bac8008c004c0023077b0008c0024002300310008c0074002303fb0008c320c002304590008c003c002304250008c1de4002301270008c1b4c002306cf0008c1af4002306b10008c1b24002304610008c117c002306fb0008c2f1c0023037d0008c06ec002309ad0008c2d240023039f0008c2db40023073b0008c1bd4002304290008c1aac002306ad0008c27fc002301470008c1124002303610008c2fcc002300bb0008c0044007f003f004bc034c012d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b834e8016e0e6a005b83d48016e12da005b80948016e0616005b83a88016e037e005b830c8016e0826005b83c48016e154e005b802d833c201ef0625007bc041c01ef0129007bc18e40b2500d3808d8034e01a600f780838142a01b7042b006dc105c01b70081006dc021401b70013006dc163401b704d1006dc0eac01b70107006dc040401b70bc3051240316003a00c582158031616de00c581fb80316081600c582108031614d200c5831a803160ef200c583bd80316019a00c5822f8031608c200c5837d803160e7600c580a580316005e00c5800480316007e00c580d2803160d2e00c5820e80316029200c585e3803160daa00c58368803160d9200c5804b80316025200c5830b803160c4a) (ReplayFast.packedGroup 2 0x16e0856005b80d28016e1262005b83b38016e0ec6005b83af8016e0daa005b83698016e0d7a005b83648016e01a6005b81d58016e12aa005b82258016e1872005b807b8016e0ad2005b82cf8016e0afa005b83df8016e0b46005b829a8016e0936005b806a8016e0202005b83aa8016e0c72))))
def a18 : List (Nat × Nat) := [(4,0x1c507c83cc1c2041), (7,0x17007e03cc1e00ae04001c40d0064028010406002d), (8,0x2580fc07982e816c0ae038810407202d), (9,0x1e60e004f0104042011), (14,0x38a0ff07e03e41e60f006682b815207102080f8060011), (31,0x3f01e60f007002040e2041), (39,0x3cc1c00b6056027810007102c01500a004101f00f0058011), (45,0x7f83f01e60e0067830016c0ae04001c409e049022810407e030016008002200e), (47,0xfc07983c01b20bc05d02e016c0b005702b4152099), (50,0x79838019e0c004001c40c804f024811408203e018008002200e), (57,0x79830015c080038819009e049022810407c0300168080022004), (75,0xa083f01e60f005702000e20640248114082030016808002200e), (98,0x7141fe0fc07c83cc1e00cd05702a40e204101800b4040011), (102,0x1fe0f306782f811e04f), (104,0x3cc17c0b804f0260082039), (105,0x1e60b6057027808203f), (106,0x3cc1740b6057010407e036), (107,0x7e03cc1e00b60570270100071028013c07803601800b4048011), (108,0x10107c83cc1c00c005f02c01520a7052027813809704a0240082039), (109,0x7141fe0f3070033c15c08e02080fc042011), (123,0x5001f80f306002b810004101f80dc060020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f83128013e138a004f837d8013e0e76004f80d28013e0d2e004f80a38013e0d8e004f835a8013e0d8a004f83928013e0266004f810d8013e012e004f82048013e1252004f838f8013e0cd2004f832a8013e0cce004f83318013e0146004f80858013e167a004f839b8013e16e6004f859a8013e009e0111819e8044606760111851e8044607d60a768027c1a5c009f06d10027c1b3c009f09450027c298c009f04450027c10e4009f06e10027c013c022304490088c1a8c022302ed0088c19e41421010b834b8042e0e56010b85b38042e119a010b819d8042e088a010b850d8042e157e010b833c8042e0af6010b810081592014706970051c0cc4014703330051c0cd401470a1b0051c2d9c0147068d052a4025e034a0097855a8025e172e009780b08025e02c6009782038025e009e009783708025e08920a00800dc1b240037001d000dc345c00370009000dc00fc003706fb000dc1cec003701a5000dc1a5c0037045f000dc118400370149000dc052c00370bc7000dc1b54003706d1000dc18d40037001b004bc23ec012f00970051c1c94014706250051c18b40147010b0051c0c6401470b570051c0c0c014704d90051c1304014704d70051c133c0147041b0051c0824014701f50051c00bc10d1009780d28025e04360097804b8028e005e00a382ec8028e0bae00a385bf8162200370635000dc1b240037001d000dc345c00370009000dc00fc003706fb000dc1cec003701a5000dc1a5c0037045f000dc118400370149000dc052c00370bc7000dc24c400370767000dc1d8c0037075f000dc1d6c00370757000dc1b54003706d1000dc1af400370465000dc006c014700a30088c1c94022306250088c18b40223010b0088c0c6402230b570088c0c0c022304d90088c1304022304d70088c12e4022304890088c106c022302010088c07d4022307ab0088c21a40223079b0088c1e241919010b80d28042e0816010b84988042e0ece010b83b18042e0ebe010b835e8042e0d92010b82d28042e0afa010b83df8042e0b46010b829a8042e0936010b83aa8042e16fe010b83d48042e041a010b83a88042e0f1200ae8051c1b14014706c70051c29f4014706c90051c345c0147003f0051c1cec014701a50051c076c0147021b0051c04440147000f0051c10fc0147015f0051c2b8c0147058d0051c177c01470b7f02f04006e0d92001b800e8006e1a2e001b82308006e08be001b82328006e0c6a001b83628006e0d8e001b853e8006e0012001b801f8006e0df6001b839d8006e034a001b82058006e0d2e001b80a48006e178e001b836a8006e0da2001b835e8006e1026001b80858006e0222001b83928006e0c2e001b83128006e022e001b80688006e0602001b81818006e01b2001b81438006e0836001b84948006e0db6001b82048006e0cd6001b83378006e109a001b80518006e001e001b81068006e043a001b84fb8006e172e001b80b08006e003601088051c0694014701630051c057c01470ab50051c028c023700b3008dc074402370109008dc348c0237020b008dc07d402370ae502c94045e034a011782058045e0b4a011782878045e0b3e011782be8045e0b46011781008045e0396011780168045e03ea011785bf8045e0dfa011781068045e02c209f68088c00fc0223073b0088c0694022306970088c1b44022306cf0088c1ad4022306c50088c1ac40223021b0088c025c0223000f0088c1024022304450088c24a4022308cd0088c29940223071f0088c19a402230a570088c0cec02230259053b4042e003a010b80048042e1026010b83648042e1a2e010b82308042e08be010b82328042e0c6a010b83628042e0d8e010b853e8042e007e010b837d8042e0e76010b80d28042e0d2e010b80a48042e178e010b83688042e0d9e010b835e8042e0666010b819a8042e065e010b85b38042e128a010b85318042e0822010b82228042e0872010b80078042e0436010b81068042e043a010b83928042e0c4a010b80628042e01b2010b84948042e0812010b85cb8042e080e010b800d8042e0212010b833a8042e173a010b85418042e0cde06da8084c13fc021304dd0084c271c09ed00d9835a803660d8a00d9838f803660cd200d9814382d92018b05a50062c143c018b09c702cf400760012001d801f800760df6001d839d80076034a001d834b8007608be001d8230800760296001d800e80316085600c585b78031607ee00c583bc803160ef600c5801780316019a00c5806d80316018a00d9802d80366138a00d9806c80426082a010981d58042616ae010984aa804260e5601098225804260e660109822280426157e0109810680426043a0109864380426156a010982608042609a20109826b8042602c20109808080426134e0d0e806cc271401b3045f006cc118401b306fb006cc1cec01b3014b006cc1de401b3002f006cc10ac01b30697006cc201401b30105006cc19e401b300d90084c10a4021309390464403660d9200d9834b80366138a00d9836a803660da200d9818180366058200d9835e80366104a00d9833c80366100a00d9822f80366001200d9837d803660e7600d9823080366029200d983bc803660ef600d9808180366178e00d9836d80366069e00d98180803660f2e00d983a080366081600d98367803660d7200d98094803660c2600d9830b803660c3600d983d1803660e9e00d983a680366021200d98345803660d5200d9806c8042e05b6010b834e8042e165a0a708084c1b24021302c10084c1af4021308250084c19e4021306fb0084c2c9c0213073b0084c0694021306970084c1b54021304610084c117c021308f10084c0a3c0213028d0084c1ccc021307b30084c1114021302cb0084c1f1402130a130084c1f24021304490084c0d64021307cd0084c2bfc021307d10084c083402130ab50084c0584021301590084c1f1c021307db03ea404160aca0105808681422020701a50081c04cc020701db0081c30e402070ab50081c228c020701830081c058415c5) (ReplayFast.packedGroup 3 0x6a3008bc0bb4022f0679008bc2804022f0341008bc2454022f0825008bc0fac022f0283008bc096416f90111834b804460e56011185b380446119a0111819c80446088a0111855f804460dc2011182248044602160111833c8044616ba01118408820a20217057b0085c08040ac90097801f8025e0d2e009783688025e0d9e009781988025e066a009781978025e062a009785b38025e128a009785318025e088a0097802f8025e157e009782bd8025e040205648027c1b24009f0d170027c1bec009f00090027c1184009f045f0027c23ec009f08130027c1194009f004f004bc2324012f011f004bc2d74012f0359004bc0d540e4d004f82308013e08be004f847d8013e08ca004f80048013e1026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29804b800a602220029808b800a6088a002980b1800a602be00298532800a6156a00298551800a60676002982fb800a6122a0029833c800a60af6002982ba800a60aca002982bc800a6092600298297800a6189e0029856e800a60052011b80db81faa022f02af008bc1a5c022f06bd008bc1b24022f0abf008bc1b84022f010b008bc1124022f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x298004800a6007e0029837d800a60e76002980d2800a60d2e0029822f800a608c2002980a3800a6029600298368800a60d9e00298227800a60266002980ed800a60436) (ReplayFast.packedGroup 0 0xa60d920029800e800a61a2e))))))
def a19 : List (Nat × Nat) := [(13,0x7141f80f907983c019a0ae05481c408203e01800b4040011), (14,0x1c507f83f01f20f3078033415c0a90388104060011), (20,0x1c50a083f01f20f3078033416c0ae054827c0e204101800b0040011), (39,0x7141fc0fc07c83cc1dc0cd05702a413c080038810407c03701800b0040011), (81,0x1f20f3070030417e0a90530258110041), (98,0xb003f81e60e005b027810005802480d8040011), (108,0x7141e60c8063830416e099), (129,0x2820f3070033c100071032013c092045018008002200e), (130,0x3cc15c0ac04f010407e02c), (132,0xb003f81e60e004f02701000580248080038011), (133,0x3f81e60ae05601c40de02c), (136,0x2e00fe07c83cc1c00cd06403141820ae0548260100071028010406002c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8180c182c2a005306970014c1ad4005306b10014c233c00530b430014c0fdc005304730014c295c00530b6f0014c1a8c005302ed0014c0c5c0053031b002f400760342001d80c98007608fe001d846781de2003706c1000dc1b1c00370421000dc283c00370635000dc00240037003f000dc002c00370697000dc117c00370461000dc1bec0037073b000dc052400370bc7000dc049c003706d5000dc1b44003706bd000dc1b240037001b000ec1de4003b077b000ec00a4003b0129000ec1c04003b00f7000ec186c003b062d000ec10ac003b00cd000ec003c003b0217000ec08c4003b001d0040c0c0c010302c10040c1b6c0103034f0040c00b401030b570040c013c0103010d0040c164c010304750040c07d4010308650040c0dfc010302670040c10f414cd004f81a78013e08da004f82938013e06fe004f81338013e03ea004f84328013e087a0a668016c10ac005b06350016c135c005b04d10016c1304005b01f50016c2194005b010d0016c0404005b01bf0687400760856001d836480076137a001d8069800761156001d800880076055a001d81d58007616320a1e8007c1b1c001f044f0007c1b14001f06c10007c003c003b01dd000ec1e44003b001d0016c2af4005b01f90016c080c005b0c510016c2fa4005b087f0016c1d74005b076503b0400a6007e00298363800a60d8a002980ed800a6043600298007800a602be002980ee800a60f220029800e800a6160e00298571800a611460abc800ec07d4003b01eb000ec1db4003b05f103c34006e0c6a001b84988006e0ece001b83b18006e0ebe001b83ad8006e0eae001b83648006e119e001b81fb8006e1a56001b82378006e0906001b84a28006e16de001b83a88006e088a001b81908006e0636001b83d68006e0fea001b84de8006e04360b168005c1a5c001706b10005c117c001704610005c1bec0017073b0005c051c00170bf30005c052c00170bc70005c00240017001b0005c24640017058f0005c178c001705db0005c379c001706390005c0214001701a30005c002c003b0133000ec0744003b022d000ec0074005305e50014c26bc00530c4f0014c186c00530c450014c088c005301b705734002e0952000b835e8002e0a82000b83648002e1232000b843f8002e0eca000b83b08002e0eba000b83ac8002e0eaa000b83d48002e0ea2000b83c48002e191a000b82058002e156a000b800c8002e016e000b8005800a60aee0029827c800a609a60029833c800a60d520029833a820a2003b04a9000ec1af4003b0541000ec1b24003b0919000ec21fc003b0765000ec1d84003b075d000ec1d64003b0755000ec1ea4003b0751000ec1e24003b0009000ec176c003b0085000ec178c003b0639000ec379c003b058f000ec1b54003b06d1000ec04cc003b01d1000ec007400530cfd0014c1c04005300f70014c134c0053042b0014c0434005305a10014c0c04005302850292400761232001d85a18007607ee001d821c8007616de001d8571800760642001d8400814920037040b000dc1a5c003706fb000dc1cec00370009000dc1b24003701a5000dc00fc0037001d000dc345c0037001b0014c105c005300810014c02140053094d0014c004c0053058d0014c177c005305e10014c1344005306a50014c19d4005308290014c31fc005306790014c16ac005305750014c08940053085305bf4006e0d92001b800e8006e1a2e001b80048006e007e001b837d8006e0e76001b80d28006e0d2e001b820e8006e08be001b82308006e0292001b836a8006e0da2001b800d800a60856002980b2800a602ce0029808c800a60822002984e2800a60e56002985b3800a6060200298181800a6119a0029819c800a6081e00298164800a6088a00298414800a6081a00298581800a6041e0029800780442003706c5000dc1b1c0037001d000dc29f4003706c9000dc345c00370009000dc00fc003706fb000dc1cec0037001b0014c00a4005b002d0027c083c009f02190027c013c012f021b004bc1c94012f0429004bc187c012f0639004bc2324012f011f004bc177c012f05a3004bc19e4012f0941004bc24e4012d004f80168013e043a004f810c8013e041a004f837d8013e0e76004f80d28013e0d2e004f820e8013e08be004f82308013e0296004f85e38013e0012004f83168013e009e010b804b8042e02160117818c82d5a021706fb0085c03640217073b0085c2f1c021706bd0085c1b24021704610085c117c021708fb0085c204c021704650085c24a4021704090085c2ad4021701610085c042c022f06a3008bc0bb4022f0679008bc2d6c022f0cf9008bc19c40db5010b82bd8042e0aea010b84e381422012f0697004bc1b54012f06d1004bc2d9c012f04d9004bc12f4012f04c1004bc0ce4012f0335004bc0cec012f0679004bc0804012f0303004bc33e4012f041b004bc107c0dd1004f82058013e1262004f83b38013e0ec6004f83af8013e0d7a004f83648013e1156004f82be8013e0f7e004f829a8013e0936004f83aa8013e11be004f83d48013e0cea004f83a88013e12d6004f83c4802da005b06fb0016c1cec005b01a50016c1a5c005b041d0016c0024005b09310016c1d9c005b07630016c1d7c005b06d50016c1b44005b06cf0016c1184005b045f0016c0444005b004f0016c025c005b04450016c058c005b08cd0016c2994005b03390016c0cd4005b03010016c0c0c005b028f0016c106c005b08df0016c23c4005b07bd0016c042c005b00b30016c2e6c005b002d0284402ce156a00b3805982b92012f06bd004bc1b24012f0abf004bc1b84012f010b004bc1124012f02ed004bc19e4012f0a01004bc2d6c1049004f82b48013e0b4a004f82be8013e05da004f833c8013e0402004f848a8013e088a0abe8014c006c005306c50014c1b1c0053001d0014c29f4005306c90014c345c005300090014c00fc005309c50014c18940053004f0014c00a4012f0725004bc18bc012f0639004bc2324012f05af004bc0c540e69) (ReplayFast.packedGroup 4 0x10306970040c1cec010309310040c1d9c010307630040c1d7c010306bd0040c1b2401030081008dc10ac023700cd008dc0464023707bd008dc125c02370533008dc163402370593008dc159402370475008dc1d54023707a9008dc18e4023702ef008dc09d40237037f008dc1d4402370a4f008dc1e2402370405008dc097c02370257008dc1cfc0237072b008dc130402370155008dc1ccc0237062d008dc06cc02370445008dc04a40237016b05774046608560119839d804660da201198367804660d6a0119835e804660d62011983648046604060119837980466020e0119808680466157a011982228046603ba011985308046614ae0119808b8046610fe011983b2804660ec2011983ae804660eb2011985f5804660eaa011985ab83102022f044f008bc1b04022f0c71008bc3144022f01e703b6402060d2e0081839d802060d7a00818364802060e020081809e8020603b6008180408045e0222011782b28045e08ea011781778045e04ea011781bf8045e102e0117812f8293a0223044f0088c1b04022302030088c1bcc02230abd0088c057c022301dd0088c042c02230ae30088c070c022301850088c071c02230ab70088c31140223065106284042e0bbe010b80f3821b2012f047f004bc25bc08d9008183808020603b60081839d802060e560081839980206088a008180a280206157e008182c6802060982))
def a20 : List (Nat × Nat) := [(5,0x7141f80f907983c019a0ae0548104060011), (7,0x1c5c2e00fc07983c015c08003881900a004f024810406002d), (13,0x7141fe0fc07c83cc1e00cd05702a40e205002080c005a020), (14,0x7141e60e00388144092010), (20,0x7f83f01f20f307803801900c105702a4058010), (22,0x17c07e03cc1c00ae04c02000e807102080fc05a018), (39,0x5f01f80f3076033c19a09e04582000e807101e00b403c010), (64,0x2e00ff07e03e41e60e006783341900c005702a410808003881900a805002781140820300160080020004), (75,0x5801e60e004f02401000580278124040010), (89,0xdc05001f00c005e026010004401c008), (133,0x7e03cc1c007103681980c8060), (136,0x5c02c012e07e03cc1c00cf04001c40c8054028013c09204501f00c005e020), (139,0x1c0c1f80f303881b40cc064), (140,0xb803f01f20f3070032017008003881900a004f02080fc06002f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5857180356019200d580368035619da00d5810081692019306b90064c1ad4019306b10064c2fdc019305630064c1d6401930c970064c1d740193076503b0400460b3e001186768156a0017045f0005c1184001706fb0005c1cec001701470005c2f1c001700090005c1af4001706c90005c1074001706970005c002c002300110064c178c019305db0064c120401930de70064c233c019307790064c1dec0193037f0064c205c019300c9006ac105c01ab007f006ac208c01ab0273027c40326123200c9800e80326032200c9831c803260b1e00c9802e8032609a600c9803080326020e00c98086803260b4200c9829280326020a01648030c1c0400c30b210030c076c00c301b70030c2b8c00c301a90622401760c5a005d85858017603b606fe800ec070c003b01c706224004600160011834b80046083a0011822f8004608c20011837d800460e76001180a480046028e001185e380046001200118093800460daa00118368800460d7a0011836480046007e0011800e800460022005d801480176082e005d8030801760ef2005d83bd801761502005d8026801760076005d85b380176128a005d820880176088a005d80b28017600ee005d802e80326048e00c9810b8032602e600c981bf80326102e00c9841180326106a00c986be80326080e00c981398032604ce00c9816580326023e00c986fa803260db600c9809680326050600c9830b803260c4a00c9817f803260ad200c982d18032603ea09628030c105c00c309310030c1d9c00c307630030c1d7c00c3075b0030c1af400c306c90030c233c00c3047f0030c34bc00c304750030c120c00c304850030c253400c300830030c01d400c307550030c1a9400c304690030c11b400c307590030c19d400c30c7f0030c20a400c307af0030c19e400c302250030c1eec00c3085305bf400a600120029801f800a608be00298230800a60292002980a3800a6003600298467800a60ef200298540800a616ce002984a2800a6082200298222800a602ca00c8800dc00740037045f000dc118400370147000dc1ae4003706b5000dc1af4003706b1000dc1b240037047f000dc34bc00370475000dc120c00370485000dc1d540037010f000dc080400370759000dc1d7400370761000dc1d9400370c97000dc23b400370245000dc091c00370ae3000dc057c157d00118004800460df60011839d8004600160011800e80046007e0011834b8004608be00118230800460292001185e3800461262001183b3800460ec6001183af8004600360011820b800460052001183bc800460ef60011801d8004600c2001180088035601aa012983ac804a60eba012983b0804a60eca0129843f804a618e2012983b6804a60c7201298080804a6043601298096804a60c4a01298316804a60f7e01298040804a6020a012986fa804a60cea01298092804a60d5208f08092c15d4024b0075028440416065a0b568080c080c020306f30080c2af4020301dd008b403560d7a00d58364803560eaa00d5846d803561a5e00d581778035606fe00d5840b82c52002304610008c1bec00230bc70008c1de40023077b0008c01840023073b0008c00740023003f0008c117c002301490008c049c002306c70008c1b04002304210008c003c00230a0f0008c086c002302170008c08640023023100084018600760061820b801860daa00618368801860d7a006183648018608560061803080356020e00d5808080356019a00d5802780356010200d5803c80356060200d585ab80356050e00d586fa8035608da00d58288803560db600d5833a803560e5a0c80803cc10ac00f306c9003cc034c00f300d5003cc0eac00f30b19050f4013e082e004f80418013e00f2004f823f8013e09ee004f8396824ea002306350008c1184002306fb0008c2f1c0023077b0008c00ec002307790008c00440259003b820b800ee0d7a003b8364800ee1be2003b86f2800ee08ea003b84c7800ee0e5a093a8008c1184002306fb0008c2f1c0023062d0008c0204002306250008c186c002306350008c1cec0023001d0008c1b54002306d10008c1af4002306c90008c080c002301050008c004400770301001dc0c0c00770b57001dc0a1c0077041b001dc1b6c00770ae5001dc00ec009d00118312800460842001182308004608be00118008804960b3e0125843c8049600fe0125834f813b2020b02030082c18b4020b061b0082c18d4020b04170082c1af4020b06c90082c0414024b032d0092c0c9c024b0df50092c2e74024b06db0092c013c024b00750092c00ec024b05df0092c21140b5501058312804160022010582cf8041606520105803a8143a010304170040c05b40103007f0268400a6119e002981fb800a608fe002985b7800a600ea00298190811b200370009000dc1bec0037073b000dc002c0037001d000dc00fc0037045f000dc118400370149000dc051c0037014b000dc2f1c00370931000dc1d9c00370763000dc1d7c003706c9000dc006c005300290040c1de40103077b0040c0204020b021b0082c083c020b07010082c03dc020b042b0082c0334020b01050092c1ef4024b05330092c164c024b05650092c11d4024b07550092c18e4024b02ef0092c09d4024b037f0092c1ea4024b01290092c293c024b062d0092c097c12d101058215804160d2e0105836a804160da20105835e804160d920105808680416020201058092804160256010581808041616ae0105814380416020a01378236804de0a220137836d804de0cf20137817782dc2025706bd0095c1b24025700d30095c15a4025709bd0095c0ab4025702ef0095c0dfc16290125834b804960e760125836a804960da20125835e804960d9201258395804960e66012580908049606020125818180496081e0125816080496059201258165804960db601258092804ae0c5a012b8581804ae0c3e06fe8092c12f4024b04690092c2dc4098901218455804860b460121831c81bfa023705df008dc134402370639008dc18b40251) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b80668006e007e001b807b8006e0326001b80698006e0242001b803c8006e00b6001b82a58006e0552001b831a8006e0c0e00d68008c00240023003f0008c117c002304610008c0524002301470008c233c0023088d0008c2334002303f70008c0cd4002304390008c006c002308c70008c059c002300110043c0434010f06250043c021c021f01310087c18e40b25010d82a580436177605a28043c1894010f01310043c18e4010f08810043c1584010f00870421403560bbe00d585dd8156a002301a50008c1ae4002306b50008c1ac4002301db0008c004401ab0be9006ac163401ab0597006ac1d7401ab0ae3006ac325c01ab076503b0400460436001180ed800460276001180d2800460022) (ReplayFast.packedGroup 2 0x43c086c010f01db0043c04f4010f073b0043c064c010f003f0043c080c010f01110043c203c010f01190043c041c010f069302a54006e007e001b83648006e1a2a001b80178006e00ca001b80818006e0856001b807b8006e00b6001b800d815f200b70693043d4006e0856))))
def a21 : List (Nat × Nat) := [(5,0x38a0fc07c83cc1e00cd05702a4082030), (8,0x38a0fc07c83cc1e00e806082b81500710248104060020), (13,0x7e03e41e60f0070033c1800ae05402100e2064027812408a0410180080022004), (14,0xe040f3030817c0a804f), (20,0x7141fc0fc07c83cc1e00b805701c409204101800a0040010), (29,0xf3070033c19a0c806282b815208402080b8042010), (39,0x79838019e0cd064031415208e0208084032010), (45,0x3e41e60be05b82b8150036), (46,0x30010006102f013c09204101e00bc040019), (48,0xe040f306002000fa06102f01500a004902080f8060020), (60,0x7f83cc19e0b6057028013208e042010407e036), (64,0xf3070033c19a0c806282a41300840208084030010), (67,0x2820fc07c83cc1e00e00678320150071032015009e04502080c005e020), (100,0x3f81e60a8030817c0a8028), (106,0x2800fc0798380150071030010407c020), (128,0x38185c01f80f304001c40c8050027812406002f), (130,0x1fe0f305b827c132036), (141,0x5001f80f307003001300800300104060020), (144,0x5001f80f306002d813008002080d805e020), (146,0x3cc1c00ac04f0104058021)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1b83bd8006e0ef2001b822f8006e08c2001b839d8006e0292001b85e38006e0036008780438035a021b06b50086c1ac4021b09450086c3154021b0699052b4035e082e00d784988035e0ece00d783b18035e0ebe00d7835e8035e0d9200d783de8035e0b1a00d786f88035e1bca00d7823a8035e0eaa00d780418035e114200d783968035e06fe00d786718035e147200d785c28035e04aa00d785358035e0db600d783548035e052e085a8043c064c010f003f0043c105c010f02030043c021c01af021b006bc085401af00d70086c10ac021b01070086c016c021b00790086c167c021b008302614035e01ae010d80868043e0c56010f858d8043e10e6010f831c8043e0b5e010f82d18043e064e010f8349821ea021b09310086c1d9c021b07630086c1d7c021b075b0086c156c021b07b90086c37cc021b054b0086c020c021b0105049f4035e0c4a00d780968035e0c3a00d7831c8035e193a05608043c080c010f01930043c203c010f01010043c2fdc010f087f0043c1d64010f07650043c1d840eb9001b837d8006e0e76001b83bc8006e0326001b83bd8006e08be001b82308006e0292001b85e38006e0012001b835e8006e0d92001b868b8006e010a001b80098006e0bbe001b84518006e0ab6001b84c78006e0c72001b806d82c6a002304170008c1bec002306c50008c1b0400230a170008c2f1c002300090008c1b1c002306b50008c1af4002306b10008c1b24002304610008c117c002308cf0008c1a540023088d0008c23340023094d0008c0fdc002303390008c0cd40023033b0008c295c002306750008c29f4002308290008c2024002302770008c213400230a850008c0d5c002303530008c0d7400230a150008c19cc002306db0008c2cd4002309c30008c2674002307350008c23ec002308130008c119406e9000d80058003608be000d8230800360df6000d839d80036028e000d80a5800360012000d8008800361232000d82c7800360bc6000d82ed800361bce000d831c80036001a001b83bc8006e003a001b80c88006e00ba001b80308006e09a6001b82158006e020e001b834c82212001b04a90006c1af4001b05410006c1b24001b09190006c21fc001b07650006c1d84001b075d0006c1d64001b07550006c1ea4001b07510006c1e24001b055d0006c18ac001b08cf0006c2234001b04810006c0fdc001b01a30006c003400370c8d000dc179400370ab5000dc04cc135d0011837d800460d8a001183608004600160011850b8004608be00118230800460e76001180a480046028e001180a580046178e0011800480046007e001180088006e0ef2001b83bd8006e0036008780438035e0e0200d7807b8035e085600d7802d8035e01a600d784de8035e0afa00d780908035e055a007980b3801e6085600798066801e2010f003f0043c1cec010f021b0043c021c01af0be9006bc163401af0549006bc1d7401af01e5006bc1d8401af0aff006bc374c01af0765006bc045c10fd) (ReplayFast.packedGroup 4 0x830042c167c010b054b0042c168c010b0bcf0042c18e4010b01d10042c04c4010b0ae30042c10ac010b043f04054020e020e008380988020e0c72008382b08020e11d6008380478326a00ff0195003fc233c00ff0133003fc076c00ff0831003fc156c00ff0ae3003fc25bc00ff043f003fc140400ff0321040540046168a0011803a8004607fe00118008801fe00fe008380988020e0856008380838020e1416059c803fc18bc00ff0639003fc16bc00ff05d7003fc0c5c141500758312801d60c56054a8008c1a54002303ff0008c2514002304450008c2d140023013b0008c004400eb0557003ac326c0b39001b818d8231a002301db0008c04ec0023045b0008c1a54002303ff0008c2514002304450008c1fdc002304390008c2d14002306d30008c0f6400230a9d0008c2e9c0023043f0008c00340023055b0008c326c0b3d000d80d182b8a00170bc70005c1bec001700090005c1b44001706cf0005c1af4001706c50005c1b04001706c90005c11840017000b0006c285c001b000d0008c105c00230011000dc1dec0037010d000dc2a040037001b003ac176c00eb0085003ac020c00eb0075003fc01fc010f04810043c134c010f05250043c13e4010f037f0043c205c010f06990043c0eac010f072d0043c2984010f0a390043c0a4c010f02550043c2884010f0297036d4006e0012001b80058006e001a001b80088006e0df6001b83628006e0d82001b850b8006e021a001b85408006e08ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9310008c04cc002301db0008c265c0023000d0008c1e740023043f054e4000e168a0003803a8000e0d2a000381ff8000e128a000382228000e0fee0003821c8000e119e000384988000e0ece000383b18000e0ebe000383ad8000e0eae0003835e8000e0d92000380088000e1a5e0003823f8000e08de000382338000e0906000382388000e137a0003869d8000e0f560003831c8000e020e000383a98000e0262000383c58000e02760003809e8000e03b6000385298000e0006007f80ae801fe1286007f8571801fe15f2007f821f801fe089608d28008c2d14002300750008c1a54002303ff0008c2514002304450008c1fdc002304390008c233c00230011003fc00bc00ff0195003fc01fc0107) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1183b0800460ea2001183c4800460022007f8098801fe0856007f8069801fe01fe007f838d801fe055e007f82bf801fe07be007f834d80d02002301a30008c233c0023) (ReplayFast.packedGroup 0 0x460f52))))))
def a22 : List (Nat × Nat) := [(1,0x3fc1f80f907983c41c00cd06082d815c084040012408a04101800bc040004), (5,0x1c507e03e41e60f006682b8082030), (6,0xb002000c205e02c0124040011), (8,0x1974ba010007f83cc1e20e906082e016c0ae051026412408404001840b0049022810407803801b80c005c0220100048022008), (13,0x7141fe0f306082dc15c0a8), (58,0xf305b02a0082039), (60,0x3cc19e0b60570280132084027810407e036), (134,0x2000f907983a01c00c8)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1879 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1879 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1879 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1879 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1879 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1879 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1879 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1879 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1879 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1879 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1879 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1879 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1879 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1879 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1879 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1879 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1879 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1879 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1879 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1879 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1879 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1879 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1879 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1879 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1879 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1879 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1879 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1879 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1879 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1879 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1879 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1879 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1879 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1879 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1879 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1879 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1879 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1879 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1879 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1879 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1879 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1879 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1879 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1879 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1879 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1879 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1879 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1879 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1879 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1879 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1879 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1879 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1879 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1879 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1879 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1879 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1879 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1879 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1879 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1879 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1879 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1879 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1879 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1879 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1879 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1879 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1879 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1879 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1879 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1879 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1879 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1879 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1879 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1879 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1879 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1879 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1879 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1879 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1879 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1879 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1879 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1879 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1879 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1879 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1879 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1879 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1879 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1879 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1879 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1879 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1879 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1879 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1879 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1879 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1879 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1879 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1879 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1879 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1879 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1879 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1879 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1879 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1879 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1879 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1879 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1879 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1879 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1879 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1879 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1879 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1879 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1879 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1879 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1879 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1879 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1879 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1879 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1879 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1879 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1879 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1879 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1879 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1879 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1879 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1879 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1879 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1879 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1879 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1879 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1879 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1879 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8384) : outRef i%2≠0 → outRef i/2<1879 ∧ newAt (outRef i/2)=i := by
  by_cases he0_65 : i<4160
  · by_cases he0_32 : i<2048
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
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
    · by_cases he32_48 : i<3072
      · by_cases he32_40 : i<2560
        · by_cases he32_36 : i<2304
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
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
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
        · by_cases he40_44 : i<2816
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
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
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
      · by_cases he48_56 : i<3584
        · by_cases he48_52 : i<3328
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
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
        · by_cases he56_60 : i<3840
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
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
  · by_cases he65_98 : i<6272
    · by_cases he65_81 : i<5184
      · by_cases he65_73 : i<4672
        · by_cases he65_69 : i<4416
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
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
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
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
      · by_cases he81_89 : i<5696
        · by_cases he81_85 : i<5440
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
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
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
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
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
    · by_cases he98_114 : i<7296
      · by_cases he98_106 : i<6784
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
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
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
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
      · by_cases he114_122 : i<7808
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
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
        · by_cases he122_126 : i<8064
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
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8384 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8384 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8384 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8384 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8384 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8384 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8384 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8384 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8384 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8384 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8384 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8384 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8384 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8384 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8384 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8384 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8384 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8384 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8384 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8384 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8384 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8384 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8384 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8384 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8384 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8384 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8384 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8384 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8384 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 23, newAt (1856+i.val)<8384 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1879) : newAt i<8384 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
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
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
